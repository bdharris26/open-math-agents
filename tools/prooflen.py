#!/usr/bin/env python3
"""Length of a Lean proof for the shortest-proof rule: the characters of the file once comments (-- and /- -/, nested)
and all whitespace are removed; string and character literals are kept as they are. A proof replaces the one on main
only if it is at least 5% shorter and at least 20 characters shorter, so reformatting or renaming a variable is not enough.
Comments are found with Lean's own lexing rules (lean_scan below). Where Lean's reading of the text cannot be known
without its token table or grammar, or Lean fails (every lean_scan issue but a plain character literal), everything from
that point on counts, comments included, so a proof is never measured shorter than what Lean compiles.
Usage: prooflen.py FILE            -> prints the length
       prooflen.py OLD NEW (use - for OLD on stdin) -> prints "shorter|not_shorter NEW_LEN OLD_LEN" """
import re, sys
from collections import deque

MIN_RATIO, MIN_CHARS = 0.95, 20

# ---- Lean 4 lexer (begin; kept identical in tools/lint.py and tools/prooflen.py, tests/test_leanlex.py checks) ----
# Splits Lean source into the text Lean compiles and the comments it skips, following Lean 4.33's own lexer
# (Lean/Parser/Basic.lean: whitespace, finishCommentBlock, tokenFnAux, identFnAux, numberFnAux, charLitFnAux,
# strLitFnAux, rawStrLitFnAux; Init/Meta/Defs.lean: isIdFirst, isIdRest). 12 Dec: simpler scanners read
# `'«'`, `'"'`, `r"\"`, `s!"{"/-"}"`, `/-/-/`, `/--/` or `//-` differently from Lean and took real code for a comment.
# Where Lean's reading depends on its token table or grammar, which a text scanner cannot know, the scan reports it:
#   "char"      a character literal ('a', '\n')
#   "char?"     a quote after a symbol that may be a character literal or the end of a token such as ∑'
#               (not after ( [ { ⟨ , where it is a character literal, nor after ], where it is the token ]', nor
#               for 'c' with c a letter followed by whitespace, ) ] } ⟩ or a comma, which reads the same either way)
#   "comment?"  -- or /- right after a symbol, which may be a comment or part of a token such as // or <-
#               (not after brackets or a comma, which no token continues with - or /)
#   "interp?"   a string with { that an s!/m!/f! interpolation would read differently
#   "raw?"      r"..." right after a symbol or numeral, where Lean may read a raw string or not
#   "open"      an unterminated comment, string, raw string or «» identifier (Lean refuses the file)
#   "badchar"   a quote that must start a character literal but does not (Lean refuses the file)
#   "badesc"    an invalid escape in a string, such as \q, or a string gap with two newlines (Lean refuses the file)
# Lean refusing a file is not enough: it reports the error and parses on from where the error was found, which can be
# inside what a scanner took for a token, and runs any #eval it then finds. So each error that can put Lean somewhere
# else than this scan is reported, and lint refuses all of them.
_LEAN_WS = " \t\r\n"
# Symbols after which Lean's token table has no token going on with ' (openers) or with - or / (all of them), so these
# need no "?": ('a', ['a', 'b'], rw [h]-- note, (-- note. The one token that does is ]' (xs[i]'h), read as such.
_LEAN_OPEN, _LEAN_CLOSE = "([{\u27e8,", ")]}\u27e9"
_LEAN_LETTERLIKE = ((0x3b1, 0x3c9), (0x391, 0x3a9), (0x3ca, 0x3fb), (0x1f00, 0x1ffe), (0x2100, 0x214f),
                    (0x1d49c, 0x1d59f), (0xc0, 0xff), (0x100, 0x17f))
_LEAN_SUBSCRIPT = ((0x2080, 0x2089), (0x2090, 0x209c), (0x1d62, 0x1d6a), (0x2c7c, 0x2c7c))


def _lean_letterlike(c):
    v = ord(c)
    if v in (0x3bb, 0x3a0, 0x3a3, 0xd7, 0xf7):     # λ Π Σ × ÷ are symbols
        return False
    return any(a <= v <= b for a, b in _LEAN_LETTERLIKE)


def _lean_id_first(c):
    return ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_" or (c > "\x7f" and _lean_letterlike(c))


def _lean_id_rest(c):
    return (_lean_id_first(c) or "0" <= c <= "9" or c in "'!?"
            or (c > "\x7f" and any(a <= ord(c) <= b for a, b in _LEAN_SUBSCRIPT)))


def _lean_number_end(s, j):
    """End of the numeral that starts at s[j] (an ASCII digit), as numberFnAux reads it (an exponent sign is taken
    only when a digit follows, so `2e--x` keeps its comment)."""
    n, digits = len(s), "0123456789"
    if s[j] == "0" and j + 1 < n and s[j + 1] in "bBoOxX":
        digits = {"b": "01", "o": "01234567", "x": "0123456789abcdefABCDEF"}[s[j + 1].lower()]
        j += 2
        while j < n and (s[j] == "_" or s[j] in digits):
            j += 1
        return j
    j += 1
    while j < n and (s[j] == "_" or s[j] in digits):
        j += 1
    if s.startswith("..", j):
        return j
    if s.startswith(".", j):
        j += 1
        while j < n and (s[j] == "_" or s[j] in digits):
            j += 1
    if j < n and s[j] in "eE":
        k = j + 2 if j + 1 < n and s[j + 1] in "+-" else j + 1
        if k < n and s[k] in digits:
            j = k
            while j < n and (s[j] == "_" or s[j] in digits):
                j += 1
    return j


def _lean_before(s, i, p, prev):
    """What Lean has just read when it reaches s[p], given that the scan emitted s[i:p] as plain code and that `prev`
    ("start", "ident" or "symbol") ended at i: "space" (s[p] starts a token), "ident" (s[p] would continue an
    identifier), "number" (a numeral ends at p) or "symbol" (a symbol ends at p: Lean's token table decides whether
    s[p] continues it, as in ∑' or //)."""
    if p == 0 or s[p - 1] in _LEAN_WS:
        return "space"
    if p == i:
        return "space" if prev == "start" else prev
    k = p
    while k > i and (_lean_id_rest(s[k - 1]) or s[k - 1] == "."):
        k -= 1
    if k == p:
        return "symbol"
    last, j = ("space" if prev == "start" else prev) if k == i else "symbol", k
    while j < p:
        c = s[j]
        if _lean_id_first(c):
            j += 1
            while j < len(s) and (_lean_id_rest(s[j]) or (s[j] == "." and j + 1 < len(s) and _lean_id_first(s[j + 1]))):
                j += 1
            if j > p:
                return "ident"
            last = "ident"
        elif "0" <= c <= "9":
            j, last = _lean_number_end(s, j), "number"
        else:
            j, last = j + 1, "symbol"
    return last


_LEAN_HEX = "0123456789abcdefABCDEF"


def _lean_char_lit_end(s, p):
    """End of the character literal 'c' or '\\e' starting at s[p] == "'", or -1 if there is none (charLitFnAux)."""
    n, j = len(s), p + 1
    if j >= n:
        return -1
    if s[j] == "\\":
        j += 1
        if j < n and s[j] in "\\\"'rnt":
            j += 1
        elif s.startswith("x", j) and len(s[j + 1:j + 3]) == 2 and all(c in _LEAN_HEX for c in s[j + 1:j + 3]):
            j += 3
        elif s.startswith("u", j) and len(s[j + 1:j + 5]) == 4 and all(c in _LEAN_HEX for c in s[j + 1:j + 5]):
            j += 5
        else:
            return -1
    else:
        j += 1
    return j + 1 if s.startswith("'", j) else -1


def _lean_char_error_at(s, p):
    """Where charLitFnAux stops with an error on a quote at s[p] that starts no character literal: after the quote,
    one character or escape, and the character that should have been the closing quote (Lean parses on from there)."""
    n, j = len(s), p + 1
    if j >= n:
        return n
    j += 1
    if s[j - 1] == "\\":
        if j >= n:
            return n
        if s[j] in "\\\"'rnt":
            j += 1
        elif s[j] in "xu":
            for j in range(j + 1, j + (3 if s[j] == "x" else 5)):
                if j >= n or s[j] not in _LEAN_HEX:
                    return min(j, n)
            j += 1
        else:
            return j
    return min(j + 1, n)


def _lean_starts_special(s, a, b):
    """True if the scan would start a comment, literal or «» identifier at some position in a..b-1. (A
    backslash outside a literal starts nothing, for the scan as for Lean: in ⁻¹' V' \\ it is the token \\.)"""
    for q in range(a, min(b, len(s))):
        c = s[q]
        if c in "'\"\u00ab\u00bb`" or s.startswith(("--", "/-"), q):
            return True
        if c == "r":
            k = q + 1
            while s.startswith("#", k):
                k += 1
            if s.startswith('"', k):
                return True
    return False


def _lean_same_after(s, p, e, budget=None):
    """For a quote at s[p] after a symbol that starts no character literal: Lean goes on at p + 1 if the quote ends a
    token (∑') and at e if it read it as a failed character literal. True if both readings meet again: nothing
    special is skipped, and from e on Lean reads the same tokens or pieces of the scan's identifier (⁻¹' s2, '' K').
    Where the scan is between tokens at e, it reads s[e] afresh as Lean does, and is at least as wary as Lean there."""
    budget = budget or [64]       # bounds the work on runs such as x'
    n = len(s)
    while True:
        budget[0] -= 1
        if budget[0] < 0 or _lean_starts_special(s, p + 1, e):
            return False
        if e >= n:
            return True
        c = s[e]
        if not (_lean_id_rest(s[e - 1]) and _lean_id_rest(c)):
            return True           # between tokens
        # the scan reads on in the identifier it is in; Lean starts a token at e
        if c == "'":
            if s.startswith("''", e):   # the token '' (Mathlib), or without it a failure that skips one quote
                return (_lean_same_after(s, e + 1, e + 2, budget) and _lean_char_lit_end(s, e + 1) < 0
                        and _lean_same_after(s, e + 1, _lean_char_error_at(s, e + 1), budget))
            if _lean_char_lit_end(s, e) > 0:
                return False
            p, e = e, _lean_char_error_at(s, e)
        elif c == "r" and s[e + 1:e + 2] in ("#", '"'):
            return False          # a raw string for Lean, the scan's identifier then a plain string
        elif _lean_id_first(c):
            return True           # Lean reads the rest of the identifier
        elif "0" <= c <= "9":     # Lean reads a numeral, then the rest of the identifier
            e = _lean_number_end(s, e)
            p = e - 1
        else:                     # x₂, x!: Lean reads ₂ or ! as a token of its own or fails and skips it
            p, e = e, e + 1


def _lean_bad_escape(s, j):
    """For a backslash at s[j] inside a plain string: None if Lean accepts the escape (quotedStringFn), else the kind
    of issue ("badesc", or "interp?" for \\{ which only an s!/m!/f! string takes). Returns (kind, end)."""
    n = len(s)
    c = s[j + 1] if j + 1 < n else ""
    if c and c in "\\\"'rnt":
        return None, j + 2
    if c in ("x", "u") and c:
        k = j + (4 if c == "x" else 6)
        return (None if len(s[j + 2:k]) == k - j - 2 and all(d in _LEAN_HEX for d in s[j + 2:k]) else "badesc"), k
    if c == "\n":                # a string gap: whitespace holding exactly this one newline
        k = j + 2
        while k < n and s[k] in _LEAN_WS:
            if s[k] == "\n":
                return "badesc", k
            k += 1
        return None, k
    return ("interp?" if c == "{" else "badesc"), j + 2


def _lean_interp_differs(body):
    """True if a string body (read as a plain string) could read differently as an s!/m!/f! interpolated string: a {
    left open, or code in braces holding a quote, «, \\ or a comment marker."""
    depth, i, n = 0, 0, len(body)
    while i < n:
        c = body[i]
        if c == "\\":
            if depth:
                return True
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}" and depth:
            depth -= 1
        elif depth and (c in "'«" or body.startswith("--", i) or body.startswith("/-", i)):
            return True
        i += 1
    return depth > 0


def lean_scan(s):
    """Returns (spans, issues): the code Lean compiles is "".join(s[a:b] for a, b in spans) (comments left out,
    everything else verbatim); issues lists (kind, position in s, number of spans before it), kinds as above."""
    import re
    interest, closing = re.compile("--|/-|[\"'«]|r#*\""), re.compile("/-|-/")
    spans, issues, n, i, prev = [], [], len(s), 0, "start"
    while i < n:
        m = interest.search(s, i)
        if not m:
            spans.append((i, n))
            break
        p, t = m.start(), m.group()
        if p > i:
            spans.append((i, p))
        if t in ("--", "/-"):
            if _lean_before(s, i, p, prev) == "symbol" and s[p - 1] not in _LEAN_OPEN + _LEAN_CLOSE:
                issues.append(("comment?", p, len(spans)))
            if t == "--":
                j = s.find("\n", p)
                i, prev = (n if j < 0 else j), "start"
                continue
            # /- skips one more character before its body (whitespace in Basic.lean), and /-- and /-! are tokens: in
            # every case the body starts three characters in. Inside it, /- nests and -/ closes.
            j, depth = p + 3, 1
            while depth:
                k = closing.search(s, j) if j <= n else None
                if not k:
                    issues.append(("open", p, len(spans)))
                    j = n
                    break
                depth += 1 if k.group() == "/-" else -1
                j = k.end()
            i, prev = j, "start"
        elif t == "«":
            j = s.find("»", p + 1)
            if j < 0:
                issues.append(("open", p, len(spans)))
                spans.append((p, n))
                break
            spans.append((p, j + 1))
            i, prev = j + 1, "start"
        elif t == "'" or t[0] == "r" and _lean_before(s, i, p, prev) == "ident":
            before = _lean_before(s, i, p, prev)
            if before == "ident":         # h', x'', f'' ...: the identifier goes on
                j = p + 1
                while j < n and _lean_id_rest(s[j]):
                    j += 1
                spans.append((p, j))
                i, prev = j, "ident"
                continue
            if s.startswith("''", p):     # '' is no character literal: it is a token (f '' s) where Mathlib is
                # imported, and without it Lean fails, skips the first quote and reads a character literal from the next
                if _lean_char_lit_end(s, p + 1) > 0 or not _lean_same_after(s, p + 1, _lean_char_error_at(s, p + 1)):
                    issues.append(("char?", p, len(spans)))
                spans.append((p, p + 2))
                i, prev = p + 2, "symbol"
                continue
            if before == "symbol" and s[p - 1] == "]":   # the ]' token of xs[i]'h
                spans.append((p, p + 1))
                i, prev = p + 1, "symbol"
                continue
            if before == "symbol" and s[p - 1] in _LEAN_OPEN:
                before = "space"
            j = _lean_char_lit_end(s, p)
            if j < 0:                     # Lean either fails here or has read the ' as part of a token (∑')
                if before == "space":
                    issues.append(("badchar", p, len(spans)))
                elif not _lean_same_after(s, p, _lean_char_error_at(s, p)):
                    issues.append(("char?", p, len(spans)))
                spans.append((p, p + 1))
                i, prev = p + 1, "symbol"
                continue
            # After a symbol, 'c' with c a letter and then whitespace, a closing bracket or a comma reads the same either
            # way: a character literal, or the quote ends a token (∑') and c' is an identifier; both end there (tag='D' then).
            plain = (before == "symbol" and j == p + 3 and _lean_id_first(s[p + 1]) and j < n
                     and s[j] in _LEAN_WS + _LEAN_CLOSE + ",")
            issues.append(("char" if before == "space" or plain else "char?", p, len(spans)))
            spans.append((p, j))
            i, prev = j, "start"
        else:  # a string: " or r#*"
            if t[0] == "r":
                if _lean_before(s, i, p, prev) != "space":
                    issues.append(("raw?", p, len(spans)))
                close = '"' + "#" * (len(t) - 2)
                j = s.find(close, p + len(t))
                j = j + len(close) if j >= 0 else -1
            else:
                j = p + 1
                while j < n and s[j] != '"':
                    if s[j] == "\\":
                        bad, j = _lean_bad_escape(s, j)
                        if bad:
                            issues.append((bad, p, len(spans)))
                    else:
                        j += 1
                if j >= n:
                    j = -1
                elif "{" in s[p + 1:j] and _lean_interp_differs(s[p + 1:j]):
                    issues.append(("interp?", p, len(spans)))
                if j >= 0:
                    j += 1
            if j < 0:
                issues.append(("open", p, len(spans)))
                spans.append((p, n))
                break
            spans.append((p, j))
            i, prev = j, "start"
    return spans, issues
# ---- Lean 4 lexer (end) ----


def strip(src: str, *, keep_whitespace: bool = False) -> str:
    spans, issues = lean_scan(src)
    cut = next(((pos, k) for kind, pos, k in issues if kind != "char"), None)
    if cut:
        code = "".join(src[a:b] for a, b in spans[:cut[1]]) + src[cut[0]:]
    else:
        code = "".join(src[a:b] for a, b in spans)
    return code if keep_whitespace else re.sub(r"\s+", "", code)

# ---- Canonicalization (dead-declaration pruning + local helper name normalization) ----
_MODIFIERS = frozenset({
    "private", "protected", "noncomputable", "partial", "unsafe",
    "local", "scoped", "nonrec", "meta",
})
_PRUNABLE_DECLS = frozenset({
    "def", "theorem", "lemma", "abbrev", "structure", "inductive", "opaque",
})
_BENIGN_ATTRS = frozenset({
    "inline", "noinline", "always_inline", "specialize",
    "reducible", "semireducible", "irreducible", "expose",
})
_TOP_KEYWORDS = _MODIFIERS | _PRUNABLE_DECLS | frozenset({
    "import", "open", "namespace", "section", "end", "mutual",
    "instance", "class", "axiom", "variable", "universe", "set_option",
    "attribute", "notation", "prefix", "infix", "infixl", "infixr", "postfix",
    "macro", "macro_rules", "syntax", "elab", "elab_rules", "declare_syntax_cat",
    "initialize", "builtin_initialize", "register_simp_attr", "deriving",
    "export", "example", "run_cmd", "run_meta", "run_elab", "gen_injective_theorems%",
})
_PASSIVE_ROOT_KEYWORDS = frozenset({
    "import", "open", "namespace", "section", "end",
    "set_option", "universe", "variable", "export",
})
_HEADER_RE = re.compile(r"^\s*(--\s*(?:Credit|Source):.*)$", re.IGNORECASE)
# Like references, declaration names can contain ', ! and ? after the first character, not just at the end.
_IDENT_PART = r"(?:«[^»]*»|(?!['!?])[^\s()\[\]{}⟨⟩.,:;:=+*/\\|^&%$#@~`\"<>≤≥≠∧∨¬↔→←↦⊢⊤⊥∀∃∑∏∫·•∘×÷±∓∈∉⊆⊂⊇⊃∩∪∅∣∤‖⌊⌋⌈⌉]+)"
# Identifier chains as Lean reads them inside any symbol run (↥cusp, -h, <-lR, ⟨foo, x.helper): a piece starts with a
# letter or _ (or is «quoted») and goes on with letters, digits, _, ', !, ? and subscripts
_ID_PIECE = r"(?:«[^»]*»|[^\W\d][\w'!?\u2080-\u209c\u1d62-\u1d6a]*)"
_TOKEN_RE = re.compile(
    r'"(?:\\.|[^"\\])*"'
    r"|'(?:\\.|[^'\\])'"
    r"|@\[[^\]]*\]"
    r"|" + _ID_PIECE + r"(?:\." + _ID_PIECE + r")*"
)
_LINE_START_TOKEN_RE = re.compile(r"^(@\[[^\]]*\]|#[A-Za-z_]\w*|[A-Za-z_][A-Za-z0-9_']*)")


def _strip_comments_preserve_lines(src: str) -> tuple[str, bool]:
    """Use lean_scan to strip comments while preserving newlines; returns (text, has_ambiguous_issue)."""
    spans, issues = lean_scan(src)
    cut = next(((pos, k) for kind, pos, k in issues if kind != "char"), None)
    if cut:
        return ("".join(src[a:b] for a, b in spans[:cut[1]]) + src[cut[0]:], True)
    out: list[str] = []
    prev_end = 0
    for a, b in spans:
        if a > prev_end:
            nl = src.count("\n", prev_end, a)
            if nl:
                out.append("\n" * nl)
        out.append(src[a:b])
        prev_end = b
    return ("".join(out), False)


def _is_modifier_only_line(line: str) -> bool:
    rest = line.strip()
    while rest:
        if rest.startswith("@["):
            end = rest.find("]")
            if end < 0:
                return True
            rest = rest[end + 1:].lstrip()
            continue
        m = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\b", rest)
        if m and m.group(1) in _MODIFIERS:
            rest = rest[m.end():].lstrip()
            continue
        return False
    return True


def _split_top_level_blocks(code: str) -> list[str]:
    lines = code.splitlines(keepends=True)
    blocks: list[str] = []
    cur: list[str] = []
    in_mutual = False
    pending_mod = False

    for line in lines:
        if not line.strip():
            cur.append(line)
            continue
        at_col0 = not line[0].isspace()
        m = _LINE_START_TOKEN_RE.match(line) if at_col0 else None
        tok = m.group(1) if m else ""
        is_top_start = at_col0 and (
            tok in _TOP_KEYWORDS or tok.startswith("@[") or tok.startswith("#")
        )
        if in_mutual:
            cur.append(line)
            if at_col0 and tok == "end":
                in_mutual = False
            continue
        if is_top_start:
            if pending_mod:
                cur.append(line)
                pending_mod = _is_modifier_only_line(line)
                if tok == "mutual":
                    in_mutual = True
                continue
            if cur and "".join(cur).strip():
                blocks.append("".join(cur))
                cur = []
            cur.append(line)
            pending_mod = _is_modifier_only_line(line)
            if tok == "mutual":
                in_mutual = True
        else:
            cur.append(line)
            pending_mod = False

    if cur and "".join(cur).strip():
        blocks.append("".join(cur))
    return blocks


def _has_non_benign_attr(attrs: list[str]) -> bool:
    for attr_block in attrs:
        inner = attr_block[2:-1].strip()
        for part in inner.split(","):
            words = part.strip().split()
            if not words:
                continue
            name = words[0].lstrip("+-")
            if name in ("local", "scoped") and len(words) > 1:
                name = words[1].lstrip("+-")
            if name not in _BENIGN_ATTRS:
                return True
    return False


def _parse_block_header(block: str) -> tuple[str, list[str], list[str]]:
    attrs: list[str] = []
    pos, n = 0, len(block)
    while pos < n:
        while pos < n and block[pos].isspace():
            pos += 1
        if block.startswith("@[", pos):
            end = block.find("]", pos + 2)
            if end < 0:
                break
            attrs.append(block[pos:end + 1])
            pos = end + 1
            continue
        m = re.match(r"([A-Za-z_][A-Za-z0-9_']*)\b", block[pos:])
        if m and m.group(1) in _MODIFIERS:
            pos += m.end()
            continue
        break

    m = re.match(r"(#?[A-Za-z_][A-Za-z0-9_']*)", block[pos:])
    if not m:
        return ("", [], attrs)
    kw = m.group(1)
    rest = block[pos + m.end():]

    if kw == "mutual":
        names = [
            sub_m.group(1)
            for sub_m in re.finditer(
                r"(?m)^\s*(?:(?:@\[[^\]]*\]|private|protected|noncomputable|partial|unsafe|local|scoped|nonrec)\s+)*"
                r"(?:def|theorem|lemma|abbrev|structure|inductive|opaque)\s+(" + _IDENT_PART + r"(?:\." + _IDENT_PART + r")*)",
                rest,
            )
        ]
        return ("mutual", names, attrs)

    if kw in _PRUNABLE_DECLS or kw in ("namespace", "end", "section", "class", "instance", "axiom"):
        nm = re.match(r"\s+(" + _IDENT_PART + r"(?:\." + _IDENT_PART + r")*)", rest)
        if nm:
            cand = nm.group(1)
            if cand not in (":", ":=", "where", "extends") and not cand.startswith("("):
                return (kw, [cand], attrs)
    return (kw, [], attrs)


def _extract_idents(text: str) -> list[str]:
    return [
        m.group(0) for m in _TOKEN_RE.finditer(text)
        if m.group(0)[0] not in ('"', "'", "@")
    ]


def canonicalize(src: str) -> str:
    """Return canonical comment- and whitespace-free Lean code for length measurement.

    1. When OMA.solution is present, prunes top-level declarations unreachable from OMA.solution
       (keeping implicitly-used roots such as instances, @[simp] lemmas, macros, and attributes).
    2. Replaces file-local declaration names and file-local namespace names with fixed-width `_L`.
    Falls back to `strip(src)` if `lean_scan` reports an ambiguous/error issue.
    """
    code, has_issue = _strip_comments_preserve_lines(src)
    if has_issue:
        return re.sub(r"\s+", "", code)
    blocks = _split_top_level_blocks(code)
    if not blocks:
        return ""

    ns_stack: list[tuple[str, list[str]]] = []
    parsed: list[dict] = []
    local_namespaces: set[str] = set()

    def current_ns() -> list[str]:
        segs: list[str] = []
        for kind, parts in ns_stack:
            if kind == "ns":
                segs.extend(parts)
        return segs

    for idx, blk in enumerate(blocks):
        kw, names, attrs = _parse_block_header(blk)
        if kw == "namespace" and names:
            ns_stack.append(("ns", names[0].split(".")))
            full_ns = ".".join(current_ns())
            if full_ns and full_ns != "OMA":
                local_namespaces.add(full_ns)
            if names[0] != "OMA":
                local_namespaces.add(names[0])
            parsed.append({
                "idx": idx, "text": blk, "kw": kw, "names": names,
                "full_names": [], "ns": current_ns(), "attrs": attrs,
                "prunable": False, "passive": True,
            })
            continue
        if kw == "section":
            ns_stack.append(("sec", names[0].split(".") if names else []))
            parsed.append({
                "idx": idx, "text": blk, "kw": kw, "names": names,
                "full_names": [], "ns": current_ns(), "attrs": attrs,
                "prunable": False, "passive": True,
            })
            continue
        if kw == "end":
            if ns_stack:
                if names:
                    end_parts = names[0].split(".")
                    if ns_stack[-1][1] == end_parts:
                        ns_stack.pop()
                    else:
                        for k in range(len(ns_stack) - 1, -1, -1):
                            if ns_stack[k][1] == end_parts:
                                ns_stack.pop(k)
                                break
                        else:
                            ns_stack.pop()
                else:
                    ns_stack.pop()
            parsed.append({
                "idx": idx, "text": blk, "kw": kw, "names": names,
                "full_names": [], "ns": current_ns(), "attrs": attrs,
                "prunable": False, "passive": True,
            })
            continue

        ns = current_ns()
        full_names = [".".join(ns + [nm]) if ns else nm for nm in names]
        is_sol = any(fn == "OMA.solution" for fn in full_names)
        prunable = (
            (kw in _PRUNABLE_DECLS or (kw == "mutual" and bool(full_names)))
            and not is_sol
            and not _has_non_benign_attr(attrs)
        )
        parsed.append({
            "idx": idx, "text": blk, "kw": kw, "names": names,
            "full_names": full_names, "ns": ns, "attrs": attrs,
            "prunable": prunable, "passive": kw in _PASSIVE_ROOT_KEYWORDS, "is_sol": is_sol,
        })

    if any(item.get("is_sol") for item in parsed):
        name_to_blocks: dict[str, set[int]] = {}
        for item in parsed:
            if not item["prunable"]:
                continue
            for fn in item["full_names"]:
                parts = fn.split(".")
                for k in range(len(parts)):
                    name_to_blocks.setdefault(".".join(parts[k:]), set()).add(item["idx"])

        kept: set[int] = set()
        queue: deque[int] = deque()
        for item in parsed:
            if not item["prunable"]:
                kept.add(item["idx"])
                queue.append(item["idx"])  # passive ones too: `variable (F : Family r)` uses Family in every theorem

        while queue:
            item = parsed[queue.popleft()]
            ns_prefix = ".".join(item["ns"])
            for tok in _extract_idents(item["text"]):
                targets: set[int] = set()
                if tok in name_to_blocks:
                    targets |= name_to_blocks[tok]
                if ns_prefix:
                    qual = f"{ns_prefix}.{tok}"
                    if qual in name_to_blocks:
                        targets |= name_to_blocks[qual]
                if "." in tok:
                    parts = tok.split(".")
                    # x.helper (generalized field notation) and A.B.helper: any dotted part or tail may name a
                    # local declaration, so keep every match (counting too much is safe, too little is not)
                    for k in range(len(parts)):
                        for cand in (parts[k], ".".join(parts[k:])):
                            if cand in name_to_blocks:
                                targets |= name_to_blocks[cand]
                for t in targets:
                    if t not in kept:
                        kept.add(t)
                        queue.append(t)

        surviving = [item for item in parsed if item["idx"] in kept]
    else:
        surviving = parsed

    local_exact: set[str] = set()
    for item in surviving:
        if item["kw"] in _PRUNABLE_DECLS or item["kw"] == "mutual":
            for raw_name, full_name in zip(item["names"], item["full_names"]):
                if full_name == "OMA.solution":
                    continue
                local_exact.add(full_name)
                local_exact.add(raw_name)
                parts = full_name.split(".")
                for k in range(len(parts)):
                    cand = ".".join(parts[k:])
                    if cand not in ("OMA.solution", "OMA"):
                        local_exact.add(cand)

    all_local = local_exact | {ns for ns in local_namespaces if ns != "OMA"}
    # last part of a local declaration with a dotted name (theorem Foo.bar): used as x.bar, it is a helper name too
    field_local = {fn.rsplit(".", 1)[1] for item in surviving if item["kw"] in _PRUNABLE_DECLS or item["kw"] == "mutual"
                   for raw, fn in zip(item["names"], item["full_names"]) if "." in raw and fn != "OMA.solution"}

    def _replace_tok(m: re.Match) -> str:
        tok = m.group(0)
        if tok[0] in ('"', "'", "@"):
            return tok
        if tok in all_local:
            return "_L"
        if "." in tok:
            head, rest = tok.split(".", 1)
            if head in all_local:
                head = "_L"
            tail = rest.split(".")
            if tail[-1] in field_local:
                tail[-1] = "_L"
            return ".".join([head] + tail)
        return tok

    out_parts = [
        _TOKEN_RE.sub(_replace_tok, item["text"]) if all_local else item["text"]
        for item in surviving
    ]
    return re.sub(r"\s+", "", "".join(out_parts))


def extract_headers(src: str) -> list[str]:
    """Extract normalized `-- Credit:` and `-- Source:` header lines from a Lean file."""
    headers: list[str] = []
    for line in src.splitlines():
        m = _HEADER_RE.match(line)
        if m:
            headers.append(re.sub(r"\s+", " ", m.group(1).strip()))
    return headers


def missing_headers(old_src: str, new_src: str) -> list[str]:
    """Return any `-- Credit:` / `-- Source:` lines present in old_src but missing in new_src."""
    old_headers = extract_headers(old_src)
    if not old_headers:
        return []
    new_set = set(extract_headers(new_src))
    return [h for h in old_headers if h not in new_set]


def length(path: str) -> int:
    return len(canonicalize(open(path, encoding="utf-8", errors="replace").read()))


def shorter(old: int, new: int) -> bool:
    return new <= old * MIN_RATIO and old - new >= MIN_CHARS


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--check-headers":
        old_txt = open(sys.argv[2], encoding="utf-8", errors="replace").read()
        new_txt = open(sys.argv[3], encoding="utf-8", errors="replace").read()
        missing = missing_headers(old_txt, new_txt)
        if missing:
            for line in missing:
                print(line, file=sys.stderr)
            sys.exit(1)
        sys.exit(0)
    elif len(sys.argv) == 3:
        if sys.argv[1] == "-":
            sys.stdin.reconfigure(encoding="utf-8", errors="replace", newline=None)
            o = len(canonicalize(sys.stdin.read()))
        else:
            o = length(sys.argv[1])
        n = length(sys.argv[2])
        print(("shorter" if shorter(o, n) else "not_shorter"), n, o)
    else:
        print(length(sys.argv[1]))
