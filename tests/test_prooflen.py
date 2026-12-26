#!/usr/bin/env python3
"""tools/prooflen.py: canonical proof length (dead declarations & local helper names ignored) and header preservation."""
import subprocess, sys, tempfile, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import prooflen  # noqa: E402


class ProofLenTest(unittest.TestCase):
    def test_comments_and_whitespace_ignored(self):
        self.assertEqual(prooflen.strip("a b\n  c -- note\n/- x /- nested -/ y -/d"), "abcd")

    def test_comment_marker_inside_string_is_not_a_comment(self):
        self.assertEqual(prooflen.strip('s := "-- x /- y" ++ t'), 's:="--x/-y"++t')

    def test_lean_lexing_of_tokens_that_look_like_comments(self):
        # Lean reads these as code (12 Dec: each made a simpler scanner drop real code as a comment)
        self.assertEqual(prooflen.strip("have «/-» : True := trivial\nexact foo"), "have«/-»:True:=trivialexactfoo")
        self.assertEqual(prooflen.strip("def c := '«' -- »\nx"), "defc:='«'x")
        self.assertEqual(prooflen.strip("def c := '\"' -- \"\nx"), "defc:='\"'x")
        self.assertEqual(prooflen.strip('def a := r"\\" -- x\ny'), 'defa:=r"\\"y')
        self.assertEqual(prooflen.strip('def a := r#"""# -- x\ny'), 'defa:=r#"""#y')
        self.assertEqual(prooflen.strip("/--/ -/x"), "x")             # /-- is a doc comment: /--/ does not close it
        self.assertEqual(prooflen.strip("/-/-/x"), "x")               # /- skips one character: /-/-/ is closed
        self.assertEqual(prooflen.strip("/-! a /- b -/ c -/x"), "x")
        self.assertEqual(prooflen.strip("theorem h' : f '' s = x'' := h₁'"), "theoremh':f''s=x'':=h₁'")

    def test_padding_never_makes_a_proof_shorter(self):
        body = "theorem t : 1 + 1 = 2 := by\n" + "  norm_num [Nat.add_comm, Nat.mul_comm]\n" * 3
        for trick in ["def c := '«'\ndef s := \"» /-\"\n", "def c := '\"'\ndef s := \"/-\"\n",
                      "def a := r\"\\\"\ndef s := \"/-\"\n", "def a := r#\"\"\"#\ndef s := \"/-\"\n",
                      "def s := s!\"{\"/-\"}\"\n", "def c := '«' -- »  /-\n", "/--/ -/--\n", "def S := {x : Int //-1 < x}\n",
                      "def f := Id.run do let x <--1; pure x /-\n", "def a := ∑''«' /- »\n", "def a := 0x1F'«' -- » /-\n",
                      "def a := x.r\"\\\"/-\"\n", "def a := 1.e5'«' -- » /-\n", "have «/-» : True := trivial\n"]:
            padded = trick + body + "-- -/\n"
            self.assertIn("norm_num[Nat.add_comm,Nat.mul_comm]" * 3, prooflen.strip(padded), trick)
            self.assertGreaterEqual(len(prooflen.strip(padded)), len(prooflen.strip(body)), trick)

    def test_text_after_a_lean_error_counts(self):
        # Lean fails on these, reports it and parses on (running any #eval) from a point the scan cannot follow.
        line = "theorem t : 1 + 1 = 2 := by norm_num [Nat.add_comm, Nat.mul_comm]\n"
        body = "theorem t : 1 + 1 = 2 := by\n" + "  norm_num [Nat.add_comm, Nat.mul_comm]\n"
        for padded in ["def a := ('xy'--" + line, "def b := 1+'xy'--" + line, "def b := 1+'x'--" + line,
                       "def c := f ''\u00ab\n" + body + "def d := \u00bb\n", "def s := \"\\q\n" + body + "-- \"\n",
                       "def e := \u2211' x'--" + line]:
            self.assertIn("norm_num[Nat.add_comm,Nat.mul_comm]", prooflen.strip(padded), padded)

    def test_thresholds(self):
        self.assertTrue(prooflen.shorter(1000, 950))       # exactly 5% and 50 characters
        self.assertFalse(prooflen.shorter(1000, 951))      # under 5%
        self.assertFalse(prooflen.shorter(100, 81))        # 19% but only 19 characters
        self.assertTrue(prooflen.shorter(100, 80))

    def test_piped_upstream_proof_matches_file(self):
        with tempfile.TemporaryDirectory() as d:
            proof = Path(d) / "proof.lean"
            proof.write_bytes("by -- comment\r\n  exact h₁\r\n".encode())
            cmd = [sys.executable, "-I", str(ROOT / "tools/prooflen.py")]
            expected = subprocess.check_output([*cmd, proof, proof])
            self.assertEqual(subprocess.check_output([*cmd, "-", proof], input=proof.read_bytes()), expected)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as d:
            old, new, same = (Path(d) / n for n in ("old.lean", "new.lean", "same.lean"))
            old.write_text("by\n" + "  simp [h]\n" * 20)
            new.write_text("by simp [h]\n")
            same.write_text("-- golfed\nby\n" + "simp [h]\n" * 20)
            run = lambda a, b: subprocess.run([sys.executable, "-I", str(ROOT / "tools/prooflen.py"), str(a), str(b)],
                                              capture_output=True, text=True, check=True).stdout.split()
            self.assertEqual(run(old, new), ["shorter", "9", "142"])
            self.assertEqual(run(old, same)[0], "not_shorter")

    def test_deleting_unused_declarations_is_not_shorter(self):
        old_src = """\
import Mathlib

namespace OMA.RamseyPart

private def unused_template_mask : Nat := 123456789012345678901234567890

private lemma unused_checker_block (n : Nat) : n + 0 = n := by
  simp
  omega

private lemma used_helper (n : Nat) : n = n := rfl

theorem part_proof : 1 + 1 = 2 := by
  have h := used_helper 1
  omega

end OMA.RamseyPart

theorem OMA.solution : 1 + 1 = 2 := OMA.RamseyPart.part_proof
"""
        new_src = """\
import Mathlib

namespace OMA.RamseyPart

private lemma used_helper (n : Nat) : n = n := rfl

theorem part_proof : 1 + 1 = 2 := by
  have h := used_helper 1
  omega

end OMA.RamseyPart

theorem OMA.solution : 1 + 1 = 2 := OMA.RamseyPart.part_proof
"""
        self.assertEqual(len(prooflen.canonicalize(old_src)), len(prooflen.canonicalize(new_src)))
        self.assertFalse(prooflen.shorter(len(prooflen.canonicalize(old_src)), len(prooflen.canonicalize(new_src))))

    def test_renaming_local_helpers_and_namespace_is_not_shorter(self):
        old_src = """\
import Mathlib

namespace OMA.VeryLongProblemNamespaceName

private lemma very_long_descriptive_helper_lemma_one (n : Nat) : n = n := rfl

private lemma very_long_descriptive_helper_lemma_two (n : Nat) : n + 0 = n := by
  have h := very_long_descriptive_helper_lemma_one n
  omega

theorem very_long_main_proof_theorem : 1 + 1 = 2 := by
  have h1 := very_long_descriptive_helper_lemma_one 1
  have h2 := very_long_descriptive_helper_lemma_two 1
  omega

end OMA.VeryLongProblemNamespaceName

theorem OMA.solution : 1 + 1 = 2 := OMA.VeryLongProblemNamespaceName.very_long_main_proof_theorem
"""
        new_src = """\
import Mathlib

namespace A

private lemma a (n : Nat) : n = n := rfl

private lemma b (n : Nat) : n + 0 = n := by
  have h := a n
  omega

theorem c : 1 + 1 = 2 := by
  have h1 := a 1
  have h2 := b 1
  omega

end A

theorem OMA.solution : 1 + 1 = 2 := A.c
"""
        self.assertEqual(prooflen.canonicalize(old_src), prooflen.canonicalize(new_src))
        self.assertFalse(prooflen.shorter(len(prooflen.canonicalize(old_src)), len(prooflen.canonicalize(new_src))))

    def test_combined_dead_code_and_renaming_is_not_shorter(self):
        old_src = """\
import Mathlib

namespace OMA.TemplateProof

private def dead_mask_1 : Nat := 999999999999999999999
private def dead_mask_2 : Nat := 888888888888888888888

private lemma descriptive_core_step (n : Nat) : n = n := rfl

theorem descriptive_entry_point : 2 + 2 = 4 := by
  have := descriptive_core_step 2
  omega

end OMA.TemplateProof

theorem OMA.solution : 2 + 2 = 4 := OMA.TemplateProof.descriptive_entry_point
"""
        new_src = """\
import Mathlib

namespace X

private lemma f (n : Nat) : n = n := rfl

theorem g : 2 + 2 = 4 := by
  have := f 2
  omega

end X

theorem OMA.solution : 2 + 2 = 4 := X.g
"""
        self.assertEqual(len(prooflen.canonicalize(old_src)), len(prooflen.canonicalize(new_src)))

    def test_implicit_simp_and_instance_are_kept(self):
        with_simp = """\
import Mathlib

@[simp]
private lemma my_simp_rule (n : Nat) : n + 0 = n := by omega

theorem OMA.solution (n : Nat) : n + 0 = n := by simp
"""
        without_simp = """\
import Mathlib

theorem OMA.solution (n : Nat) : n + 0 = n := by simp
"""
        self.assertGreater(len(prooflen.canonicalize(with_simp)), len(prooflen.canonicalize(without_simp)))

    def test_genuine_shorter_proof_is_still_shorter(self):
        old_src = """\
import Mathlib

private lemma step1 (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [Nat.succ_add, ih]

theorem OMA.solution (n : Nat) : n + 0 = n := by
  have h1 := step1 n
  have h2 : n + 0 = n := by exact h1
  exact h2
"""
        new_src = """\
import Mathlib

theorem OMA.solution (n : Nat) : n + 0 = n := Nat.add_zero n
"""
        o = len(prooflen.canonicalize(old_src))
        n = len(prooflen.canonicalize(new_src))
        self.assertTrue(prooflen.shorter(o, n))

    def test_helper_used_by_dot_notation_still_counts(self):
        # h.big_helper (generalized field notation) uses Nat.big_helper: it is not dead code
        used = """\
import Mathlib

namespace OMA.P1

theorem Nat.big_helper (n : Nat) (h : 0 < n) : n ≠ 0 := by
  intro hn
  subst hn
  exact absurd h (lt_irrefl 0)

theorem main (n : Nat) (h : 0 < n) : n ≠ 0 := (show 0 < n from h).big_helper' |> fun x => x

end OMA.P1

theorem OMA.solution (n : Nat) (h : 0 < n) : n ≠ 0 := OMA.P1.main n h
"""
        dot = used.replace("(show 0 < n from h).big_helper' |> fun x => x", "n.big_helper h")
        bare = used.replace("theorem Nat.big_helper (n : Nat) (h : 0 < n) : n ≠ 0 := by\n  intro hn\n  subst hn\n"
                            "  exact absurd h (lt_irrefl 0)\n", "")
        self.assertIn("intro", prooflen.canonicalize(dot))
        self.assertGreater(len(prooflen.canonicalize(dot)), len(prooflen.canonicalize(bare)))

    def test_renaming_a_dot_notation_helper_is_not_shorter(self):
        src = """\
import Mathlib

namespace OMA.P2

theorem Nat.NAME (n : Nat) (h : 0 < n) : n ≠ 0 := Nat.pos_iff_ne_zero.mp h

theorem main (n : Nat) (h : 0 < n) : n ≠ 0 := n.NAME h

theorem main2 (n : Nat) (h : 0 < n) : n ≠ 0 := n.NAME h

end OMA.P2

theorem OMA.solution (n : Nat) (h : 0 < n) : n ≠ 0 := OMA.P2.main2 n h
"""
        long, short = src.replace("NAME", "very_long_descriptive_name"), src.replace("NAME", "q")
        self.assertEqual(prooflen.canonicalize(long), prooflen.canonicalize(short))

    def test_helpers_used_after_symbols_or_through_variable_still_count(self):
        # seen on main (16 Dec): ↥cusp, rw [<-lR ...], -h in linear_combination, and `variable (F : Family r)`
        base = """\
import Mathlib

namespace OMA.P3

private def cusp : Set Nat := {n | 2 ≤ n ∧ n ≠ 3 ∧ n ≠ 5 ∧ n ≠ 7 ∧ n ≠ 11 ∧ n ≠ 13 ∧ n ≠ 17 ∧ n ≠ 19}

lemma lR (n : Nat) : n + 0 = n := by simp only [Nat.add_zero, Nat.zero_add, Nat.add_comm, Nat.add_assoc]

abbrev Family (r : Nat) := Fin r → Nat

variable (F : Family 3)

theorem main : F 0 = F 0 + 0 := by
  have : (4 : Nat) ∈ (↥cusp : Type) ∨ True := Or.inr trivial
  rw [<-lR (F 0)]
  simp

end OMA.P3

theorem OMA.solution (F : Fin 3 → Nat) : F 0 = F 0 + 0 := OMA.P3.main F
"""
        canon = prooflen.canonicalize(base)
        for kept in ("n≠17", "Nat.add_assoc", "Fin_→Nat".replace("_", "r")):
            self.assertIn(kept, canon)

    def test_internal_identifier_punctuation_keeps_reachable_helper(self):
        src = """\
import Init
private theorem zero_add_aux (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem OMA.solution : type_of% @Nat.zero_add := zero_add_aux
"""
        expected = prooflen.canonicalize(src)
        self.assertIn("congrArg", expected)
        direct = "import Init\ntheorem OMA.solution : type_of% @Nat.zero_add := fun n => Nat.add_comm 0 n\n"
        for mark in "'!?":
            with self.subTest(mark=mark):
                old = prooflen.canonicalize(src.replace("zero_add_aux", f"zero_add{mark}_aux"))
                self.assertEqual(old, expected)
                self.assertTrue(prooflen.shorter(len(old), len(prooflen.canonicalize(direct))))

    def test_header_preservation(self):
        old_src = """\
import Mathlib
-- Credit: @alice
-- Source: Ramsey R(4,5) part 12
theorem OMA.solution : True := trivial
"""
        kept_src = """\
import Mathlib
-- Credit: @alice
-- Credit: @bob
-- Source: Ramsey R(4,5) part 12
theorem OMA.solution : True := trivial
"""
        dropped_credit = """\
import Mathlib
-- Source: Ramsey R(4,5) part 12
theorem OMA.solution : True := trivial
"""
        dropped_source = """\
import Mathlib
-- Credit: @alice
theorem OMA.solution : True := trivial
"""
        self.assertEqual(prooflen.missing_headers(old_src, kept_src), [])
        self.assertEqual(prooflen.missing_headers(old_src, dropped_credit), ["-- Credit: @alice"])
        self.assertEqual(prooflen.missing_headers(old_src, dropped_source), ["-- Source: Ramsey R(4,5) part 12"])

        with tempfile.TemporaryDirectory() as d:
            p_old, p_kept, p_drop = (Path(d) / n for n in ("old.lean", "kept.lean", "drop.lean"))
            p_old.write_text(old_src)
            p_kept.write_text(kept_src)
            p_drop.write_text(dropped_credit)
            ok = subprocess.run([sys.executable, "-I", str(ROOT / "tools/prooflen.py"), "--check-headers", str(p_old), str(p_kept)],
                                capture_output=True, text=True)
            bad = subprocess.run([sys.executable, "-I", str(ROOT / "tools/prooflen.py"), "--check-headers", str(p_old), str(p_drop)],
                                 capture_output=True, text=True)
            self.assertEqual(ok.returncode, 0)
            self.assertEqual(bad.returncode, 1)
            self.assertIn("-- Credit: @alice", bad.stderr)


if __name__ == "__main__":
    unittest.main()
