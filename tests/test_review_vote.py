import base64
import contextlib
import datetime as dt
import importlib.util
import io
import json
import os
import re
import sys
import tempfile
import threading
import unittest
import zlib
from pathlib import Path
from unittest import mock

os.environ.setdefault("REPO", "o/r")
TOOLS = Path(__file__).resolve().parents[1] / "tools"
sys.path.insert(0, str(TOOLS))
spec = importlib.util.spec_from_file_location("review_vote", TOOLS / "review_vote.py")
rv = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rv)

NOW = rv.pv.NOW


def iso(t):
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")


def issue(n, *, labeled=True, title=None, updated=None, created=None, pr=False):
    i = {"number": n, "title": title or f"Review: p-{n}", "labels": [{"name": rv.LABEL}] if labeled else [],
         "updated_at": iso(updated or NOW - dt.timedelta(hours=1)),
         "created_at": iso(created or NOW - dt.timedelta(days=3)), "user": {"login": "rep"}, "body": ""}
    if pr:
        i["pull_request"] = {}
    return i


class FakeApi:
    """Answers the two listing calls; records every other call."""

    def __init__(self, fresh, labeled):
        self.fresh, self.labeled, self.calls = fresh, labeled, []

    def __call__(self, path, method="GET", fields=None, paginate=False):
        self.calls.append((method, path, paginate))
        if path.startswith("search/issues"):
            return {"items": self.fresh}
        if path.startswith(f"repos/{rv.REPO}/issues?"):
            return self.labeled
        return None


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.state = os.path.join(self.tmp.name, "state.json")
        patches = [mock.patch.object(rv.pv, "_searches", []), mock.patch.object(rv.pv, "SEARCH_UNTIL", None),
                   mock.patch.object(rv, "STATE_PATH", self.state), mock.patch.object(rv, "DRY", False),
                   mock.patch.object(rv, "WRITE_GAP", 0), mock.patch.object(rv.time, "sleep"),
                   mock.patch.object(rv.proposal_check, "known_catalogue", return_value=(set(), None)),
                   mock.patch.object(rv, "maintainer_reviewed", return_value={})]
        for p in patches:
            p.start()
            self.addCleanup(p.stop)
        rv._writes.update(n=0, last=0.0, reserve=0)
        rv.PENDING.clear()
        rv._throttled.clear()

    def tearDown(self):
        self.tmp.cleanup()

    def run_main(self, fresh, labeled, process=None):
        fake = FakeApi(fresh, labeled)
        seen = []

        def proc(it, ids, reviewed):
            seen.append(it["number"])
            return process(it) if process else None
        with mock.patch.object(rv, "api", fake), mock.patch.object(rv, "process", proc):
            rv.main()
        return seen, fake

    def saved(self):
        return json.loads(Path(self.state).read_text())

    def put(self, st):
        Path(self.state).write_text(json.dumps(st))


class ListReports(Base):
    def test_labeled_set_comes_from_the_uncapped_issues_list(self):
        labeled = [issue(n) for n in range(1, 1301)] + [issue(5000, pr=True), issue(5001, title="Bug: x")]
        fake = FakeApi([issue(9000, labeled=False)], labeled)
        with mock.patch.object(rv, "api", fake):
            fresh, lab = rv.list_reports()
        self.assertEqual([i["number"] for i in fresh], [9000])
        self.assertEqual(len(lab), 1300)  # past the 1,000 search cap; pull requests and other titles dropped
        lists = [c for c in fake.calls if c[1].startswith(f"repos/{rv.REPO}/issues?")]
        self.assertEqual(len(lists), 1)
        self.assertTrue(lists[0][2], "the issues list must be paginated")
        self.assertIn("labels=review-report", lists[0][1])
        searches = [c for c in fake.calls if c[1].startswith("search/")]
        self.assertTrue(all("-label" in urllib_unquote(c[1]) for c in searches), "search only for never-tallied reports")

    def test_listing_counts_toward_the_voter_search_limit(self):
        with mock.patch.object(rv, "api", FakeApi([], [])), mock.patch.object(rv.pv, "_searches", []) as searches:
            rv.list_reports()
        self.assertEqual(len(searches), 1)

    def test_listing_throttle_keeps_pending_state_and_stops_requests(self):
        state = {"7": {"pending": True, "t": "", "c": 2}}
        for error in ("HTTP 429", "403 secondary rate limit"):
            self.put(state)
            with self.subTest(error=error), mock.patch.object(rv, "api", side_effect=RuntimeError(error)) as api:
                rv.main()
                self.assertEqual(api.call_count, 1)
                self.assertEqual(self.saved(), state)

    def test_search_error_is_retried_not_dropped(self):
        calls = {"n": 0}

        def flaky(path, method="GET", fields=None, paginate=False):
            if path.startswith("search/"):
                calls["n"] += 1
                if calls["n"] == 1:
                    raise RuntimeError("HTTP 502")
                return {"items": [issue(7, labeled=False)]}
            return []
        with mock.patch.object(rv, "api", flaky), mock.patch.object(rv.time, "sleep"):
            fresh, _ = rv.list_reports()
        self.assertEqual([i["number"] for i in fresh], [7])


def urllib_unquote(s):
    import urllib.parse
    return urllib.parse.unquote(s)


class SkipUnchanged(Base):
    def test_unchanged_reports_are_skipped_on_the_next_pass(self):
        reports = [issue(1), issue(2), issue(3)]
        seen, _ = self.run_main([], reports)
        self.assertEqual(sorted(seen), [1, 2, 3])
        reports[1] = issue(2, updated=NOW - dt.timedelta(minutes=5))  # a new vote
        seen, _ = self.run_main([], reports)
        self.assertEqual(seen, [2])

    def test_report_is_read_again_when_its_24h_window_opens(self):
        created = NOW - dt.timedelta(hours=23)
        r = issue(1, created=created, updated=created)
        self.run_main([], [r])
        st = self.saved()
        self.assertIn("1", st)
        # same report, next pass after the window opened
        st["1"]["t"] = iso(created + dt.timedelta(hours=23, minutes=30))
        self.put(st)
        with mock.patch.object(rv.pv, "NOW", created + dt.timedelta(hours=24, minutes=1)):
            seen, _ = self.run_main([], [r])
        self.assertEqual(seen, [1])

    def test_revisit_after_revisit_hours(self):
        r = issue(1)
        self.run_main([], [r])
        st = self.saved()
        st["1"]["t"] = iso(NOW - dt.timedelta(hours=rv.REVISIT_HOURS + 1))
        self.put(st)
        seen, _ = self.run_main([], [r])
        self.assertEqual(seen, [1])

    def test_retry_and_errors_are_read_again(self):
        def p(it):
            if it["number"] == 1:
                return "retry"
            if it["number"] == 2:
                raise RuntimeError("boom")
        self.run_main([], [issue(1), issue(2), issue(3)], p)
        st = self.saved()
        # a failed read keeps only its time and issue revision (it goes to the back of the queue) and never counts as read
        self.assertEqual((set(st["1"]), set(st["2"])), ({"t", "error"}, {"t", "error"}))
        self.assertIn("u", st["3"])
        seen, _ = self.run_main([], [issue(1), issue(2), issue(3)])
        self.assertEqual(seen, [1, 2])

    def test_closed_reports_leave_the_state(self):
        self.run_main([], [issue(1), issue(2)])
        self.run_main([], [issue(2)])
        self.assertEqual(set(self.saved()), {"2"})

    def test_never_tallied_first_then_least_recently_processed(self):
        st = {"1": {"u": "x", "t": iso(NOW - dt.timedelta(hours=1))}, "2": {"u": "x", "t": iso(NOW - dt.timedelta(hours=3))}}
        self.put(st)
        seen, _ = self.run_main([issue(9, labeled=False)], [issue(1), issue(2), issue(3)])
        self.assertEqual(seen, [9, 3, 2, 1])

    def test_state_is_saved_during_the_pass(self):
        """A pass killed by the job's time limit (no final save) still keeps the reports it read."""
        def p(it):
            if it["number"] == 30:
                raise KeyboardInterrupt  # stands for the runner's cancellation
        with mock.patch.object(rv, "SAVE_EVERY", 10), self.assertRaises(KeyboardInterrupt):
            self.run_main([], [issue(n) for n in range(1, 41)], p)
        self.assertEqual(len(self.saved()), 20)
        seen, _ = self.run_main([], [issue(n) for n in range(1, 41)])
        self.assertEqual(seen, list(range(21, 41)))  # the next pass skips the 20 saved ones

    def test_no_state_file_processes_everything(self):
        with mock.patch.object(rv, "STATE_PATH", ""):
            seen, _ = self.run_main([], [issue(1), issue(2)])
            seen2, _ = self.run_main([], [issue(1), issue(2)])
        self.assertEqual((sorted(seen), sorted(seen2)), ([1, 2], [1, 2]))


class Throttle(Base):
    def test_writes_are_capped_per_pass(self):
        written = []

        def p(it):
            rv.write(f"repos/o/r/issues/{it['number']}/comments", "POST", {"body": "t"})
            written.append(it["number"])
        with mock.patch.object(rv, "MAX_WRITES", 2):
            seen, fake = self.run_main([], [issue(1), issue(2), issue(3), issue(4)], p)
        self.assertEqual(written, [1, 2])
        self.assertEqual(seen, [1, 2, 3])  # the third hit the cap and stopped the pass
        self.assertEqual(set(self.saved()), {"1", "2"})  # 3 and 4 are taken first next time
        self.assertEqual(len([c for c in fake.calls if c[0] == "POST"]), 2)

    def test_writes_are_spaced(self):
        sleeps = []
        with mock.patch.object(rv, "WRITE_GAP", 1.0), mock.patch.object(rv.time, "sleep", sleeps.append), \
                mock.patch.object(rv, "api", lambda *a, **k: None):
            rv.write("a", "POST", {})
            rv.write("b", "POST", {})
        self.assertEqual(len(sleeps), 1)
        self.assertGreater(sleeps[0], 0.5)

    def test_throttled_during_write_gap(self):
        with mock.patch.object(rv, "WRITE_GAP", 1.0), mock.patch.object(rv, "api") as api, \
                mock.patch.object(rv.time, "sleep", lambda _: rv._throttled.set()):
            rv.write("a", "POST", {})
            with self.assertRaisesRegex(RuntimeError, "429"):
                rv.write("b", "POST", {})
        api.assert_called_once_with("a", "POST", {})

    def test_tally_comment_goes_through_the_throttle(self):
        with mock.patch.object(rv, "api", return_value=[]) as api, mock.patch.object(rv, "MAX_WRITES", 0):
            with self.assertRaises(rv.WriteBudget):
                rv.comment(5, "body")
        self.assertFalse([c for c in api.call_args_list if c.args[1:2] == ("POST",)])


def report(n, *, created, updated=None, comments=1, finding="The formal statement does not say what the problem says"):
    """A labeled report made with the form, as the Issues list API returns it."""
    i = issue(n, created=created, updated=updated or created)
    i["comments"] = comments
    i["body"] = f"### Problem or step id\n\np-{n}\n\n### Finding\n\n{finding}\n\n### Evidence\n\nhttps://example.org/{n}\n"
    return i


class LeadingBOM(Base):
    def test_form_heading(self):
        form = report(7, created=NOW)["body"]
        self.assertEqual(rv.target(rv.sections("\ufeff" + form)), rv.target(rv.sections(form)))

    def test_only_a_bom_at_the_start_of_a_comment_is_ignored(self):
        bodies = ["\ufeff/confirm checked", "\ufeff/object.", "\ufeff> /confirm", "\ufeff`/object`",
                  "text\n\ufeff/confirm", "\u200b/object", "\ufeff\ufeff/confirm"]
        comments = [{"body": b, "user": {"login": f"u{k}", "type": "User"}} for k, b in enumerate(bodies)]
        r = report(7, created=NOW, comments=len(comments))
        with mock.patch.object(rv, "comments_of", return_value=comments), mock.patch.object(rv, "comment"), \
                mock.patch.object(rv.pv, "qualifies", return_value=(True, "contributor")) as qualifies:
            rv.process(r, {"p-7"}, {})
        self.assertEqual(qualifies.call_args_list, [mock.call("u0", strict=True), mock.call("u1", strict=False)])
        self.assertEqual((r["_votes"]["c"], r["_votes"]["b"]), (1, 1))


class GitHub:
    """A mocked API for whole passes through the real process(): listing, comments, contents, the Git Data API
    (main is a commit counter; `files` holds the JSON files at main), writes. `race` ref updates fail as if main had
    moved, after `mover` (if given) changed the files."""

    def __init__(self, labeled, votes, files=None, race=0, mover=None):
        self.labeled, self.votes, self.calls, self.written = labeled, votes, [], []
        self.files, self.race, self.mover, self.head, self.commits = dict(files or {}), race, mover, 1, []
        self.blob_fail = 0   # GET git/blobs answers a spurious 404 this many times
        self._staged = None

    def __call__(self, path, method="GET", fields=None, paginate=False):
        self.calls.append((method, path))
        if path == f"repos/{rv.REPO}/git/ref/heads/main":
            return {"object": {"sha": f"c{self.head}"}}
        if path.startswith(f"repos/{rv.REPO}/git/commits/") and method == "GET":
            return {"tree": {"sha": f"t{self.head}"}}
        m = re.match(rf"repos/{rv.REPO}/git/trees/(.+)$", path)
        if m and method == "GET":   # main's tree: its directories, then each directory's files
            sha = m.group(1)
            if sha.startswith("tdir:"):
                d = sha[5:]
                return {"tree": [{"path": k[len(d) + 1:], "type": "blob", "sha": "blob:" + k}
                                 for k in self.files if k.startswith(d + "/") and "/" not in k[len(d) + 1:]]}
            dirs = sorted({k.split("/")[0] for k in self.files if "/" in k} | {"content"})
            return {"tree": [{"path": d, "type": "tree", "sha": "tdir:" + d} for d in dirs]}
        m = re.match(rf"repos/{rv.REPO}/git/blobs/blob:(.+)$", path)
        if m and method == "GET":
            if self.blob_fail:
                self.blob_fail -= 1
                raise RuntimeError("GET git/blobs: HTTP 404 Not Found")
            return {"content": base64.b64encode(json.dumps(self.files[m.group(1)]).encode()).decode()}
        if path == f"repos/{rv.REPO}/git/trees" and method == "POST":
            self._staged = {e["path"]: json.loads(e["content"]) for e in fields["tree"]}
            return {"sha": "tnew"}
        if path == f"repos/{rv.REPO}/git/commits" and method == "POST":
            self._message = fields["message"]
            return {"sha": "cnew"}
        if path == f"repos/{rv.REPO}/git/refs/heads/main" and method == "PATCH":
            if self.race:
                self.race -= 1
                if self.mover:
                    self.mover(self.files)
                self.head += 1
                raise RuntimeError("PATCH git/refs/heads/main: HTTP 422 Update is not a fast forward")
            self.files.update(self._staged)
            self.written += list(self._staged.values())
            self.commits.append((self._message, sorted(self._staged)))
            self.head += 1
            return {}
        if path.startswith("search/issues"):
            return {"items": []}
        if path.startswith(f"repos/{rv.REPO}/issues?"):
            return self.labeled
        m = re.match(rf"repos/{rv.REPO}/issues/(\d+)/comments\?", path)
        if m and method == "GET":
            return [{"id": k, "user": {"login": u, "type": "User"}, "body": "/confirm checked"}
                    for k, u in enumerate(self.votes.get(int(m.group(1)), []))]
        m = re.match(rf"repos/{rv.REPO}/issues/(\d+)$", path)
        if m and method == "GET":
            return {"state": "open", **next(i for i in self.labeled if i["number"] == int(m.group(1)))}
        if path.startswith(f"repos/{rv.REPO}/contents/") and method == "GET":
            for name, data in self.files.items():
                if f"/contents/{name.replace('/', '%2F')}?" in path or f"/contents/{name}?" in path:
                    return {"content": base64.b64encode(json.dumps(data).encode()).decode(), "sha": "s1"}
            if "community_review" in path or "settled_elsewhere" in path:
                return {"content": base64.b64encode(b"{}").decode(), "sha": "s1"}
            return {"sha": "p"}  # proofs/<id>.lean exists
        return {}

    def recorded(self):
        return self.commits

    def closed(self):
        return [p for m, p in self.calls if m == "PATCH" and re.search(r"/issues/\d+$", p)]


class DecidableFirst(Base):
    """30 Nov: #88878 met every condition at 12:13 but waited behind ~2,000 reports in the round-robin, and every pass
    was cut first (time limit, write budget). Reports that can be decided now are read before all others."""

    def setUp(self):
        super().setUp()
        for p in [mock.patch.object(rv.pv, "qualifies", return_value=(True, "contributor")),
                  mock.patch.object(rv.proposal_check, "known_catalogue",
                                    return_value=({f"p-{n}" for n in range(1, 100)}, None))]:
            p.start()
            self.addCleanup(p.stop)
        self.old = NOW - dt.timedelta(hours=30)
        # 40 waiting reports, never read in this run (no state): each pass writes their tally, one write each
        self.waiting = [report(n, created=self.old - dt.timedelta(hours=n)) for n in range(1, 41)]
        # the eligible one: opened 25 h ago, two confirmations, last read before its window opened, so it sorts
        # last by last-read time
        self.ready = report(88, created=NOW - dt.timedelta(hours=25), comments=3)
        self.put({"88": {"u": self.ready["updated_at"], "t": iso(NOW - dt.timedelta(hours=2))}})

    def test_eligible_report_is_recorded_when_the_write_budget_cuts_the_round_robin(self):
        gh = GitHub(self.waiting + [self.ready], {88: ["alice", "bob"]})
        # the writes kept for one finding: every commit attempt (3 each), its comment and its close
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "MAX_WRITES", 3 * rv.COMMIT_ATTEMPTS + 2):
            rv.main()
        self.assertEqual(len(gh.recorded()), 1)
        self.assertEqual(list(gh.written[0]["flagged"]), ["p-88"])
        self.assertEqual(gh.closed(), [f"repos/{rv.REPO}/issues/88"])
        writes = [c for c in gh.calls if c[0] in ("POST", "PATCH", "PUT") and "/dispatches" not in c[1]]
        self.assertEqual(len(writes), 5)  # tree, commit, main, comment, close: the spare attempts were not needed
        self.assertIn("/git/trees", writes[0][1])
        self.assertIn(("POST", f"repos/{rv.REPO}/actions/workflows/deploy-cloudflare.yml/dispatches"), gh.calls)

    def test_eligible_report_is_recorded_when_the_time_budget_cuts_the_round_robin(self):
        clock = {"t": 0.0}

        def tick():
            clock["t"] += 10  # every report read costs 10 s
            return clock["t"]
        gh = GitHub(self.waiting + [self.ready], {88: ["alice", "bob"]})
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "MAX_SECONDS", 60), \
                mock.patch.object(rv.time, "monotonic", tick):
            rv.main()
        self.assertEqual(len(gh.recorded()), 1)
        self.assertEqual(gh.closed(), [f"repos/{rv.REPO}/issues/88"])
        self.assertLess(len([c for c in gh.calls if c[0] == "POST"]), 40, "the round-robin was cut")
        self.assertTrue(self.saved(), "a cut pass still saves what it read")

    def test_first_pass_of_a_run_without_state(self):
        """A new merger run has no state: ready reports with enough comments still come first."""
        Path(self.state).unlink()
        seen, _ = self.run_main([], self.waiting + [self.ready])
        self.assertEqual(seen[0], 88)

    def test_waiting_reports_not_decidable(self):
        for i in (report(5, created=NOW - dt.timedelta(hours=23), comments=5),   # window not open yet
                  report(6, created=self.old, comments=2)):                       # tally + one vote at most
            self.assertFalse(rv.decidable(i, None), i["number"])
        held = report(7, created=self.old, comments=4)
        held["labels"].append({"name": rv.HOLD})
        self.assertFalse(rv.decidable(held, None))
        self.assertTrue(rv.decidable(report(8, created=self.old, comments=3), None))

    def test_vote_count_is_remembered(self):
        """After a read, the counted confirmations decide: one vote short stays in the round-robin until a comment
        comes; enough votes before the window opened puts the report first once it opens."""
        early = report(9, created=NOW - dt.timedelta(hours=20), comments=3)
        short = report(10, created=self.old, comments=3)
        gh = GitHub([early, short], {9: ["alice", "bob"], 10: ["alice"]})
        with mock.patch.object(rv, "api", gh):
            rv.main()
        st = self.saved()
        self.assertEqual((st["9"]["c"], st["10"]["c"]), (2, 1))
        self.assertFalse(rv.decidable(short, st["10"]))
        # that read added the tally (3 comments listed, 4 now): not a new vote
        self.assertFalse(rv.decidable(dict(short, comments=4, updated_at=iso(NOW)), st["10"]))
        short2 = dict(short, comments=5, updated_at=iso(NOW))
        self.assertTrue(rv.decidable(short2, st["10"]), "a new comment: read it first")
        with mock.patch.object(rv.pv, "NOW", NOW + dt.timedelta(hours=5)):
            # the bot's own tally edit moved updated_at, but no new comment: the remembered count decides
            self.assertTrue(rv.decidable(dict(early, updated_at=iso(NOW)), st["9"]))
            self.assertFalse(rv.decidable(dict(short, updated_at=iso(NOW)), st["10"]))

    def test_order_groups(self):
        st = {"1": {"u": "old", "t": iso(NOW - dt.timedelta(hours=1))},           # changed since its last read
              "2": {"u": self.waiting[1]["updated_at"], "t": iso(NOW - dt.timedelta(hours=7))}}  # unchanged, revisit
        lab = [self.waiting[0], self.waiting[1], self.waiting[2], self.ready]
        fresh = [dict(report(50, created=NOW - dt.timedelta(hours=2)), labels=[])]
        found, skipped, n_now = rv.order(fresh, lab, {**st, "88": {"u": self.ready["updated_at"],
                                                                   "t": iso(NOW - dt.timedelta(hours=2))}})
        self.assertEqual([i["number"] for i in found], [88, 50, 3, 1, 2])
        self.assertEqual((skipped, n_now), (0, 1))


class GroupedCommits(Base):
    """1 Dec: one commit per finding made ~90 pushes an hour to main. The findings of a pass go into one commit."""

    def setUp(self):
        super().setUp()
        for p in [mock.patch.object(rv.pv, "qualifies", return_value=(True, "contributor")),
                  mock.patch.object(rv.proposal_check, "known_catalogue",
                                    return_value=({f"p-{n}" for n in range(1, 100)}, None))]:
            p.start()
            self.addCleanup(p.stop)
        Path(self.state).unlink(missing_ok=True)
        old = NOW - dt.timedelta(hours=30)
        self.ready = [report(n, created=old - dt.timedelta(minutes=n), comments=3) for n in (11, 12, 13)]
        self.votes = {n: ["alice", "bob"] for n in (11, 12, 13)}

    def test_several_findings_one_commit(self):
        gh = GitHub(self.ready, self.votes)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(len(gh.commits), 1)
        message, paths = gh.commits[0]
        self.assertTrue(message.startswith("Community review: 3 outcomes (issues "), message)
        self.assertEqual(paths, [rv.CR_PATH])
        self.assertEqual(sorted(gh.files[rv.CR_PATH]["flagged"]), ["p-11", "p-12", "p-13"])
        self.assertEqual(sorted(gh.closed()), [f"repos/{rv.REPO}/issues/{n}" for n in (11, 12, 13)])
        self.assertFalse([c for c in gh.calls if c[0] == "PUT"], "no contents-API write any more")
        self.assertEqual(set(self.saved()), {"11", "12", "13"})

    def test_one_finding_keeps_the_old_message(self):
        gh = GitHub(self.ready[:1], self.votes)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(gh.commits[0][0], "Community review: p-11 recorded as mis-stated (the proof does not solve the problem) (issue 11)")

    def test_main_moved_files_read_again_others_kept(self):
        def someone_else(files):
            files[rv.CR_PATH] = {"flagged": {"p-50": {"issue": 50}}, "known": {}}
        gh = GitHub(self.ready, self.votes, race=1, mover=someone_else)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(len(gh.commits), 1)
        self.assertEqual(sorted(gh.files[rv.CR_PATH]["flagged"]), ["p-11", "p-12", "p-13", "p-50"])
        self.assertEqual(len(gh.closed()), 3)

    def test_spurious_404_never_overwrites_the_file(self):
        """A spurious 404 on reading community_review.json must not read as "absent": the existing flags and credits stay."""
        existing = {"flagged": {"p-50": {"issue": 50, "reviewers": ["carol"]}}, "known": {"p-60": {"issue": 60}}}
        gh = GitHub(self.ready, self.votes, files={rv.CR_PATH: existing})
        gh.blob_fail = 1
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(len(gh.commits), 1)
        cr = gh.files[rv.CR_PATH]
        self.assertEqual(sorted(cr["flagged"]), ["p-11", "p-12", "p-13", "p-50"])
        self.assertEqual(cr["flagged"]["p-50"]["reviewers"], ["carol"])
        self.assertIn("p-60", cr["known"])

    def test_unreadable_file_commits_nothing(self):
        existing = {"flagged": {"p-50": {"issue": 50}}, "known": {}}
        gh = GitHub(self.ready, self.votes, files={rv.CR_PATH: existing})
        gh.blob_fail = 99
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(gh.commits, [])
        self.assertEqual(gh.files[rv.CR_PATH], existing)
        self.assertEqual(gh.closed(), [])

    def test_commit_failing_records_nothing_and_tells_nobody(self):
        gh = GitHub(self.ready, self.votes, race=99)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(gh.commits, [])
        self.assertEqual(gh.closed(), [])
        recorded_comments = [c for c in gh.calls if c[0] == "POST" and c[1].endswith("/comments")]
        self.assertEqual(recorded_comments, [])
        self.assertEqual([k for k, v in self.saved().items() if "u" in v], [], "decided again next pass")
        self.assertNotIn(("POST", f"repos/{rv.REPO}/actions/workflows/deploy-cloudflare.yml/dispatches"), gh.calls)

    def test_no_finding_no_commit(self):
        gh = GitHub(self.ready, {n: ["alice"] for n in (11, 12, 13)})  # one confirmation each: all wait
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(gh.commits, [])
        self.assertFalse([c for c in gh.calls if "/git/" in c[1]])

    def test_flush_every(self):
        gh = GitHub(self.ready, self.votes)
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "FLUSH_EVERY", 2):
            rv.main()
        self.assertEqual([len(json.loads(json.dumps(m))) > 0 for m, _ in gh.commits], [True, True])
        self.assertEqual(len(gh.commits), 2)
        self.assertEqual(len(gh.closed()), 3)

    def test_recorded_but_left_open_is_told_and_closed(self):
        files = {rv.CR_PATH: {"flagged": {"p-11": {"issue": 11}}, "known": {}}}
        gh = GitHub(self.ready[:1], self.votes, files=files)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(gh.commits, [])
        self.assertEqual(gh.closed(), [f"repos/{rv.REPO}/issues/11"])

    def test_someone_elses_finding_is_not_closed_here(self):
        files = {rv.CR_PATH: {"flagged": {"p-11": {"issue": 999}}, "known": {}}}
        gh = GitHub(self.ready[:1], self.votes, files=files)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(gh.commits, [])
        self.assertEqual(gh.closed(), [])

    def test_a_change_while_a_finding_waits_blocks_it(self):
        """Findings wait for the end of the pass: an objection, a hold or an edit made meanwhile must count."""
        def objection(gh):
            gh.late = [{"id": 99, "user": {"login": "carol", "type": "User"}, "body": "/object wrong"}]

        def hold(gh):
            gh.labeled[0]["labels"] = gh.labeled[0]["labels"] + [{"name": rv.HOLD}]

        def edit(gh):
            gh.labeled[0]["body"] += "edited"

        class Later(GitHub):
            late = []

            def __call__(s, path, method="GET", fields=None, paginate=False):
                r = super().__call__(path, method, fields, paginate)
                return r + s.late if re.search(rf"/issues/{s.first}/comments\?", path) and method == "GET" else r
        for change in (objection, hold, edit):
            with self.subTest(change=change.__name__):
                Path(self.state).unlink(missing_ok=True)
                rv.PENDING.clear()
                rows = [dict(i, labels=list(i["labels"])) for i in self.ready]
                gh = Later(rows, self.votes)
                gh.first = rows[0]["number"]
                real = rv.flush

                def flush():
                    change(gh)
                    return real()
                with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "flush", flush):
                    rv.main()
                self.assertNotIn(f"repos/{rv.REPO}/issues/{gh.first}", gh.closed())
                self.assertNotIn(f"p-{gh.first}", gh.files[rv.CR_PATH]["flagged"])
                self.assertEqual(len(gh.closed()), len(rows) - 1)

    def test_unverified_objection_is_not_recorded_over(self):
        def qualifies(login, strict=True):
            return (False, "lookup failed (GET users/x: HTTP 503)") if not strict else (True, "contributor")

        class Objecting(GitHub):
            def __call__(s, path, method="GET", fields=None, paginate=False):
                r = super().__call__(path, method, fields, paginate)
                if "/comments?" in path and method == "GET":
                    r = r + [{"id": 99, "user": {"login": "carol", "type": "User"}, "body": "/object wrong"}]
                return r
        gh = Objecting(self.ready, self.votes)
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv.pv, "qualifies", qualifies):
            rv.main()
        self.assertEqual((gh.commits, gh.closed()), ([], []))

    def test_unnamed_author_waits_for_a_maintainer(self):
        row = report(15, created=NOW - dt.timedelta(hours=40), comments=3,
                     finding="The accepted proof is correct and genuinely new")
        row["user"] = user("rep")

        class Unlinked(GitHub):
            def __call__(s, path, method="GET", fields=None, paginate=False):
                if "/commits?" in path:
                    return [{"sha": "abc", "author": None, "commit": {"message": "x"}}]
                if "/commits/abc/pulls" in path:
                    return []
                if "/comments?" in path:
                    return [{"user": user(v), "body": "/confirm"} for v in ("alice", "bob")]
                return super().__call__(path, method, fields, paginate)
        gh = Unlinked([row], {})
        with mock.patch.object(rv, "api", gh), contextlib.redirect_stdout(io.StringIO()) as log:
            rv.main()
        self.assertEqual((gh.commits, gh.closed()), ([], []))
        self.assertFalse(any(m != "GET" for m, _ in gh.calls))
        self.assertIn("a maintainer can name them", log.getvalue())
        self.assertEqual(self.saved()["15"]["proof"], "p-15")

    def test_settled_elsewhere_goes_in_the_same_commit(self):
        settled = report(14, created=NOW - dt.timedelta(hours=40), comments=3,
                         finding="The problem is already settled elsewhere")
        votes = {**self.votes, 14: ["alice", "bob"]}

        class NoProof(GitHub):
            def __call__(s, path, method="GET", fields=None, paginate=False):
                if "/contents/proofs" in path:
                    s.calls.append((method, path))
                    raise RuntimeError("404 Not Found")
                return super().__call__(path, method, fields, paginate)
        gh = NoProof(self.ready + [settled], votes)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(len(gh.commits), 1)
        self.assertEqual(gh.commits[0][1], sorted([rv.CR_PATH, rv.SE_PATH]))
        self.assertIn("p-14", gh.files[rv.SE_PATH]["entries"])
        self.assertEqual(len(gh.closed()), 4)

    def test_time_budget_keeps_room_for_the_commit(self):
        clock = {"t": 0.0}

        def tick():
            clock["t"] += 10
            return clock["t"]
        many = [report(n, created=NOW - dt.timedelta(hours=40, minutes=n), comments=3) for n in range(20, 40)]
        gh = GitHub(many, {n: ["alice", "bob"] for n in range(20, 40)})
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "MAX_SECONDS", 200), \
                mock.patch.object(rv.time, "monotonic", tick):
            rv.main()
        self.assertEqual(len(gh.commits), 1)
        self.assertEqual(len(gh.closed()), len(gh.files[rv.CR_PATH]["flagged"]))
        self.assertLess(len(gh.closed()), 20, "the pass stopped early to keep time for the commit")


class ObjectionsKeepTheLightRule(GroupedCommits):
    """1 Dec review of the stricter voting rule: confirmations need merges on several days, but an objection still
    counts from anyone who met the earlier rule (one merged pull request here), so the stricter rule never lets a
    contested report be recorded over a standing objection."""

    class Objecting(GitHub):
        """Logins starting with "obj" post /object; every comment body that is written is kept."""

        def __init__(self, *a, **k):
            super().__init__(*a, **k)
            self.bodies = []

        def __call__(self, path, method="GET", fields=None, paginate=False):
            m = re.match(rf"repos/{rv.REPO}/issues/(\d+)/comments\?", path)
            if m and method == "GET":
                self.calls.append((method, path))
                return [{"id": k, "user": {"login": u, "type": "User"},
                         "body": "/object the source says otherwise" if u.startswith("obj") else "/confirm checked"}
                        for k, u in enumerate(self.votes.get(int(m.group(1)), []))]
            if fields and "body" in fields:
                self.bodies.append(fields["body"])
            return super().__call__(path, method, fields, paginate)

    def setUp(self):
        super().setUp()
        self.asked = []

        def qualifies(login, strict=True):
            self.asked.append((login, strict))
            if login.startswith("obj"):  # one merged pull request, yesterday
                return (True, "contributor") if not strict else (False, "pull requests merged here on 1 of the 2 different days needed")
            return (True, "contributor")
        p = mock.patch.object(rv.pv, "qualifies", side_effect=qualifies)
        p.start()
        self.addCleanup(p.stop)

    def test_objector_with_one_merged_pull_request_still_blocks(self):
        gh = self.Objecting(self.ready[:1], {11: ["alice", "bob", "objector"]})
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(gh.commits, [], "not recorded over the objection")
        self.assertEqual(gh.closed(), [])
        self.assertIn(("objector", False), self.asked, "an objection is checked with the lighter rule")
        self.assertIn(("alice", True), self.asked, "a confirmation is checked with the strict rule")
        self.assertTrue(any("- Objections: @objector" in b and "objection by @objector" in b for b in gh.bodies), gh.bodies)

    def test_an_unresolved_objection_cannot_be_ignored(self):
        gh = self.Objecting(self.ready[:1], {11: ["alice", "bob", "obj"]})

        def lookup(login, strict=True):
            return (False, "lookup failed (HTTP 502)") if login == "obj" else (True, "ok")

        with mock.patch.object(rv, "api", gh), mock.patch.object(rv.pv, "qualifies", lookup):
            rv.main()
        self.assertEqual((gh.commits, gh.closed()), ([], []))
        self.assertNotIn("u", self.saved()["11"])

    def test_edited_objection_before_a_prefetched_report_is_processed(self):
        # Both are due for a routine revisit. The third voter edits an existing comment while the first
        # report is being processed. The listing count, comment IDs and logins all stay the same.
        rows = [old_report(1), old_report(2)]
        self.put({str(n): {"u": "old", "t": iso(NOW), "n": 3, "c": 1} for n in (1, 2)})
        gh = GitHub(rows, {2: ["alice", "bob", "eve"]})
        snapshot = threading.Event()
        real = rv.fetch_comments

        def read(num):
            comments = real(num)
            if num == 2:
                if snapshot.is_set():
                    comments[-1]["body"] = "/object incorrect"
                snapshot.set()
            else:
                snapshot.wait(5)
            return comments

        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "fetch_comments", read), \
                mock.patch.object(rv, "READ_AHEAD", 2):
            rv.main()
        self.assertEqual(len([c for c in gh.calls if "/issues/2/comments?" in c[1]]), 2)
        self.assertEqual((gh.commits, gh.closed()), ([], []))
        self.assertNotIn("u", self.saved()["2"])

    def test_ready_reports_use_one_live_read_each(self):
        gh = GitHub(self.ready, self.votes)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(len(gh.closed()), 3)
        # one on its turn, one just before the commit
        self.assertEqual(len([c for c in gh.calls if "/comments?" in c[1]]), 6)

    def test_confirmation_from_the_same_voter_needs_the_strict_rule(self):
        gh = self.Objecting(self.ready[:1], {11: ["alice", "obj-turned-confirmer"]})
        gh.votes[11] = ["alice", "objfan"]

        def confirm_all(path, method="GET", fields=None, paginate=False):
            m = re.match(rf"repos/{rv.REPO}/issues/(\d+)/comments\?", path)
            if m and method == "GET":
                return [{"id": k, "user": {"login": u, "type": "User"}, "body": "/confirm checked"}
                        for k, u in enumerate(gh.votes.get(int(m.group(1)), []))]
            return gh(path, method, fields, paginate)
        with mock.patch.object(rv, "api", confirm_all):
            rv.main()
        self.assertEqual(gh.commits, [], "one strict confirmation is not enough")
        self.assertIn(("objfan", True), self.asked)
        self.assertTrue(any("1 of 2 confirmations" in b and "@objfan (pull requests merged here on 1 of" in b
                            for b in gh.bodies), gh.bodies)


class ProofAuthors(unittest.TestCase):
    """Nobody confirms their own proof: an author who cannot be named must never read as nobody."""

    def test_original_author_on_a_later_page_is_also_excluded(self):
        def commits(path, paginate=False):
            recent = [{"author": user("Carol")}] * 100
            return recent + [{"author": user("Alice")}] if paginate else recent

        with mock.patch.object(rv, "api", commits):
            self.assertEqual(rv.proof_authors("mo-1.R1"), {uid("alice"): "Alice", uid("carol"): "Carol"})

    def test_site_landing_names_the_submitter(self):
        text = ("[site] 2 files (claim c1)\n\nReceipt: 1 proofs/mo-1xR1.lean mallory aa\n"
                "Receipt: 2 proofs/mo-1.R1.lean Alice bb\nReceipt: 3 statements/mo-1.R1.lean bob cc")
        commit = ProofOpeners.commit("s1", "github-actions[bot]", text)
        line = "r1 2 2026-12-01 Alice proofs/mo-1.R1.lean blob"
        with mock.patch.object(rv, "opener_read", return_value={"sha": "blob"}), \
                mock.patch.object(rv, "site_json", return_value={"receipts": [{"line": line}]}) as site, \
                mock.patch.object(rv, "account", return_value=dict(user("Alice"), created_at="2020-01-01")):
            self.assertEqual(rv.submitters(commit, "mo-1.R1"), ({uid("alice"): "Alice"}, ""))
            site.assert_called_once_with("receipts?after=1&limit=1")

    def test_unnamed_author_is_unreadable(self):
        with mock.patch.object(rv, "opener_read", return_value={}), mock.patch.object(rv, "_history", {}):
            commit = ProofOpeners.commit("s1", "github-actions[bot]", "[site] 1 files (claim c1)\n\nno receipt")
            self.assertEqual(rv.submitters(commit, "mo-1.R1")[0], {})
            self.assertIsNone(rv.proof_openers("mo-1.R1")[0])

    def test_a_receipt_in_a_contributors_commit_is_not_believed(self):
        forged = "Receipt: 1 proofs/mo-1.R1.lean nobody x"
        with mock.patch.object(rv, "opener_read") as read:
            for login in (None, "github-actions[bot]"):
                self.assertEqual(rv.submitters(ProofOpeners.commit("s1", login, forged), "mo-1.R1")[0], {})
            read.assert_not_called()

    def test_large_file_is_read_as_a_blob(self):
        def api(path, *a, **k):
            if "/git/blobs/s9" in path:
                return {"content": base64.b64encode(b'{"flagged": {"p": 1}}').decode()}
            return {"content": "", "encoding": "none", "sha": "s9"}
        with mock.patch.object(rv, "api", api):
            self.assertEqual(rv.get_file(rv.CR_PATH), ({"flagged": {"p": 1}}, "s9"))


class ObjectorLookup(Base):
    """Exercise the real voter lookup through the tally, including what the next pass remembers."""

    def tally(self, votes, responses):
        Path(self.state).unlink(missing_ok=True)
        row = report(11, created=NOW - dt.timedelta(days=3), comments=len(votes))
        gh = ObjectionsKeepTheLightRule.Objecting([row], {11: votes})
        qualified = {(u, True): (True, "contributor") for u in ("alice", "bob")}
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv.pv, "api", side_effect=responses) as lookup, \
                mock.patch.object(rv.pv, "_qual", qualified), mock.patch.object(rv.pv, "_hist", {}), \
                mock.patch.object(rv.pv, "trusted", return_value=set()), \
                mock.patch.object(rv.proposal_check, "known_catalogue", return_value=({"p-11"}, None)):
            rv.main()
        self.assertEqual(lookup.call_count, len(responses))
        self.assertEqual(lookup.call_args_list[0], mock.call("users/obj"))
        return gh

    def test_missing_objector_is_explained_without_retrying(self):
        gh = self.tally(["alice", "obj"], [RuntimeError("GET users/obj: gh: Not Found (HTTP 404)")])
        self.assertEqual(len(gh.bodies), 1)
        self.assertIn("- Not counted: @obj (account not found)", gh.bodies[0])
        self.assertIn("1 of 2 confirmations", gh.bodies[0])
        self.assertEqual((gh.commits, gh.closed()), ([], []))
        self.assertIn("u", self.saved()["11"])

    def test_missing_objector_does_not_block_an_otherwise_ready_report(self):
        gh = self.tally(["alice", "bob", "obj"], [RuntimeError("GET users/obj: HTTP 404")])
        self.assertEqual(gh.closed(), [f"repos/{rv.REPO}/issues/11"])
        self.assertEqual(gh.files[rv.CR_PATH]["flagged"]["p-11"]["confirmed_by"], ["alice", "bob"])
        self.assertIn("- Not counted: @obj (account not found)", gh.bodies[0])

    def test_inconclusive_lookup_still_protects_the_objection(self):
        account = {"type": "User", "created_at": iso(NOW - dt.timedelta(days=365))}
        for error, preceding in [("GET users/obj: HTTP 502", []), ("GET users/obj: HTTP 429", []),
                                 ("GET search/issues: HTTP 404", [account, {"permission": "read"}])]:
            with self.subTest(error=error):
                gh = self.tally(["alice", "bob", "obj"], [*preceding, RuntimeError(error)])
                self.assertEqual((gh.commits, gh.closed(), gh.bodies), ([], [], []))
                if "429" in error:
                    self.assertTrue(rv._throttled.is_set())
                    self.assertNotIn("11", self.saved())  # pass stopped before marking this report read
                else:
                    self.assertNotIn("u", self.saved()["11"])

    def test_failed_permission_check_cannot_rule_out_a_maintainer(self):
        account = {"type": "User", "created_at": iso(NOW - dt.timedelta(days=365))}
        for count in (0, 1):
            with self.subTest(merges=count):
                gh = self.tally(["alice", "bob", "obj"],
                                [account, RuntimeError("HTTP 502"), {"total_count": count}])
                self.assertEqual((gh.commits, gh.closed()), ([], []))
                if count:
                    self.assertIn("objection by @obj", gh.bodies[0])
                else:
                    self.assertEqual(gh.bodies, [])
                    self.assertNotIn("u", self.saved()["11"])


class CommitRaces(GroupedCommits):
    """Codex round 1: a finding displaced by another report is not closed; the timed flush runs on every report; ref
    retries stay inside the write budget; a failed close is read again next pass."""

    def test_displaced_finding_is_not_closed(self):
        def other_report(files):
            files[rv.CR_PATH] = {"flagged": {"p-11": {"issue": 999}}, "known": {}}
        gh = GitHub(self.ready, self.votes, race=1, mover=other_report)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(gh.files[rv.CR_PATH]["flagged"]["p-11"], {"issue": 999})
        self.assertNotIn(f"repos/{rv.REPO}/issues/11", gh.closed())
        self.assertEqual(sorted(gh.closed()), [f"repos/{rv.REPO}/issues/{n}" for n in (12, 13)])
        self.assertNotIn("u", self.saved()["11"], "read again next pass")
        self.assertNotIn("issue 11", gh.commits[0][0])

    def test_timed_flush_without_new_findings(self):
        clock = {"t": 0.0}

        def tick():
            clock["t"] += 100
            return clock["t"]
        waiting = [report(n, created=NOW - dt.timedelta(hours=26, minutes=n), comments=3) for n in range(60, 66)]  # newer: read after 11
        gh = GitHub(self.ready[:1] + waiting, {11: ["alice", "bob"], **{n: ["alice"] for n in range(60, 66)}})
        commits_when = []
        real = rv.commit_findings

        def spy(found):
            commits_when.append(clock["t"])
            return real(found)
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv.time, "monotonic", tick), \
                mock.patch.object(rv, "FLUSH_SECONDS", 300), mock.patch.object(rv, "commit_findings", spy):
            rv.main()
        self.assertEqual(len(gh.commits), 1)
        self.assertLess(commits_when[0], 100 * 9, "committed after FLUSH_SECONDS, not only at the end of the pass")

    def test_ref_retries_stay_in_the_budget(self):
        budget = 3 * rv.COMMIT_ATTEMPTS + 2
        gh = GitHub(self.ready[:1], self.votes, race=99)
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "MAX_WRITES", budget):
            rv.main()
        writes = [c for c in gh.calls if c[0] in ("POST", "PATCH", "PUT") and "/dispatches" not in c[1]]
        self.assertLessEqual(len(writes), budget)
        self.assertEqual(len([c for c in writes if c[1].endswith("/git/refs/heads/main")]), rv.COMMIT_ATTEMPTS,
                         "every attempt was made, inside the budget")
        self.assertEqual(gh.closed(), [])

    def test_failed_close_is_read_again(self):
        class CloseFails(GitHub):
            def __call__(s, path, method="GET", fields=None, paginate=False):
                if method == "PATCH" and re.search(r"/issues/11$", path):
                    s.calls.append((method, path))
                    raise RuntimeError("502")
                return super().__call__(path, method, fields, paginate)
        self.put({"11": {"u": "old", "t": iso(NOW - dt.timedelta(hours=1))}})
        gh = CloseFails(self.ready, self.votes)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertIn("p-11", gh.files[rv.CR_PATH]["flagged"])
        self.assertNotIn("u", self.saved()["11"], "a report not closed is read again next pass")
        self.assertIn("12", self.saved())


class OneCommitPerPass(GroupedCommits):
    """1 Dec, second round: with FLUSH_EVERY=25 and FLUSH_SECONDS=300 a 20-minute merger pass still made 4-5 commits.
    A time-bound pass (MAX_SECONDS, as the merger and proposals.yml run it) now makes one commit at its end."""

    def load(self, env):
        keys = ("MAX_SECONDS", "FLUSH_EVERY", "FLUSH_SECONDS")
        saved = {k: os.environ.get(k) for k in keys}
        try:
            for k in keys:
                os.environ.pop(k, None)
            os.environ.update(env)
            s = importlib.util.spec_from_file_location("review_vote_defaults", TOOLS / "review_vote.py")
            m = importlib.util.module_from_spec(s)
            s.loader.exec_module(m)
            return m
        finally:
            for k, v in saved.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v

    def test_defaults(self):
        merger = self.load({"MAX_SECONDS": "1200"})
        self.assertEqual((merger.FLUSH_EVERY, merger.FLUSH_SECONDS), (0, 0), "time-bound pass: one commit at its end")
        unbounded = self.load({})
        self.assertEqual((unbounded.FLUSH_EVERY, unbounded.FLUSH_SECONDS), (0, 900), "unbounded pass: one every 15 min")
        explicit = self.load({"MAX_SECONDS": "1200", "FLUSH_SECONDS": "600", "FLUSH_EVERY": "10"})
        self.assertEqual((explicit.FLUSH_EVERY, explicit.FLUSH_SECONDS), (10, 600))

    def test_merger_pass_makes_one_commit(self):
        """40 findings over a 20-minute pass (more than the old FLUSH_EVERY, longer than the old FLUSH_SECONDS):
        one commit, every finding credited, every report told and closed."""
        clock = {"t": 0.0}

        def tick():
            clock["t"] += 3
            return clock["t"]
        nums = range(20, 60)
        many = [report(n, created=NOW - dt.timedelta(hours=40, minutes=n), comments=3) for n in nums]
        gh = GitHub(many, {n: ["alice", "bob"] for n in nums})
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "MAX_SECONDS", 1200), \
                mock.patch.object(rv, "FLUSH_EVERY", 0), mock.patch.object(rv, "FLUSH_SECONDS", 0), \
                mock.patch.object(rv.time, "monotonic", tick):
            rv.main()
        self.assertEqual(len(gh.commits), 1)
        self.assertTrue(gh.commits[0][0].startswith("Community review: 40 outcomes (issues "), gh.commits[0][0])
        flagged = gh.files[rv.CR_PATH]["flagged"]
        self.assertEqual(sorted(flagged), sorted(f"p-{n}" for n in nums))
        self.assertTrue(all(e["reporter"] == "rep" and e["confirmed_by"] == ["alice", "bob"] for e in flagged.values()))
        self.assertEqual(len(gh.closed()), 40)
        self.assertEqual(len([c for c in gh.calls if c[0] == "PATCH" and c[1].endswith("/git/refs/heads/main")]), 1)

    def budget_race(self, n, max_writes, race, mover=None):
        """A busy pass: n decidable reports, ended by the write budget, and `race` ref updates that find main moved.
        Returns (GitHub fake, the findings that waited for the end-of-pass commit)."""
        nums = range(100, 100 + n)
        many = [report(k, created=NOW - dt.timedelta(hours=40, minutes=k), comments=3) for k in nums]
        gh = GitHub(many, {k: ["alice", "bob"] for k in nums}, race=race, mover=mover)
        gathered = []
        real = rv.commit_findings

        def spy(found):
            gathered.extend(f["pid"] for f in found)
            return real(found)
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "MAX_WRITES", max_writes), \
                mock.patch.object(rv, "MAX_SECONDS", 1200), mock.patch.object(rv, "FLUSH_EVERY", 0), \
                mock.patch.object(rv, "FLUSH_SECONDS", 0), mock.patch.object(rv, "commit_findings", spy), \
                mock.patch.object(rv.proposal_check, "known_catalogue",
                                  return_value=({f"p-{k}" for k in nums}, None)):
            rv.main()
        writes = [c for c in gh.calls if c[0] in ("POST", "PATCH", "PUT") and "/dispatches" not in c[1]]
        self.assertLessEqual(len(writes), max_writes)
        self.assertTrue(0 < len(gathered) < n, "the write budget ended the pass")
        self.assertEqual(len(gh.commits), 1, "one commit, after the retries")
        self.assertEqual(len(gathered), len(set(gathered)))
        flagged = gh.files[rv.CR_PATH]["flagged"]
        self.assertTrue(set(gathered) <= set(flagged), "nothing the pass gathered is lost")
        self.assertEqual(sorted(gh.closed()), sorted(f"repos/{rv.REPO}/issues/{p[2:]}" for p in gathered),
                         "each recorded report closed, and only those")
        self.assertEqual(sorted(self.saved()), sorted(p[2:] for p in gathered), "the rest is read again next pass")
        return gh, gathered

    def test_budget_bound_pass_survives_a_race_default_budget(self):
        """Codex review: 120 decidable reports at the default MAX_WRITES=200 and one ref update that finds main moved
        recorded 0 (the retry no longer fitted the budget). Every attempt's writes are now reserved."""
        gh, gathered = self.budget_race(120, 200, race=1)
        self.assertEqual(len(gathered), (200 - 3 * rv.COMMIT_ATTEMPTS) // 2)
        self.assertEqual(sorted(gh.files[rv.CR_PATH]["flagged"]), sorted(gathered))

    def test_budget_bound_pass_survives_a_race_small_budget(self):
        """Codex review: 79 ready reports, MAX_WRITES=100, one forced non-fast-forward: 0 of 48 were recorded."""
        gh, gathered = self.budget_race(79, 100, race=1)
        self.assertEqual(len(gathered), (100 - 3 * rv.COMMIT_ATTEMPTS) // 2)

    def test_budget_bound_pass_survives_every_retry_and_keeps_others(self):
        """Main moves before each of the first COMMIT_ATTEMPTS - 1 ref updates, each time with someone else's entry:
        the last attempt still fits the budget, and lands every gathered finding next to the others' entries."""
        def someone_else(files):
            cr = files.setdefault(rv.CR_PATH, {"flagged": {}, "known": {}})
            k = 900 + len(cr["flagged"])
            cr["flagged"] = {**cr["flagged"], f"p-{k}": {"issue": k}}
        gh, gathered = self.budget_race(120, 200, race=rv.COMMIT_ATTEMPTS - 1, mover=someone_else)
        others = {f"p-{900 + i}" for i in range(rv.COMMIT_ATTEMPTS - 1)}
        self.assertEqual(set(gh.files[rv.CR_PATH]["flagged"]), set(gathered) | others)
        self.assertEqual(len([c for c in gh.calls if c[0] == "PATCH" and c[1].endswith("/git/refs/heads/main")]),
                         rv.COMMIT_ATTEMPTS)

    def test_no_sleep_after_the_last_attempt(self):
        sleeps = []
        gh = GitHub(self.ready[:1], self.votes, race=99)
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv.time, "sleep", sleeps.append):
            rv.main()
        self.assertEqual(sleeps, [5 * (a + 1) for a in range(rv.COMMIT_ATTEMPTS - 1)])


def old_report(n, comments=3, days=3):
    return report(n, created=NOW - dt.timedelta(days=days), comments=comments)


class FairOrder(Base):
    def read(self, hours, c=0, **kw):
        return {"u": "x", "t": iso(NOW - dt.timedelta(hours=hours)), "c": c, "b": 0, "n": 0, **kw}

    def test_a_quiet_report_is_not_starved_by_busy_ones(self):
        busy = [old_report(n, comments=5) for n in range(1, 41)]
        quiet = old_report(99, comments=3)
        state = {str(i["number"]): self.read(1) for i in busy}   # all read, all with new comments since
        found, _, _ = rv.order([], busy + [quiet], state)
        self.assertEqual(found[1]["number"], 99)   # second: the never-read queue is taken in turn

    def test_each_queue_is_oldest_first_and_the_two_take_turns(self):
        lab = [old_report(1, days=2), old_report(2, days=9), old_report(3), old_report(4), old_report(5)]
        state = {"3": self.read(2), "4": self.read(5), "5": self.read(1, c=2)}
        found, _, n_now = rv.order([], lab, state)
        self.assertEqual([i["number"] for i in found], [5, 4, 2, 3, 1])
        self.assertEqual(n_now, 5)

    def test_comment_count_does_not_rank(self):
        found, _, _ = rv.order([], [old_report(1, comments=30, days=2), old_report(2, comments=3, days=5)], {})
        self.assertEqual([i["number"] for i in found], [2, 1])

    def test_old_state_files_still_work(self):
        r = old_report(1)
        for st in ({"u": r["updated_at"], "t": iso(NOW - dt.timedelta(hours=1))},
                   {"u": r["updated_at"], "t": iso(NOW - dt.timedelta(hours=1)), "c": 1, "b": 0, "n": 3}):
            found, skipped, _ = rv.order([], [r], {"1": st})
            self.assertEqual((found, skipped), ([], 1))
        found, _, n_now = rv.order([], [r], {"1": {"u": "x", "t": iso(NOW), "c": 2, "b": 0, "n": 3}})
        self.assertEqual((len(found), n_now), (1, 1))

    def test_enough_votes_before_the_window_opened_is_read_first_when_it_opens(self):
        r = report(1, created=NOW - dt.timedelta(hours=25), comments=3)
        state = {"1": {"u": r["updated_at"], "t": iso(NOW - dt.timedelta(hours=2)), "c": 2, "b": 0, "n": 3}}
        found, _, n_now = rv.order([], [old_report(2), r], state)
        self.assertEqual((found[0]["number"], n_now), (1, 2))


class ReadsAhead(unittest.TestCase):
    def test_next_keys_are_fetched_together_and_each_error_stays_with_its_key(self):
        together = threading.Barrier(3, timeout=10)   # passes only if three fetches run at once
        asked = []

        def fetch(k):
            asked.append(k)
            if k <= 3:
                together.wait()
            if k == 2:
                raise RuntimeError("boom 2")
            return k * 10
        ahead = rv.ReadAhead(fetch, range(1, 8), 3)
        self.addCleanup(ahead.close)
        self.assertFalse(ahead.prefetched(1))
        self.assertEqual(ahead.get(1), 10)
        self.assertTrue(ahead.prefetched(2))
        self.assertFalse(ahead.prefetched(1))
        with self.assertRaisesRegex(RuntimeError, "boom 2"):
            ahead.get(2)
        self.assertEqual(ahead.get(6), 60)   # 3 to 5 were never asked for
        self.assertEqual(ahead.get(99), 990)   # not in the list: fetched directly
        ahead.close()
        self.assertEqual(sorted(asked), sorted(set(asked)), "nothing fetched twice")

    def test_depth_one_uses_no_threads(self):
        asked = []
        ahead = rv.ReadAhead(asked.append, [1, 2, 3], 1)
        ahead.get(1)
        self.assertEqual((asked, ahead.pool), ([1], None))


class LiveReadsInBatches(GroupedCommits):
    """Reports that can be decided now: LIVE_READS comment lists at a time, decisions and writes one at a time."""

    def run_with(self, n, gh):
        self.peak, self.now, lock = 0, 0, threading.Lock()

        def api(path, method="GET", fields=None, paginate=False):
            if method != "GET":
                self.assertIs(threading.current_thread(), threading.main_thread(), "a write outside the main thread")
            if "/comments?" not in path:
                return gh(path, method, fields, paginate)
            with lock:
                self.now += 1
                self.peak = max(self.peak, self.now)
            try:
                threading.Event().wait(0.05)   # time.sleep is mocked
                return gh(path, method, fields, paginate)
            finally:
                with lock:
                    self.now -= 1
        with mock.patch.object(rv, "api", api), mock.patch.object(rv, "LIVE_READS", n):
            rv.main()

    def test_never_more_than_live_reads_at_once_and_the_same_result(self):
        for n in (1, 2):
            Path(self.state).unlink(missing_ok=True)
            gh = GitHub(self.ready, self.votes)
            self.run_with(n, gh)
            self.assertEqual((self.peak, len(gh.closed()), len(gh.commits)), (n, 3, 1))

    def test_objection_after_the_batch_was_read_blocks_the_record(self):
        test = self

        class Late(GitHub):
            def __call__(self, path, method="GET", fields=None, paginate=False):
                out = super().__call__(path, method, fields, paginate)
                if f"/issues/{test.last}/comments?" in path and method == "GET":
                    self.reads = getattr(self, "reads", 0) + 1
                    if self.reads > 1:
                        out = out + [{"id": 99, "user": {"login": "carol", "type": "User"}, "body": "/object wrong source"}]
                return out
        self.last = 11   # decided on a list read ahead of its turn or not: only the read before the commit shows it
        gh = Late(self.ready, self.votes)
        self.run_with(2, gh)
        self.assertEqual(len(gh.closed()), 2)
        self.assertFalse([p for p in gh.closed() if p.endswith("/11")])
        self.assertNotIn("u", self.saved()["11"], "read again next pass")

    def test_recovery_rechecks_comments_before_closing(self):
        # The finding landed in a previous pass. Its report is still open, and the vote changed.
        saved = {"flagged": {"p-11": {"issue": 11}}}
        gh = GitHub(self.ready, self.votes)
        real = rv.fetch_comments
        seen = set()

        def read(num):
            comments = real(num)
            if num == 11 and num in seen:
                comments[-1]["body"] = "/object wrong source"
            seen.add(num)
            return comments

        with mock.patch.object(rv, "records", return_value=saved), mock.patch.object(rv, "fetch_comments", read):
            self.run_with(2, gh)
        self.assertEqual(len(gh.closed()), 2)
        self.assertNotIn(f"repos/{rv.REPO}/issues/11", gh.closed())
        self.assertNotIn("u", self.saved()["11"])

    def test_main_race_rechecks_holds_and_withdrawals_before_retry(self):
        def changed(files):
            self.ready[0]["labels"].append({"name": rv.HOLD})
            self.votes[12].pop()

        gh = GitHub(self.ready, self.votes, race=1, mover=changed)
        with mock.patch.object(rv, "api", gh):
            rv.main()
        self.assertEqual(gh.closed(), [f"repos/{rv.REPO}/issues/13"])
        self.assertEqual(list(gh.files[rv.CR_PATH]["flagged"]), ["p-13"])
        for n in ("11", "12"):
            self.assertNotIn("u", self.saved()[n])

    def test_throttled_recheck_stops_even_a_mid_pass_flush(self):
        gh = GitHub(self.ready, self.votes)
        checks = []

        def api(path, method="GET", fields=None, paginate=False):
            if method == "GET" and re.search(r"/issues/\d+$", path):
                checks.append(path)
                raise RuntimeError("HTTP 429")
            return gh(path, method, fields, paginate)

        with mock.patch.object(rv, "api", api), mock.patch.object(rv, "FLUSH_EVERY", 1):
            rv.main()
        self.assertEqual(len(checks), 1)
        self.assertEqual((gh.closed(), gh.commits), ([], []))

    def test_late_throttle_cannot_starve_waiting_reports_or_replay_votes(self):
        # Oldest first: 13 and 12 are waiting when the next comment list repeatedly hits a limit.
        gh = GitHub(self.ready, self.votes)
        refused = []

        def api(path, method="GET", fields=None, paginate=False):
            if "/issues/11/comments?" in path:
                refused.append(path)
                raise RuntimeError("gh: Too Many Requests (HTTP 429)")
            return gh(path, method, fields, paginate)

        with mock.patch.object(rv, "api", api), mock.patch.object(rv, "LIVE_READS", 1):
            rv.main()
            self.assertEqual((gh.closed(), gh.commits), ([], []))
            self.assertEqual(set(self.saved()), {"12", "13"})
            self.votes[12].pop()  # a confirmation was withdrawn before the next pass
            rv.main()
        self.assertEqual(len(refused), 1)
        self.assertEqual(gh.closed(), [f"repos/{rv.REPO}/issues/13"])
        self.assertEqual(list(gh.files[rv.CR_PATH]["flagged"]), ["p-13"])
        self.assertEqual(self.saved()["12"]["c"], 1)

    def test_smaller_batch_after_repeated_throttle_at_final_check(self):
        gh = GitHub(self.ready, self.votes)

        def api(path, method="GET", fields=None, paginate=False):
            if method == "GET" and path.endswith("/issues/11"):
                raise RuntimeError("HTTP 429")
            return gh(path, method, fields, paginate)

        with mock.patch.object(rv, "api", api):
            rv.main()
            rv.main()
            self.assertEqual((gh.closed(), gh.commits), ([], []))
            rv.main()
        self.assertEqual(len(gh.commits), 1)
        self.assertIn(f"repos/{rv.REPO}/issues/13", gh.closed())
        self.assertNotIn("u", self.saved()["11"])

    def test_mid_pass_flush_shares_the_live_read_limit(self):
        class SlowLast(GitHub):
            def __call__(self, path, *args, **kwargs):
                if "/issues/11/comments?" in path:
                    threading.Event().wait(0.2)   # still in flight when the first two are ready
                return super().__call__(path, *args, **kwargs)

        gh = SlowLast(self.ready, self.votes)
        with mock.patch.object(rv, "FLUSH_EVERY", 2):
            self.run_with(2, gh)
        self.assertEqual((self.peak, len(gh.closed())), (2, 3))

    def test_after_a_throttled_close_leave_remaining_reports_for_recovery(self):
        gh = GitHub(self.ready, self.votes)
        attempts = []

        def api(path, method="GET", fields=None, paginate=False):
            if method == "PATCH" and "/issues/" in path:
                attempts.append(path)
                raise RuntimeError("HTTP 429")
            return gh(path, method, fields, paginate)

        with mock.patch.object(rv, "api", api):
            rv.main()
        self.assertEqual((len(gh.commits), len(attempts)), (1, 1))
        self.assertFalse(any("/dispatches" in path for _, path in gh.calls))
        self.assertTrue(all("u" not in entry for entry in self.saved().values()))

    def test_voter_rate_limit_stops_further_lookups(self):
        gh = GitHub(self.ready, self.votes)
        with mock.patch.object(rv, "api", gh), mock.patch.object(
                rv.pv, "qualifies", return_value=(False, "lookup failed (HTTP 429)")) as lookup:
            rv.main()
        self.assertEqual(lookup.call_count, 1)
        self.assertEqual((gh.closed(), gh.commits), ([], []))

    def test_a_throttled_live_read_stops_the_pass(self):
        gh, asked = GitHub(self.ready, self.votes), []

        def api(path, method="GET", fields=None, paginate=False):
            if "/comments?" in path:
                asked.append(path)
                raise RuntimeError("HTTP 429")
            return gh(path, method, fields, paginate)
        with mock.patch.object(rv, "api", api), mock.patch.object(rv, "LIVE_READS", 2):
            rv.main()
        self.assertLessEqual(len(asked), 2)
        self.assertEqual((gh.closed(), gh.commits), ([], []))

    def test_throttling_before_the_commit_stops_the_reads_and_records_nothing_unread(self):
        found = [{"num": n, "body": "", "allc": []} for n in range(1, 21)]
        asked = []

        def api(path, method="GET", fields=None, paginate=False):
            asked.append(path)
            raise RuntimeError("HTTP 429")
        with mock.patch.object(rv, "api", api), mock.patch.object(rv, "LIVE_READS", 2), \
                mock.patch.object(rv, "PENDING", found):
            self.assertEqual(rv.flush(), ([], []))
        self.assertLessEqual(len(asked), 2)


class DecidableReportsKeepTheirPlace(Base):
    def test_repeated_errors_cannot_alternate_ahead_of_an_unread_report(self):
        def boom(it):
            raise RuntimeError("HTTP 502")

        rows = [old_report(n, comments=4) for n in (1, 2)]
        for count in (1, 2):
            self.put({str(n): {"u": "old", "t": iso(NOW), "c": count, "n": 3} for n in (1, 2)})
            for h in (0, 1):
                with mock.patch.object(rv.pv, "NOW", NOW + dt.timedelta(hours=h)):
                    self.run_main([], rows, boom)
            with mock.patch.object(rv.pv, "NOW", NOW + dt.timedelta(hours=3)):
                unseen = old_report(3)
                found, _, _ = rv.order([], rows + [unseen], self.saved())
                self.assertEqual(found, [unseen] + rows)
                edited = dict(rows[0], updated_at=iso(rv.pv.NOW))
                self.assertEqual(rv.order([], [edited, unseen], self.saved())[0][0], edited)

    def test_a_failed_read_keeps_enough_votes(self):
        self.put({"1": {"u": "x", "t": iso(NOW - dt.timedelta(hours=1)), "c": 2, "b": 0, "n": 3},
                  "2": {"u": "x", "t": iso(NOW - dt.timedelta(hours=1)), "c": 1, "b": 0, "n": 3}})

        def boom(it):
            raise RuntimeError("HTTP 502")
        r = [report(n, created=NOW - dt.timedelta(days=3), comments=3) for n in (1, 2)]
        self.run_main([], r, boom)
        st = self.saved()
        self.assertEqual((st["1"]["c"], set(st["2"])), (2, {"t", "error"}))
        self.assertNotIn("u", st["1"])
        found, _, _ = rv.order([], [report(9, created=NOW - dt.timedelta(days=9), comments=3)] + r, st)
        self.assertEqual(found[0]["number"], 1)


class UnreadableAuthors(Base):
    """proofs' commit listing answering HTTP 500: back off, and never count or record anything meanwhile."""

    def setUp(self):
        super().setUp()
        self.report = report(7, created=NOW - dt.timedelta(days=3), comments=2,
                             finding="The statement is faithful and the result is genuinely new")
        self.calls, self.broken = [], True
        for p in (mock.patch.object(rv.proposal_check, "known_catalogue", return_value=({"p-7"}, None)),
                  mock.patch.object(rv, "exists_on_main", return_value=True),
                  mock.patch.object(rv, "list_reports", lambda: ([], [self.report]))):
            p.start()
            self.addCleanup(p.stop)

    def api(self, path, method="GET", fields=None, paginate=False):
        self.calls.append((method, path))
        if "commits?" in path:
            if self.broken:
                raise RuntimeError("GET commits: HTTP 500: Server Error")
            return [{"author": {"login": "Rep"}}]
        return []

    def run_at(self, hours):
        self.calls.clear()
        with mock.patch.object(rv.pv, "NOW", NOW + dt.timedelta(hours=hours)), mock.patch.object(rv, "api", self.api):
            rv.main()
        return [c for c in self.calls if "commits?" in c[1]]

    def test_backoff_doubles_and_is_capped(self):
        self.assertEqual(len(self.run_at(0)), 1)
        self.assertEqual(self.saved()["7"]["f"], 1)
        self.assertEqual([c for c in self.calls if c[0] != "GET"], [], "nothing said")
        self.report = dict(self.report, updated_at=iso(NOW + dt.timedelta(hours=1)))   # a vote does not lift it
        self.assertEqual(self.run_at(1), [])
        self.assertEqual(len(self.run_at(2.1)), 1)
        self.assertEqual(self.saved()["7"]["f"], 2)
        self.assertEqual(self.run_at(5), [])
        t = 6.2
        for _ in range(8):
            self.assertEqual(len(self.run_at(t)), 1)
            t += rv.AUTHORS_BACKOFF_MAX_HOURS + 0.1
        wait = rv.pv.ts(self.saved()["7"]["r"]) - rv.pv.ts(self.saved()["7"]["t"])
        self.assertEqual(wait, dt.timedelta(hours=rv.AUTHORS_BACKOFF_MAX_HOURS))

    def test_backoff_follows_the_proof_not_the_issue(self):
        self.run_at(0)
        state = self.saved()
        for changed in (old_report(7), dict(self.report, body=self.report["body"].replace("p-7", "p-8"))):
            self.assertEqual(rv.order([], [changed], state)[0], [changed])
            self.assertEqual(rv.order([changed], [], state)[0], [changed])

    def test_self_review_is_still_refused_once_authors_are_readable(self):
        self.run_at(0)
        self.broken = False
        self.run_at(3)
        posted = [c for c in self.calls if c[0] == "POST" and c[1].endswith("/comments")]
        self.assertEqual(len(posted), 1)   # "you authored this proof"
        self.assertNotIn("f", self.saved()["7"])


def uid(login):
    return zlib.crc32(login.lower().encode())


def user(login, number=None):
    return {"login": login, "id": number or uid(login), "type": "User"}


class ProofOpeners(Base):
    """Who a confirmation is compared with: the openers GitHub records for the proof's commits, the senders on the site's
    receipts for its landings, the person credited, and the commits' authors. While one is not known, it waits."""

    BOT = "github-actions[bot]"
    LANDED = "[site] 2 files (claims c1 c22)\n\nReceipt: 4 proofs/p-7xlean mallory ab\nReceipt: 5 proofs/p-7.lean x ab\n"

    K, C = "s1 proofs/p-7.lean", "credit p-7"

    @staticmethod
    def kept(*logins):
        return [[uid(x), x] for x in logins]

    def setUp(self):
        super().setUp()
        self.reports = [self.check(7)]
        self.report = self.reports[0]
        self.accounts = {}   # login -> GitHub's answer, when not just user(login)
        self.votes, self.solver, self.down, self.blob = ["alice", "bob"], "zoe", "", "b10b"
        self.receipts = {5: "r1 5 2026-12-12T02:50:11Z Carol proofs/p-7.lean b10b 5e57 c5ae"}
        self.history = [self.commit("s1", "someone")]
        self.prs = {"s1": [self.pr("carol")]}
        self.names = Path(self.tmp.name) / "proof-openers"
        for p in (mock.patch.object(rv.proposal_check, "known_catalogue", return_value=({"p-7", "p-8", "p-9"}, None)),
                  mock.patch.object(rv, "exists_on_main", return_value=True),
                  mock.patch.object(rv, "OPENERS_PATH", str(self.names)),
                  mock.patch.object(rv.pv, "qualifies", return_value=(True, "contributor")),
                  mock.patch.object(rv, "site_json", self.site)):
            p.start()
            self.addCleanup(p.stop)

    @staticmethod
    def check(n):
        r = report(n, created=NOW - dt.timedelta(days=3), comments=3, finding="faithful and genuinely new")
        r["user"] = user("rep")
        return r

    @staticmethod
    def commit(sha, login, message="proof: p-7", parents=1):
        return {"sha": sha, "author": user(login) if login else None, "commit": {"message": message},
                "parents": [{}] * parents}

    @staticmethod
    def pr(login, merged="2026-12-01T00:00:00Z", base="main"):
        return {"user": (login if isinstance(login, dict) else user(login)) if login else None, "merged_at": merged, "base": {"ref": base}}

    def site(self, path):
        self.asked.append(path)
        if self.down and path.startswith(self.down):
            return None
        if path.startswith("problems/p-"):
            return {"solution": {"handle": self.solver} if self.solver else None}
        m = re.fullmatch(r"receipts\?after=(\d+)&limit=1", path)
        line = self.receipts.get(int(m[1]) + 1)
        return {"receipts": [{"line": line}] if line else []}

    def go(self, fresh=True, hours=0):
        gh = GitHub(json.loads(json.dumps(self.reports)), {})   # listed anew at each pass

        def api(path, method="GET", fields=None, paginate=False):
            m = re.search(r"/commits/(\w+)/pulls", path)
            if m:
                self.asked.append(path)
                if isinstance(self.prs.get(m[1]), Exception):
                    raise self.prs[m[1]]
                return self.prs.get(m[1], [])
            if re.search(r"/contents/proofs/p-\d.lean\?ref=s", path):
                self.asked.append(path)
                return {"sha": self.blob}
            if path.startswith("users/"):
                self.asked.append(path)
                u = self.accounts.get(path[6:], dict(user(path[6:]), created_at="2020-01-01T00:00:00Z"))
                if isinstance(u, Exception):
                    raise u
                return u
            m = re.search(r"/issues/(\d+)/comments\?", path)
            if m and method == "GET":
                return [{"id": k, "user": v if isinstance(v, dict) else user(v), "body": "/confirm checked"}
                        for k, v in enumerate(self.votes)]
            if "/commits?" in path:
                if isinstance(self.history, Exception):
                    raise self.history
                return self.history
            if method == "POST" and path.endswith("/comments"):
                self.said.append(fields["body"])
            return gh(path, method, fields, paginate)
        self.said, self.asked = [], []
        if fresh:
            Path(self.state).unlink(missing_ok=True)
        with mock.patch.object(rv, "api", api), contextlib.redirect_stdout(io.StringIO()) as log, \
                mock.patch.object(rv.pv, "NOW", NOW + dt.timedelta(hours=hours)):
            rv.main()
        self.log = log.getvalue()
        return gh.written

    def counted(self, *who, **kw):
        self.assertEqual([w["checked"]["p-7"]["confirmed_by"] for w in self.go(**kw)], [list(who)])

    def excluded(self, login, **kw):
        self.assertEqual(self.go(**kw), [])
        self.assertIn("Confirmations: 1/2 (@alice)", self.said[0])
        self.assertIn(f"@{login} (authored the proof)", self.said[0])

    def waits(self, reason=""):
        votes = self.votes
        for self.votes in (votes[:1], votes):   # too few for a record, enough for one
            self.assertEqual((self.go(), self.said), ([], []), "neither counted nor refused")
            self.assertEqual(self.saved()["7"]["proof"], "p-7")
            self.assertIn(reason, self.log)

    def test_other_people_are_counted(self):
        self.counted("alice", "bob")

    def test_the_opener_is_not_counted(self):
        self.votes = ["alice", "Carol"]
        for author in ("someone", "alice2", None):
            self.history = [self.commit("s1", author)]
            self.excluded("Carol")

    def test_the_commit_author_is_still_not_counted(self):
        self.votes = ["alice", "someone"]
        self.excluded("someone")

    def test_every_version_of_the_proof_is_looked_up(self):
        self.votes = ["alice", "dave"]
        self.history.append(self.commit("s2", "x"))
        self.waits("commit s2: GitHub links it to no pull request (a maintainer can name them in .github/proof-openers)")
        self.prs["s2"] = RuntimeError("HTTP 500")
        self.waits("commit s2: it cannot be read (HTTP 500)")
        self.prs["s2"] = [self.pr("Dave")]
        self.excluded("dave")

    def test_every_merged_pull_request_of_a_commit_counts(self):
        self.votes = ["alice", "dave"]
        self.prs["s1"] += [self.pr("dave"), self.pr("bob", merged=None)]
        self.excluded("dave")

    def test_a_report_by_the_opener_is_told(self):
        self.report["user"] = user("Carol")
        self.assertEqual(self.go(), [])
        self.assertIn("You authored this proof", self.said[0])

    def test_unknown_opener_waits_then_counts(self):
        nobody, unmerged = "has no opener with a user account", "is not merged into main"
        for prs, why in (([], "to no pull request"), ([self.pr("carol", merged=None)], unmerged),
                         ([self.pr("carol", base="other")], unmerged), ([self.pr(None)], nobody), ([self.pr("x[bot]")], nobody),
                         ([self.pr("carol"), self.pr(None)], nobody), ([self.pr("carol"), self.pr("x[bot]")], nobody)):
            self.prs["s1"] = prs
            self.waits(why)
        self.prs["s1"] = [self.pr("carol")]
        self.counted("alice", "bob")

    def test_unreadable_or_empty_history_waits(self):
        self.history = RuntimeError("HTTP 500: Server Error")
        self.waits("proof authors unreadable")
        self.history = []
        self.waits("no commit of the proof is listed")

    def test_a_maintainer_can_name_the_opener(self):
        self.votes = ["alice", "dave"]
        f = "proofs/p-7.lean"
        self.names.write_text(f"# note\n\ns2 {f} bob:{uid('bob')}\nS1 {f} @Dave:{uid('dave')} erin:5  # not bob\n"
                              f"s1 proofs/p-8.lean alice:{uid('alice')}\n")
        for prs in ([], [self.pr("x[bot]")], [self.pr("carol", merged=None)], RuntimeError("HTTP 500")):
            self.prs["s1"] = prs
            self.excluded("dave")
            self.assertEqual(self.asked, ["problems/p-7", "users/zoe"], "GitHub is not asked")
            self.assertEqual(set(self.saved()["openers"]), {self.C})   # a line taken back is not remembered
        self.votes = ["alice", "bob", "dave"]
        self.counted("alice", "bob")
        self.put({"openers": {self.K: self.kept("alice")}})
        self.counted("alice", "bob", fresh=False)   # nor does an earlier answer come first

    def test_a_line_that_cannot_be_read_is_not_used(self):
        self.prs["s1"] = []
        f = "proofs/p-7.lean"
        for line in ("s1", f"s1 {f}", f"s1 {f} dave", f"s1 {f} dave:1 erin", f"s1 {f} dave:0", f"s1 {f} dave:x", "s1 dave:1",
                     f"s1 dave:1 {f}", "s1 proofs/p-8.lean dave:1", f"s2 {f} dave:1"):
            self.names.write_text(line)
            self.waits("commit s1: GitHub links it to no pull request")

    def test_the_credited_person_is_not_counted(self):
        self.votes, self.solver = ["alice", "Erin"], "ERIN"
        self.excluded("Erin")

    def test_unreadable_credit_waits(self):
        self.down, hint = "problems/", " (a maintainer can name them in .github/proof-openers)"
        self.waits("the credit: the site cannot be read" + hint)
        self.down, self.solver = "", None
        self.waits("the credit: the site names nobody" + hint)

    def test_a_credited_person_without_an_account_waits(self):
        """A changed login: the openers do not always include the person credited."""
        self.solver, self.votes = "erin", ["alice", user("erin-new", uid("erin"))]
        for now in (RuntimeError("HTTP 404"), None, {}, {"login": "erin"}):
            self.accounts["erin"] = now
            self.waits("the credit: GitHub has no account named erin now (a maintainer can name them in")
            self.assertNotIn(self.C, self.saved()["openers"])
        self.accounts["erin"] = RuntimeError("HTTP 502")
        self.waits("the credit: it cannot be read (HTTP 502)")
        self.accounts["erin"] = RuntimeError("HTTP 404")
        self.reports.append(self.check(8))
        self.assertEqual((self.go(), self.asked.count("users/erin")), ([], 1))

    def test_a_maintainer_can_name_the_person_credited(self):
        self.votes, line = ["alice", "erin-new"], f"credit proofs/p-7.lean erin-new:{uid('erin-new')}\n"
        for self.solver, self.down in (("erin", ""), (None, ""), ("erin", "problems/")):
            self.accounts["erin"] = RuntimeError("HTTP 404")
            self.names.write_text(line)
            self.excluded("erin-new")
            self.assertEqual([p for p in self.asked if "pulls" not in p], [], "nothing more is asked")
            for other in (line.replace("p-7", "p-8"), line.replace("credit", "s1"), "credit proofs/p-7.lean erin-new"):
                self.names.write_text(other)
                self.prs["s1"] = [self.pr("carol")]
                self.waits("the credit: ")
        self.names.write_text(line)
        self.put({"openers": {self.K: self.kept("carol"), self.C: self.kept("erin")}})
        self.votes = ["alice", "erin"]
        self.counted("alice", "erin", fresh=False)   # the line comes first

    def test_someone_without_an_account_number_waits(self):
        nobody = {"login": "bob", "type": "User"}
        for votes, reporter, author in ((["alice", nobody], user("rep"), "x"), (["alice", "bob"], {"login": "rep"}, "x"),
                                        (["alice", "bob"], user("rep"), None)):
            self.votes, self.report["user"] = votes, reporter
            self.history = [self.commit("s1", "x")]
            if author is None:
                self.history[0]["author"] = {"login": "bobby"}
            self.assertEqual((self.go(), self.said), ([], []))
            self.assertIn("without an account number", self.log)

    def test_an_empty_answer_on_a_commit_is_not_an_empty_list(self):
        self.prs["s1"], self.history = None, [self.commit("s1", self.BOT, self.LANDED)]
        self.waits("commit s1: GitHub's answer on it is empty")

    def test_a_landing_is_answered_by_the_site(self):
        self.votes, self.prs = ["alice", "carol"], {}
        self.history = [self.commit("s1", self.BOT, self.LANDED)]
        self.excluded("carol")
        self.down = "receipts"
        self.waits("the site's receipts cannot be read")

    def test_a_receipt_must_be_the_sites_for_these_bytes(self):
        self.prs, self.history = {}, [self.commit("s1", self.BOT, self.LANDED)]
        good = self.receipts[5]
        for line in (None, "", good.replace("r1 5", "r1 6"), good.replace("p-7", "p-8"), good.replace("b10b", "b10c")):
            self.receipts[5] = line
            self.waits("receipt 5 of the site is not for this file")
        self.receipts[5], self.receipts[6] = good, good.replace("r1 5", "r1 6").replace("p-7", "p-8")
        self.history = [self.commit("s1", self.BOT, self.LANDED + "Receipt: 6 proofs/p-7.lean x ab\n")]
        self.waits("receipt 6")   # each of them

    def test_receipt_lines_elsewhere_are_not_read(self):
        self.prs = {}
        for c in (self.commit("s1", "someone", self.LANDED), self.commit("s1", self.BOT, self.LANDED, parents=2),
                  self.commit("s1", self.BOT, self.LANDED.replace("\n", " (#5)\n", 1))):
            self.history = [c]
            self.waits("GitHub links it to no pull request")
        self.history = [self.commit("s1", self.BOT, self.LANDED.replace("proofs/p-7.lean", "proofs/p-8.lean"))]
        self.waits("its landing has no receipt for this file")
        self.history = [self.commit("s1", self.BOT, self.LANDED)]
        for prs in ([self.pr("dave", merged=None)], [self.pr("dave", base="other")]):   # any pull request, merged or not
            self.prs["s1"] = prs
            self.waits("is not merged into main")
        self.votes, self.prs["s1"] = ["alice", "dave"], [self.pr("dave")]
        self.excluded("dave")

    def test_throttling_stops_the_pass(self):
        self.prs["s1"] = RuntimeError("HTTP 429")
        self.assertEqual((self.go(), self.said), ([], []))
        self.assertNotIn("7", self.saved())

    def test_nothing_more_is_read_without_a_confirmation_that_could_count(self):
        for votes in ([], ["rep"], ["someone"]):
            self.votes = votes
            self.go()
            self.assertEqual(self.asked, [])

    def test_answers_are_kept_between_passes_for_a_tally(self):
        self.votes, self.solver = ["alice", "carol"], "erin"
        self.go()
        self.assertEqual(len(self.asked), 3)
        self.assertEqual(self.saved()["openers"], {self.K: self.kept("carol"), self.C: self.kept("erin")})
        for _ in range(2):
            st = self.saved()
            st["7"]["u"] = "old"
            self.put(st)
            self.excluded("carol", fresh=False)
            self.assertEqual(self.asked, [])
            self.assertEqual(self.saved()["openers"], {self.K: self.kept("carol"), self.C: self.kept("erin")})

    def test_a_saved_exclusion_expires_even_after_an_intervening_tally(self):
        self.names.write_text(f"{self.K} bob:{uid('bob')}\n")
        self.excluded("bob")
        self.names.write_text(f"{self.K} carol:{uid('carol')}\n")
        self.report["updated_at"] = iso(NOW + dt.timedelta(hours=1))
        self.excluded("bob", fresh=False, hours=1)
        self.report["updated_at"] = iso(NOW + dt.timedelta(hours=rv.REVISIT_HOURS))
        self.counted("alice", "bob", fresh=False, hours=rv.REVISIT_HOURS)

    def test_a_record_reads_the_credit_again_not_the_commits(self):
        self.put({"openers": {self.K: self.kept("carol"), self.C: self.kept("erin")}})
        self.solver = "erin"
        self.counted("alice", "bob", fresh=False)
        self.assertEqual(self.asked, ["problems/p-7"])
        self.put({"openers": {self.K: self.kept("carol"), self.C: self.kept("erin")}})
        self.solver = None
        self.assertEqual((self.go(fresh=False), self.said), ([], []))
        self.assertIn("the credit: the site names nobody", self.log)
        self.put({"openers": {self.K: self.kept("carol"), self.C: self.kept("erin")}})
        self.solver, self.votes = "bob", ["alice", "bob"]
        self.assertEqual((self.go(fresh=False), self.said), ([], []))
        self.assertIn("the person credited for p-7 changed", self.log)
        self.excluded("bob", fresh=False)
        self.put({"openers": {self.K: self.kept("carol"), self.C: self.kept("erin")}})
        self.down = "problems/"
        self.assertEqual((self.go(fresh=False), self.said), ([], []))
        self.assertIn("the credit: the site cannot be read", self.log)
        self.assertEqual(self.saved()["7"]["proof"], "p-7")

    def test_the_credit_is_read_once_a_pass(self):
        self.solver = "erin"
        self.counted("alice", "bob")
        self.assertEqual(self.asked.count("problems/p-7"), 1)

    def test_a_malformed_kept_answer_is_read_again(self):
        self.votes = ["alice", "carol"]
        n = uid("bob")
        for kept in ([1], {self.K: []}, {self.K: "carol"}, {self.K: 5}, {self.K: [5]}, {self.K: ["bob"]}, {self.K: [["bob"]]}, {self.K: [["bob", n]]},
                     {self.K: [[n, "bob"], "bob"]}, {self.K: {"bob": n}}, {"s1": self.kept("bob")}):
            self.put({"openers": kept})
            self.excluded("carol", fresh=False)
            self.assertEqual(len(self.asked), 3)
            self.assertEqual({**self.saved()["openers"], "s1": 0}, {self.K: self.kept("carol"), self.C: self.kept("zoe"), "s1": 0})

    def long_history(self, n):
        self.history = [self.commit(f"s{k}", "x") for k in range(1, n + 1)]
        self.prs = {f"s{k}": [self.pr("carol")] for k in range(1, n + 1)}

    def test_github_reads_are_capped_per_pass(self):
        self.long_history(5)
        with mock.patch.object(rv, "MAX_OPENER_READS", 2):
            for total in (2, 4):
                self.assertEqual((self.go(fresh=total == 2), self.said), ([], []))
                self.assertEqual(self.asked, [f"repos/o/r/commits/s{k}/pulls?per_page=100" for k in (total - 1, total)])
                self.assertEqual(len(self.saved()["openers"]), total)
                self.assertIn("the reads of this pass are used up\n", self.log)
                self.assertNotIn("proof", self.saved()["7"])   # no back-off: the next pass goes on
            self.counted("alice", "bob", fresh=False)   # recorded, with two reads left to make (and one of the site)
            self.assertEqual(len(self.asked), 3)

    def test_a_landings_own_read_is_capped_too(self):
        self.prs, self.history = {}, [self.commit("s1", self.BOT, self.LANDED)]
        with mock.patch.object(rv, "MAX_OPENER_READS", 1):
            self.assertEqual((self.go(), self.said), ([], []))
            self.assertIn("used up", self.log)

    def test_a_long_history_is_read_over_several_passes_then_recorded(self):
        self.long_history(130)
        for k in range(6):
            self.assertEqual((self.go(fresh=not k, hours=2.1 * k), self.said), ([], []))
            self.assertEqual((len(self.asked), len(self.saved()["openers"])), (20, 20 * (k + 1)))
            self.assertIn("this proof's reads of this pass are used up\n", self.log)
            self.assertEqual((self.saved()["7"]["proof"], self.saved()["7"]["f"]), ("p-7", 1))   # always 2 h
            self.go(fresh=False, hours=2.1 * k + 1)
            self.assertEqual(self.asked, [], "backing off")
        self.counted("alice", "bob", fresh=False, hours=2.1 * 6)
        self.assertEqual(len(self.asked), 12)

    def test_one_proof_leaves_reads_for_the_others(self):
        self.long_history(9)
        rv._history.update({"p-7": self.history, "p-8": [self.commit("t1", "x")]})
        rv._reads.clear()
        rv._kept.clear()
        with mock.patch.object(rv, "MAX_OPENER_READS", 6), mock.patch.object(rv, "MAX_PROOF_READS", 4), \
                mock.patch.object(rv, "api", lambda path: [self.pr("carol")]):
            self.asked = []
            self.assertEqual(rv.proof_openers("p-7"), (None, rv.SHARE))
            self.assertEqual(rv.proof_openers("p-7"), (None, rv.SHARE))   # another report on it
            with mock.patch.object(rv, "credited", return_value=({5: "erin"}, "")):
                self.assertEqual(rv.proof_openers("p-8"), ({uid("carol"): "carol", 5: "erin"}, ""))
            rv._history["p-9"] = [self.commit("u1", "x"), self.commit("u2", "x")]
            self.assertEqual(rv.proof_openers("p-9"), (None, rv.LATER))
        self.assertEqual(rv._reads, {"p-7": 4, "p-8": 1, "p-9": 1})

    def test_the_back_off_of_an_unknown_opener_doubles(self):
        self.prs["s1"] = []
        for f, hours in ((1, 0), (2, 2.1), (3, 6.2)):
            self.go(fresh=f == 1, hours=hours)
            self.assertEqual((len(self.asked), self.saved()["7"]["f"]), (1, f))

    def test_a_landing_of_several_people_is_kept_per_file(self):
        message = ("[site] 3 files (claim c1)\n\nReceipt: 4 proofs/p-7.lean x ab\nReceipt: 5 proofs/p-8.lean x ab\n"
                   "Receipt: 6 proofs/p-9.lean x ab\n")
        self.receipts = {k: f"r1 {k} 2026-12-12T02:50:11Z {w} proofs/p-{k + 3}.lean b10b 5e57" for k, w in
                         ((4, "carol"), (5, "dave"), (6, "erin"))}
        self.prs, self.history = {}, [self.commit("s1", self.BOT, message)]
        self.reports = [self.check(n) for n in (7, 8, 9)]
        self.votes = ["alice", "carol", "dave", "erin"]
        want = {"p-7": ["alice", "dave", "erin"], "p-8": ["alice", "carol", "erin"], "p-9": ["alice", "carol", "dave"]}
        for fresh in (True, False):   # read, then from the kept answers
            written = self.go(fresh=fresh)
            self.assertEqual({k: v["confirmed_by"] for w in written for k, v in w["checked"].items()}, want)
            self.assertEqual([p for p in self.asked if "/pulls" in p or "receipts" in p] == [], not fresh)
            state = self.saved()["openers"]
            self.assertEqual({k: v for k, v in state.items() if k[:2] == "s1"}, {f"s1 proofs/p-{k}.lean": self.kept(w) for k, w in ((7, "carol"), (8, "dave"), (9, "erin"))})
            self.put({"openers": state})

    def test_a_batch_landing_has_one_opener_for_every_file(self):
        self.history = [self.commit("s1", self.BOT, "[batch] 2 files from @x (#5)\n\nproofs/p-7.lean\nproofs/p-8.lean", 2)]
        self.reports = [self.check(n) for n in (7, 8)]
        self.votes = ["alice", "carol"]
        self.assertEqual(self.go(), [])
        self.assertEqual(["@carol (authored the proof)" in x for x in self.said], [True, True])
        self.assertEqual({k for k in self.saved()["openers"] if k[:2] == "s1"}, {self.K, "s1 proofs/p-8.lean"})
        self.prs["s1"] = []   # its message names nobody
        self.waits("GitHub links it to no pull request")

    def test_a_renamed_opener_is_not_counted(self):
        self.votes = ["alice", user("carol-new", uid("carol"))]
        self.excluded("carol-new")
        self.put({"openers": self.saved()["openers"]})
        self.excluded("carol-new", fresh=False)
        self.assertEqual(self.asked, [])
        self.votes = ["alice", user("carol", 77)]   # someone else who took the name
        self.counted("alice", "carol")
        self.votes = ["alice", user("someone-new", uid("someone"))]   # the commit's author
        self.excluded("someone-new")
        self.report["user"] = user("carol-new", uid("carol"))
        self.assertEqual(self.go(), [])
        self.assertIn("You authored this proof", self.said[0])

    def test_a_renamed_reporter_is_told_by_the_commit_too(self):
        self.report["user"] = user("someone-new", uid("someone"))
        self.assertEqual(self.go(), [])
        self.assertIn("You authored this proof", self.said[0])

    def test_a_renamed_credited_person_is_not_counted(self):
        self.solver = "Erin"
        self.go()
        kept = self.saved()["openers"]
        self.votes = ["alice", user("erin-new", uid("erin"))]
        for now in (RuntimeError("HTTP 404"), dict(user("erin", 88), created_at="2020-01-01T00:00:00Z")):
            self.accounts["Erin"] = now
            self.put({"openers": kept})
            self.excluded("erin-new", fresh=False)
        self.votes = ["alice", "bob"]
        self.put({"openers": kept})
        self.counted("alice", "bob", fresh=False)
        self.assertEqual(self.saved()["openers"][self.C], self.kept("Erin"))   # the number is not replaced

    def test_the_sender_of_a_receipt_must_still_have_the_name(self):
        self.prs, self.history = {}, [self.commit("s1", self.BOT, self.LANDED)]
        for now in (RuntimeError("HTTP 404"), None, {}, {"login": "Carol"}, dict(user("carol"), created_at="2026-12-13T00:00:00Z")):
            self.accounts["Carol"] = now
            self.waits("the sender on receipt 5 of the site has no GitHub account by that name now")
        self.accounts["Carol"] = RuntimeError("HTTP 502")
        self.waits("commit s1: it cannot be read (HTTP 502)")

    def test_the_last_used_answers_are_kept(self):
        self.put({"openers": {self.K: self.kept("carol"), "old": self.kept("a")}})
        with mock.patch.object(rv, "MAX_KEPT", 2):
            self.go(fresh=False)
        self.assertEqual(self.saved()["openers"], {self.K: self.kept("carol"), self.C: self.kept("zoe")})


class SiteJson(unittest.TestCase):
    def ask(self, answer):
        with mock.patch.object(rv.urllib.request, "urlopen", side_effect=[answer]) as urlopen:
            got = rv.site_json("problems/p-7")
        self.assertTrue(urlopen.call_args.args[0].full_url.endswith("/api/problems/p-7"))
        return got

    def test_answers(self):
        code = lambda n: rv.urllib.error.HTTPError("u", n, "", {}, None)
        self.assertEqual(self.ask(io.BytesIO(b'{"a": 1}')), {"a": 1})
        for none in (code(404), code(410)):
            self.assertEqual(self.ask(none), {})
        for unreadable in (code(503), io.BytesIO(b"<html>"), io.BytesIO(b"[]"), OSError("timed out")):
            self.assertIsNone(self.ask(unreadable))


class AuthorsReadWhenTheyMatter(Base):
    """The commits listing of a proof is a git-backend read: skipped only when the bot's last tally already covers every
    voter and there are too few confirmations to record."""

    def setUp(self):
        super().setUp()
        self.report = report(7, created=NOW - dt.timedelta(days=3), comments=2,
                             finding="The statement is faithful and the result is genuinely new")
        self.report["user"] = user("rep")
        self.comments, self.said, self.asked, self.author = [], [], 0, "solver"
        for p in (mock.patch.object(rv.proposal_check, "known_catalogue", return_value=({"p-7"}, None)),
                  mock.patch.object(rv, "exists_on_main", return_value=True),
                  mock.patch.object(rv.pv, "qualifies", return_value=(True, "contributor")),
                  mock.patch.object(rv, "PENDING", []),
                  mock.patch.object(rv, "proof_openers", return_value=({}, "")),
                  mock.patch.object(rv, "api", self.api)):
            p.start()
            self.addCleanup(p.stop)

    def api(self, path, method="GET", fields=None, paginate=False):
        if "commits?" in path:
            self.asked += 1
            return [{"author": user(self.author)}]
        if method != "GET" and "body" in (fields or {}):
            self.said.append(fields["body"])
        return list(self.comments) if "/comments?" in path else {}

    def vote(self, login, text="/confirm checked"):
        self.comments.append({"id": len(self.comments) + 1, "user": user(login), "body": text})

    def run_once(self):
        """Processes the report, then puts the bot's tally among the comments, as GitHub would."""
        self.asked, self.said[:] = 0, []
        r = rv.process(self.report, {"p-7"}, {})
        self.report["_previous"] = self.report.get("_votes", {}).get("checked")
        if self.said:
            self.comments = [c for c in self.comments if c["user"]["login"] != "github-actions[bot]"]
            self.comments.append({"id": 999, "user": {"login": "github-actions[bot]", "type": "Bot"}, "body": self.said[-1]})
        return r, self.asked

    def test_read_at_the_first_tally_then_only_for_a_new_voter_or_a_record(self):
        self.vote("alice")
        self.assertEqual(self.run_once(), (None, 1))
        self.assertEqual(self.run_once(), (None, 0), "nothing new: not read")
        self.assertEqual(self.said, [], "and the tally is the same text")
        self.vote("Bob")
        self.assertEqual(self.run_once(), ("pending", 1), "never recorded without them")

    def test_the_author_is_never_counted_and_stays_not_counted(self):
        self.author = "solver"
        self.vote("alice")
        self.run_once()
        self.vote("Solver")
        self.assertEqual(self.run_once(), (None, 1))
        self.assertIn("@Solver (authored the proof)", self.said[-1])
        self.assertEqual(self.run_once(), (None, 0))
        self.assertEqual(self.said, [], "still not counted, same text")

    def test_a_changed_target_cannot_inherit_the_previous_proofs_authors(self):
        self.author = "alice"
        self.vote("alice")
        self.vote("bob")
        self.assertEqual(self.run_once(), (None, 1))
        self.assertIn("@alice (authored the proof)", self.said[-1])
        self.report["body"] = self.report["body"].replace("p-7", "p-8")
        self.author = "other"
        self.assertEqual(rv.process(self.report, {"p-7", "p-8"}, {}), "pending")
        self.assertEqual(rv.PENDING[0]["entry"]["confirmed_by"], ["alice", "bob"])

    def test_an_author_found_later_is_excluded_before_the_record(self):
        self.vote("alice")
        self.run_once()
        self.author = "alice"   # alice replaced the proof meanwhile
        self.vote("bob")
        self.assertEqual(self.run_once(), (None, 1))
        self.assertIn("Confirmations: 1/2 (@bob)", self.said[-1])

    def test_reporter_who_is_the_author_is_told_at_the_first_tally(self):
        self.author = "rep"
        self.assertEqual(self.run_once(), (None, 1))
        self.assertIn("You authored this proof", self.said[-1])

    def test_a_tally_copied_by_someone_else_is_ignored(self):
        self.vote("mallory", rv.MARK + "\n- Confirmations: 1/2 (@alice)")
        self.vote("alice")
        self.assertEqual(self.run_once(), (None, 1))

    def test_reused_login_cannot_inherit_a_previous_authors_exclusion(self):
        self.author = "alice"
        self.vote("alice")
        self.vote("bob")
        self.assertEqual(self.run_once(), (None, 1))
        self.comments[0]["user"] = user("alice", 123)
        self.assertEqual(self.run_once(), ("pending", 1))
        self.assertEqual(rv.PENDING[0]["entry"]["confirmed_by"], ["alice", "bob"])


class FewerReads(Base):
    def test_throttled_prefetch_stops_the_pass_even_if_its_report_is_skipped(self):
        rows = [old_report(n, comments=1) for n in range(1, 6)]
        seen = []

        def read(num):
            if num == 2:
                raise RuntimeError("HTTP 429")
            return []

        def process(it, ids, reviewed):
            seen.append(it["number"])
            if it["number"] == 1:
                rv._ahead.get(1)
                # Wait until the worker has handled the failure, without asking for the result.
                rv._ahead.futures[2].exception(timeout=5)

        with mock.patch.object(rv, "list_reports", return_value=([], rows)), mock.patch.object(rv, "process", process), \
                mock.patch.object(rv, "fetch_comments", read), mock.patch.object(rv, "READ_AHEAD", 2):
            rv.main()
        self.assertEqual(seen, [1])

    def test_no_comment_read_when_the_listing_counts_none(self):
        for comments, reads in ((0, 0), (2, 1)):
            r = report(1, created=NOW - dt.timedelta(days=3), comments=comments)
            gh = GitHub([r], {})
            with mock.patch.object(rv.proposal_check, "known_catalogue", return_value=({"p-1"}, None)), \
                    mock.patch.object(rv, "api", gh):
                Path(self.state).unlink(missing_ok=True)
                rv.main()
            self.assertEqual(len([c for c in gh.calls if c[0] == "GET" and "issues/1/comments" in c[1]]), reads)

if __name__ == "__main__":
    unittest.main()
