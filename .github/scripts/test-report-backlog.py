import hashlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import call, patch
import zipfile

import report_backlog as backlog


REPO = "example/project"
BASE, A, B, C, SIDE = (f"{value:040x}" for value in (19, 18, 17, 16, 15))
PUBLISHER = ".github/workflows/cache-release-publish.yml"


def tag(source, *, report=False):
    return "lean-modules-" + source + ("-report" if report else "")


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


class GitHub:
    def __init__(self):
        self.ref = {"report": BASE, "compiler": C}
        self.refs = {}
        self.releases = {}
        self.assets = {}
        self.runs = {}
        self.listed_runs = {}
        self.artifacts = {}
        self.blobs = {}
        self.calls = []
        self.protected = True

    def history(self, tip, marker):
        self.calls.append(("history", tip, marker))
        chain = [C, B, A, BASE]
        chain = chain[chain.index(tip):]
        return chain if marker is None else chain[:chain.index(marker)]

    def release(self, version, source):
        self.refs[version] = {"sha": source, "type": "commit", "url": "unused"}
        self.releases[version] = {"tag_name": version, "draft": False, "prerelease": False, "assets": []}

    def asset(self, version, name, value):
        data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        identifier = len(self.assets) + 1
        self.assets[identifier] = data
        row = {"name": name, "id": identifier, "state": "uploaded", "size": len(data), "digest": digest(data)}
        self.releases[version]["assets"].append(row)
        return row

    def report(self, source, plan="publication-layout.json", parent=None):
        version = tag(source, report=True)
        self.release(version, source)
        if plan == "publication-layout.json":
            self.asset(version, plan, {"version": version, "kind": "report"})
        elif plan == "report-progress-v1.json":
            layout = {"schema": "report-progress-v1", "source": source}
            if parent is not None:
                layout["compiler_parent"] = {"run": parent[0], "attempt": parent[1]}
            self.asset(version, plan, layout)
        elif plan == "index.json":
            self.asset(version, plan, dict(schema="lean-module-shards-v1", kind="report",
                                           source=source, version=version, compiler_version=tag(source)))
        return version

    def compiler(self, source, *, historical=False, legacy=False):
        version = tag(source)
        self.release(version, source)
        index = dict(schema="lean-module-shards-v1", source=source, version=version, targets={}, shards={})
        if not legacy:
            index["kind"] = "compiler"
        row = self.asset(version, "index.json", index)
        if historical:
            self.asset(version, "published.json", dict(index_digest=row["digest"], version=version))

    def run(self, identifier, source, *, head=B, attempt=1, status="in_progress", conclusion=None, origin=REPO):
        row = dict(id=identifier, head_sha=head, run_attempt=attempt, path=PUBLISHER, head_branch="dev",
                   repository={"full_name": REPO}, head_repository={"full_name": origin},
                   status=status, conclusion=conclusion, event="push",
                   run_started_at=f"2026-11-28T00:{identifier:02}:00Z")
        self.runs[identifier] = row
        self.listed_runs[identifier] = row.copy()
        self.artifacts[identifier] = []
        archive = io.BytesIO()
        with zipfile.ZipFile(archive, "w") as stream:
            stream.writestr("source", source + "\n")
        data = archive.getvalue()
        self.blobs[identifier] = data
        self.artifacts[identifier].append(dict(id=identifier, name=f"generation-pin-{identifier}",
                                               digest=digest(data), expired=False))
        return row

    def api(self, path, *, pages=False):
        self.calls.append(path)
        if path.startswith("git/matching-refs/tags/"):
            prefix = path.removeprefix("git/matching-refs/tags/").partition("?")[0]
            rows = [{"ref": f"refs/tags/{version}", "object": obj}
                    for version, obj in self.refs.items() if version.startswith(prefix)]
            return [rows[:1], rows[1:]] if pages else rows
        if path.startswith("git/matching-refs/heads/"):
            name = path.rsplit("/", 1)[1]
            source = self.ref["report" if name.endswith("-report") else "compiler"]
            return [{"ref": f"refs/heads/{name}", "object": {"sha": source}}] if source else []
        if path == "branches/dev":
            return {"protected": self.protected, "commit": {"sha": C}}
        if path.startswith("releases/tags/"):
            version = path.removeprefix("releases/tags/")
            if version not in self.releases:
                raise RuntimeError("gh: Not Found (HTTP 404)")
            return self.releases[version]
        if path.startswith("actions/workflows/") and pages:
            status = path.split("status=")[1].split("&")[0]
            return [{"workflow_runs": [row for row in self.listed_runs.values() if row["status"] == status]}]
        if path.startswith("actions/runs/"):
            run, _, rest = path.removeprefix("actions/runs/").partition("/")
            if rest == "artifacts?per_page=100" and pages:
                return [{"artifacts": self.artifacts[int(run)]}]
            if rest == f"attempts/{self.runs[int(run)]['run_attempt']}/jobs?per_page=100" and pages:
                job = dict(name="pin", run_id=int(run), run_attempt=self.runs[int(run)]["run_attempt"], runner_id=1)
                return [{"jobs": self.runs[int(run)].get("jobs", [job])}]
            if not rest and not pages:
                return self.runs[int(run)]
        raise AssertionError(path)

    def gh(self, *args):
        path = args[-1]
        self.calls.append(path)
        if args[:3] == ("api", "-H", "Accept: application/octet-stream"):
            return self.assets[int(path.rsplit("/", 1)[1])], {}
        if args[0] == "api" and path.startswith(f"repos/{REPO}/actions/artifacts/") and path.endswith("/zip"):
            return self.blobs[int(path.split("/")[-2])], {}
        raise AssertionError(args)


class SelectorTests(unittest.TestCase):
    def setUp(self):
        self.remote = GitHub()
        self.enterContext(patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}))
        self.enterContext(patch.object(backlog, "first_parents", self.remote.history))
        self.enterContext(patch.object(backlog.pin, "first_parents", self.remote.history))
        self.enterContext(patch.object(backlog.pin, "api", self.remote.api))
        self.enterContext(patch.object(backlog.pin, "gh_read", self.remote.gh))

    def test_report_receipt_without_branch_skips_only_finished_work(self):
        remote = self.remote
        remote.ref["report"] = None
        version = remote.report(A, "index.json")
        staged = remote.report(C, "index.json")
        remote.compiler(C, historical=True)
        row = remote.releases[version]["assets"][0]
        self.assertEqual(backlog.publication_status("report", A), "staged")
        remote.asset(version, "published.json", dict(index_digest=row["digest"], version=version))
        self.assertEqual(backlog.publication_status("report", A), "published")
        self.assertEqual(backlog.select_backlog()["source"], C)
        remote.asset(staged, "published.json", dict(index_digest=row["digest"], version=staged))
        with self.assertRaisesRegex(ValueError, "promotion differs"):
            backlog.publication_status("report", C)

    def test_exact_status_reads_the_marker_only_after_the_index_arrives(self):
        version = tag(C)
        self.remote.release(version, C)
        with patch.object(backlog.pin, "marker_source", wraps=backlog.pin.marker_source) as marker:
            self.assertEqual(backlog.publication_status("compiler", C), "missing")
            self.remote.asset(version, "candidate-index.json", {})
            self.assertEqual(backlog.publication_status("compiler", C), "staged")
            self.remote.releases[version]["assets"].append(dict(name="index.json", state="starter", size=0))
            self.assertEqual(backlog.publication_status("compiler", C), "staged")
            marker.assert_not_called()
            self.remote.compiler(C)
            self.assertEqual(backlog.publication_status("compiler", C), "published")
            marker.assert_called_once_with("compiler")

    def test_verified_report_index_and_backlog_keep_a_newer_candidate(self):
        remote = self.remote
        remote.ref["report"] = None
        old = remote.report(A, "index.json")
        new = remote.report(C, "index.json")
        remote.releases[old]["assets"][0]["label"] = "verified-report-index"
        remote.releases[new]["assets"][0]["name"] = "candidate-index.json"
        remote.compiler(C, historical=True)
        remote.releases[old]["assets"].append(dict(name="published.json", id=159, state="starter", size=0))
        self.assertEqual(backlog.publication_status("report", A), "published")
        self.assertEqual(backlog.publication_status("report", C), "staged")
        self.assertEqual(backlog.select_backlog()["source"], C)

    def test_report_marker_rejects_a_conflicting_receipt(self):
        remote = self.remote
        remote.ref["report"] = A
        version = remote.report(A, "index.json")
        self.assertEqual(backlog.publication_status("report", A), "published")
        remote.asset(version, "published.json", dict(index_digest="sha256:" + "0" * 64, version=version))
        with self.assertRaisesRegex(ValueError, "promotion differs"):
            backlog.publication_status("report", A)

    def test_older_receipt_remains_readable_when_marker_release_is_missing_or_draft(self):
        remote = self.remote
        remote.ref["compiler"] = B
        remote.compiler(A, historical=True)
        remote.compiler(C)  # Newer index uploaded before verification by the old protocol.
        for state in ("draft", "missing"):
            with self.subTest(state=state):
                remote.compiler(B)
                if state == "draft":
                    remote.releases[tag(B)]["draft"] = True
                else:
                    del remote.releases[tag(B)]
                self.assertEqual(backlog.pin.published_source("compiler"), A)
                self.assertEqual(backlog.publication_status("compiler", A), "published")
                self.assertEqual(backlog.publication_status("compiler", B), "missing")
                self.assertEqual(backlog.publication_status("compiler", C), "staged")

    def test_report_parent_uses_verified_indices_and_ignores_a_newer_candidate(self):
        remote = self.remote
        remote.ref["compiler"] = BASE
        remote.compiler(BASE)
        remote.compiler(B)
        remote.releases[tag(B)]["assets"][0]["label"] = "verified-compiler-index"
        remote.release(tag(C), C)
        remote.asset(tag(C), "candidate-index.json",
                     dict(schema=backlog.INDEX_SCHEMA, source=C, kind="compiler", version=tag(C)))
        remote.compiler(SIDE)
        remote.releases[tag(SIDE)]["assets"][0]["label"] = "verified-compiler-index"
        self.assertEqual(backlog.pin.published_source("compiler"), B)
        self.assertEqual(backlog.publication_status("compiler", C), "staged")
        remote.ref["compiler"] = None
        self.assertEqual(backlog.pin.published_source("compiler"), B)
        self.assertNotIn("releases/tags/" + tag(SIDE), remote.calls)

    def test_report_parent_requires_a_verified_compiler_index(self):
        remote = self.remote
        remote.compiler(A)
        remote.compiler(BASE)
        remote.ref["compiler"] = BASE
        self.assertEqual(backlog.pin.published_source("compiler"), BASE)
        self.assertEqual(backlog.publication_status("compiler", A), "staged")
        remote.releases[tag(A)]["assets"][0]["label"] = "verified-compiler-index"
        self.assertEqual(backlog.pin.published_source("compiler"), A)
        self.assertEqual(backlog.publication_status("compiler", A), "published")

    def test_event_b_finishes_interrupted_a_then_requeries_live_c(self):
        remote = self.remote
        version_a = remote.report(A, "report-progress-v1.json")
        remote.compiler(A, historical=True)
        overflow = version_a + "-part-2"
        remote.release(overflow, A)
        remote.asset(overflow, "early-report-fixture.tar.gz", {"fixture": True})
        event_b = remote.run(11, B, head=B)
        with tempfile.TemporaryDirectory() as tmp:
            event = Path(tmp) / "event.json"
            event.write_text(json.dumps({"action": "in_progress", "workflow_run": event_b}))
            with patch.dict(os.environ, {"GITHUB_EVENT_NAME": "workflow_run", "GITHUB_EVENT_PATH": str(event)}):
                self.assertEqual(backlog.select_backlog()["source"], A)
                self.assertFalse(any(isinstance(call, str) and call.startswith("actions/") for call in remote.calls))
                self.assertNotIn("releases/tags/" + overflow, remote.calls)

                # A failed after staging its complete index. A duplicate wake still owns A.
                remote.asset(version_a, "index.json",
                             dict(schema="lean-module-shards-v1", kind="report", source=A,
                                  version=version_a, compiler_version=tag(A)))
                remote.run(12, C, head=B, attempt=2)
                self.assertEqual(backlog.select_backlog()["source"], A)
                self.assertEqual(remote.ref["report"], BASE)

                remote.ref["report"] = A
                self.assertEqual(backlog.select_backlog()["source"], "")
                self.assertEqual(backlog.publication_status("report", A), "published")
                current = backlog.active_compiler_runs()[0]
                self.assertEqual((current["id"], current["run_attempt"]), (12, 2))
                self.assertEqual(backlog.recorded_parent_source(current["id"]), C)
                self.assertEqual(current["head_sha"], B)
                self.assertEqual(backlog.select_backlog()["source"], "")

    def test_historical_compiler_is_exact_and_first_parent_order_beats_tag_order(self):
        remote = self.remote
        remote.report(B)
        remote.report(A)
        remote.report(SIDE)
        remote.report(BASE)
        remote.compiler(B, historical=True)
        remote.compiler(A, historical=True)
        self.assertEqual(backlog.select_backlog()["source"], A)
        for skipped in (B, SIDE, BASE):
            self.assertNotIn("releases/tags/" + tag(skipped, report=True), remote.calls)

    def test_waiting_retry_with_an_older_pin_does_not_claim_the_writer(self):
        self.remote.run(10, A)
        waiter = self.remote.run(11, A, attempt=2)
        waiter["jobs"] = [dict(name="publish / pin", run_id=11, run_attempt=1, runner_id=1),
                          dict(name="writer / publish / plan", run_id=11, run_attempt=2, runner_id=0)]
        self.assertEqual(backlog.matching_parent(A, 11)["id"], 10)
        self.assertFalse(backlog.compiler_writer_started(waiter))
        waiter["jobs"].append(dict(name="writer / publish / coordinate", run_id=11, run_attempt=2, runner_id=1))
        self.assertTrue(backlog.compiler_writer_started(waiter))

    def test_matching_parent_replays_writer_after_reading_the_pin_and_refreshing(self):
        for attempt, started, actions, accepted in (
                (1, False, ["admit"], True),
                (2, False, ["jobs", "next"], False),
                (2, True, ["jobs", "await"], True)):
            with self.subTest(attempt=attempt, started=started):
                remote = self.remote
                row = remote.run(11, A, attempt=attempt)
                row["jobs"] = [dict(name="writer / pin", run_id=11, run_attempt=attempt,
                                    runner_id=int(started))]
                remote.calls.clear()
                expected = backlog.matching_parent(A)
                self.assertIs(expected, row if accepted else None)
                baseline = remote.calls.copy()
                self.assertEqual(baseline[2:6], [
                    "actions/runs/11", "actions/runs/11/artifacts?per_page=100",
                    f"repos/{REPO}/actions/artifacts/11/zip", "actions/runs/11"])
                self.assertEqual(baseline[6:], [] if attempt == 1 else [
                    "actions/runs/11/attempts/2/jobs?per_page=100"])
                remote.calls.clear()
                with patch.dict(os.environ, {"TRURETURING_REPORT_PHASE": "reader"}), \
                        patch.object(backlog, "phase_query", side_effect=[[0], *actions]) as phase:
                    self.assertIs(backlog.matching_parent(A), expected)
                self.assertEqual(remote.calls, baseline)
                queries = [("writer", [attempt, True, True, None])]
                if attempt != 1:
                    queries.append(("writer", [attempt, True, True, started]))
                self.assertEqual([item.args for item in phase.call_args_list[1:]], queries)

    def test_matching_parent_keeps_first_ended_run_and_skips_unmatched_pins(self):
        first = self.remote.run(11, A)
        first.update(status="completed", conclusion="failure")
        self.remote.run(10, A).update(status="completed", conclusion="success")
        self.remote.run(12, B)
        with patch.dict(os.environ, {"TRURETURING_REPORT_PHASE": "reader"}), \
                patch.object(backlog, "phase_query", side_effect=[[2, 0, 1]]):
            self.assertIs(backlog.matching_parent(A, 10), first)
        self.assertEqual(self.remote.calls.count("actions/runs/12"), 1)
        self.assertEqual(self.remote.calls.count("actions/runs/10"), 2)
        self.assertEqual(self.remote.calls.count("actions/runs/11"), 2)

    def test_matching_parent_uses_refreshed_attempt_without_truncating_it(self):
        for current in (1, 2**64):
            row = self.remote.run(11, A, attempt=2)
            row["run_attempt"] = current
            with patch.dict(os.environ, {"TRURETURING_REPORT_PHASE": "reader"}), \
                    patch.object(backlog, "phase_query", side_effect=[[0], "admit"] if current == 1 else [[0]]):
                self.assertIs(backlog.matching_parent(A), row)
            self.assertEqual(self.remote.calls[-1], "actions/runs/11" if current == 1 else
                             f"actions/runs/11/attempts/{current}/jobs?per_page=100")

    def test_matching_parent_stops_on_invalid_writer_actions_and_jobs_failure(self):
        self.remote.run(11, A, attempt=2)
        for decisions, jobs in ((["next"], 0), (["jobs", "admit"], 1)):
            self.remote.calls.clear()
            with patch.dict(os.environ, {"TRURETURING_REPORT_PHASE": "reader"}), \
                    patch.object(backlog, "phase_query", side_effect=[[0], *decisions]):
                with self.assertRaisesRegex(ValueError, "invalid compiler writer decision"):
                    backlog.matching_parent(A)
            self.assertEqual(sum("/jobs?" in path for path in self.remote.calls), jobs)
        with patch.dict(os.environ, {"TRURETURING_REPORT_PHASE": "reader"}), \
                patch.object(backlog, "phase_query", side_effect=[[0], "jobs"]), \
                patch.object(backlog, "compiler_writer_started", side_effect=OSError("jobs failed")):
            with self.assertRaisesRegex(OSError, "jobs failed"):
                backlog.matching_parent(A)

    def test_matching_parent_session_rejects_overflow_before_writer(self):
        self.remote.run(11, A, attempt=2)["run_attempt"] = 2**64
        env = {"TRURETURING_REPORT_PHASE": "phase", "TRURETURING_REPORT_SESSION": "session"}
        with patch.dict(os.environ, env), patch.object(backlog, "_archive_checks") as readers:
            readers.return_value.side_effect = [[0], None]
            with self.assertRaisesRegex(ValueError, "invalid compiler session observation"):
                backlog.matching_parent(A)
        self.assertEqual([c.args for c in readers.call_args_list], [("phase",), ("session",)])
        self.assertEqual(readers.return_value.call_args.args,
                         ("report-session", [11, 2**64, 11, 2**64, "in_progress", None]))
        self.assertEqual(self.remote.calls[-1], "actions/runs/11")

    def test_initial_report_accepts_current_compiler_and_ignores_overflow_only(self):
        remote = self.remote
        remote.ref["report"] = None
        overflow = tag(A, report=True) + "-part-12"
        remote.release(overflow, A)
        remote.asset(overflow, "report-progress-v1.json", {"schema": "report-progress-v1", "source": A})
        remote.report(B, "not-started")
        remote.report(C, "index.json")
        remote.compiler(C)
        self.assertEqual(backlog.select_backlog()["source"], C)
        self.assertIn(("history", C, None), remote.calls)
        self.assertNotIn("releases/tags/" + overflow, remote.calls)

    def test_staged_compiler_blocks_ahead_source_and_finds_current_matching_attempt(self):
        remote = self.remote
        remote.report(A, "report-progress-v1.json")
        remote.compiler(A)
        remote.report(C, "publication-layout.json")
        remote.compiler(C)
        remote.run(13, A, attempt=1, head=C, status="waiting")["run_attempt"] = 2
        remote.run(14, C, head=A)
        remote.run(15, A, origin="fork/project")
        result = backlog.select_backlog()
        self.assertEqual((result["source"], result["pending_source"]), ("", A))
        self.assertEqual(result["pending_reason"], "compiler-active")
        self.assertEqual((result["parent_run"], result["parent_attempt"], result["parent_active"]), (13, 2, "true"))
        self.assertNotIn("actions/runs/15", remote.calls)
        self.assertNotIn("releases/tags/" + tag(C, report=True), remote.calls)

    def test_failed_unpromoted_compiler_blocks_until_same_source_is_published(self):
        remote = self.remote
        remote.report(A)
        remote.compiler(A)
        remote.report(C)
        remote.compiler(C)
        remote.run(13, A, status="completed", conclusion="failure")
        remote.run(14, C)
        result = backlog.select_backlog()
        self.assertEqual((result["source"], result["pending_source"], result["pending_reason"]),
                         ("", A, "compiler-staged"))
        self.assertEqual(remote.ref["report"], BASE)
        remote.compiler(A, historical=True)
        self.assertEqual(backlog.select_backlog()["source"], A)

    def test_persisted_plan_recovers_failed_parent_on_a_new_wake(self):
        remote = self.remote
        remote.report(A, "report-progress-v1.json", parent=(13, 2))
        parent = remote.run(13, A, attempt=3, status="completed", conclusion="failure")
        remote.run(14, C)
        result = backlog.select_backlog()
        self.assertEqual((result["pending_source"], result["parent_run"], result["parent_attempt"]), (A, 13, 3))
        self.assertEqual(result["pending_reason"], "compiler-failed")
        parent["run_attempt"] = 1
        with self.assertRaisesRegex(ValueError, "predates its persisted report plan"):
            backlog.select_backlog()

    def test_missing_exact_compiler_stays_pending_when_compiler_marker_is_newer(self):
        self.remote.report(A, "report-progress-v1.json")
        result = backlog.select_backlog()
        self.assertEqual((result["source"], result["pending_source"], result["pending_reason"]),
                         ("", A, "compiler-missing"))

    def test_legacy_compiler_cannot_supply_split_report(self):
        self.remote.report(C)
        self.remote.compiler(C, legacy=True)
        self.assertIsNone(backlog.pin.published_source("compiler"))
        self.assertEqual(backlog.select_backlog()["pending_reason"], "compiler-legacy")

    def test_partial_reservations_and_drafts_do_not_count_as_started(self):
        interrupted = self.remote.report(A, "not-started")
        self.remote.releases[interrupted]["assets"].append({"name": "publication-layout.json", "state": "starter",
                                                           "size": 0})
        draft = self.remote.report(B)
        self.remote.releases[draft]["draft"] = True
        self.remote.refs[tag(C, report=True)] = {"sha": C, "type": "commit"}
        self.assertEqual(backlog.select_backlog()["pending_source"], "")

    def test_rejects_mismatched_release_tag_and_mutated_metadata(self):
        version = self.remote.report(A)
        self.remote.refs[version]["sha"] = SIDE
        with self.assertRaisesRegex(ValueError, "differs from its protected source"):
            backlog.select_backlog()
        self.remote.refs[version]["sha"] = A
        row = self.remote.releases[version]["assets"][0]
        self.remote.assets[row["id"]] += b"\n"
        with self.assertRaisesRegex(ValueError, "differs from its digest or size"):
            backlog.select_backlog()

    def test_rejects_promotion_receipt_for_other_index(self):
        self.remote.report(A)
        self.remote.compiler(A, historical=True)
        row = self.remote.releases[tag(A)]["assets"][0]
        row["digest"] = "sha256:" + "a" * 64
        with self.assertRaisesRegex(ValueError, "promotion differs from its index"):
            backlog.select_backlog()

    def test_rejects_unprotected_dev(self):
        self.remote.protected = False
        with self.assertRaisesRegex(ValueError, "dev must be protected"):
            backlog.select_backlog()


class HistoryTests(unittest.TestCase):
    def test_protected_history_excludes_side_parent_and_rejects_side_parent_marker(self):
        env = {"GITHUB_REPOSITORY": REPO, "GITHUB_SERVER_URL": "https://github.com"}
        for marker, depth in ((BASE, ["--depth=4"]), (SIDE, ["--depth=3"]), (None, [])):
            with (
                self.subTest(marker=marker),
                patch.dict(os.environ, env),
                patch.object(backlog.pin, "api") as api,
                patch.object(backlog.pin.subprocess, "run") as run,
                patch.object(backlog.pin.subprocess, "check_output") as history,
            ):
                api.return_value = {"merge_base_commit": {"sha": marker}, "ahead_by": 2 if marker == SIDE else 3}
                history.return_value = f"{C}\n{A}\n{BASE}\n"
                if marker == SIDE:
                    with self.assertRaisesRegex(ValueError, "first-parent history"):
                        backlog.first_parents(C, marker)
                else:
                    self.assertEqual(backlog.first_parents(C, marker), [C, A] if marker else [C, A, BASE])
                if marker:
                    api.assert_called_once_with(f"compare/{marker}...{C}?per_page=1")
                else:
                    api.assert_not_called()
                directory = run.call_args_list[0].args[0][-1]
                self.assertEqual(run.call_args_list, [
                    call(["git", "init", "--bare", "--quiet", directory], check=True, timeout=30),
                    call(["git", "-C", directory, "fetch", "--quiet", "--no-tags", "--filter=tree:0",
                          *depth, f"https://github.com/{REPO}.git", C], check=True, timeout=300),
                ])
                history.assert_called_once_with(["git", "-C", directory, "rev-list", "--first-parent", C],
                                                text=True, timeout=60)
                self.assertFalse(Path(directory).exists())


if __name__ == "__main__":
    unittest.main()
