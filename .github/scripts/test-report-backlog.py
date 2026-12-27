import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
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

    def report(self, source):
        version = tag(source, report=True)
        self.release(version, source)
        self.asset(version, "index.json", dict(schema="lean-module-shards-v1", kind="report",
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
        if path.startswith("git/matching-refs/tags/") and not pages:
            prefix = path.removeprefix("git/matching-refs/tags/")
            return [{"ref": f"refs/tags/{version}", "object": obj}
                    for version, obj in self.refs.items() if version.startswith(prefix)]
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


class PublicationAndParentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        runtime = os.environ.get("TRURETURING_REPORT_SESSION")
        if not runtime:
            profile = Path(__file__).resolve().parents[2] / "Meta/report-publisher-facts"
            env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
                       MISE_CEILING_PATHS=str(profile.parent), MISE_TRUSTED_CONFIG_PATHS=str(profile))
            tool = "trureturing-compiled-judge-runtime"
            runtime = subprocess.check_output(["mise", "-q", "-C", profile, "exec", "http:" + tool,
                                               "--", "/usr/bin/which", tool], env=env, text=True).strip()
        cls.enterClassContext(patch.dict(os.environ, TRURETURING_REPORT_PHASE=runtime,
                                         TRURETURING_REPORT_SESSION=runtime))

    def setUp(self):
        self.remote = GitHub()
        self.enterContext(patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}))
        self.enterContext(patch.object(backlog.pin, "api", self.remote.api))
        self.enterContext(patch.object(backlog.pin, "gh_read", self.remote.gh))

    def test_report_receipt_without_marker_binds_the_exact_index(self):
        remote = self.remote
        remote.ref["report"] = None
        version = remote.report(A)
        staged = remote.report(C)
        row = remote.releases[version]["assets"][0]
        self.assertEqual(backlog.publication_status("report", A), "staged")
        remote.asset(version, "published.json", dict(index_digest=row["digest"], version=version))
        self.assertEqual(backlog.publication_status("report", A), "published")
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

    def test_verified_report_and_staged_candidate_have_distinct_status(self):
        remote = self.remote
        remote.ref["report"] = None
        old = remote.report(A)
        new = remote.report(C)
        remote.releases[old]["assets"][0]["label"] = "verified-report-index"
        remote.releases[new]["assets"][0]["name"] = "candidate-index.json"
        remote.releases[old]["assets"].append(dict(name="published.json", id=159, state="starter", size=0))
        self.assertEqual(backlog.publication_status("report", A), "published")
        self.assertEqual(backlog.publication_status("report", C), "staged")

    def test_report_marker_rejects_a_conflicting_receipt(self):
        remote = self.remote
        remote.ref["report"] = A
        version = remote.report(A)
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
                self.assertEqual(backlog.publication_status("compiler", A), "published")
                self.assertEqual(backlog.publication_status("compiler", B), "missing")
                self.assertEqual(backlog.publication_status("compiler", C), "staged")

    def test_compiler_index_becomes_published_after_verification(self):
        remote = self.remote
        remote.compiler(A)
        remote.ref["compiler"] = BASE
        self.assertEqual(backlog.publication_status("compiler", A), "staged")
        remote.releases[tag(A)]["assets"][0]["label"] = "verified-compiler-index"
        self.assertEqual(backlog.publication_status("compiler", A), "published")

    def test_newest_active_compiler_uses_the_pinned_source_not_the_run_head(self):
        self.remote.run(11, B, head=B)
        self.remote.run(12, C, head=B, attempt=2)
        current = backlog.active_compiler_runs()[0]
        self.assertEqual((current["id"], current["run_attempt"]), (12, 2))
        self.assertEqual(backlog.recorded_parent_source(current["id"]), C)
        self.assertEqual(current["head_sha"], B)

    def test_parent_source_ignores_expired_pins_and_rejects_live_duplicates(self):
        self.remote.run(11, A)
        pins = self.remote.artifacts[11]
        pins[0]["expired"] = True
        self.assertIsNone(backlog.recorded_parent_source(11))
        pins.append(dict(pins[0], expired=False))
        self.assertEqual(backlog.recorded_parent_source(11), A)
        pins.append(pins[-1].copy())
        with self.assertRaisesRegex(ValueError, "single unexpired artifact"):
            backlog.recorded_parent_source(11)

    def test_waiting_retry_with_an_older_pin_does_not_claim_the_writer(self):
        self.remote.run(10, A)
        waiter = self.remote.run(11, A, attempt=2)
        waiter["jobs"] = [dict(name="publish / pin", run_id=11, run_attempt=1, runner_id=1),
                          dict(name="writer / publish / plan", run_id=11, run_attempt=2, runner_id=0)]
        self.assertEqual(backlog.matching_parent(A, 11)["id"], 10)
        self.assertFalse(backlog.compiler_writer_started(waiter))
        waiter["jobs"].append(dict(name="writer / publish / coordinate", run_id=11, run_attempt=2, runner_id=1))
        self.assertTrue(backlog.compiler_writer_started(waiter))

    def test_matching_parent_reads_the_pin_and_refreshes_before_checking_retry_jobs(self):
        for attempt, started, accepted in ((1, False, True), (2, False, False), (2, True, True)):
            with self.subTest(attempt=attempt, started=started):
                remote = self.remote
                row = remote.run(11, A, attempt=attempt)
                row["jobs"] = [dict(name="writer / pin", run_id=11, run_attempt=attempt,
                                    runner_id=int(started))]
                remote.calls.clear()
                self.assertIs(backlog.matching_parent(A), row if accepted else None)
                self.assertEqual(remote.calls[2:6], [
                    "actions/runs/11", "actions/runs/11/artifacts?per_page=100",
                    f"repos/{REPO}/actions/artifacts/11/zip", "actions/runs/11"])
                self.assertEqual(remote.calls[6:], [] if attempt == 1 else [
                    "actions/runs/11/attempts/2/jobs?per_page=100"])

    def test_matching_parent_keeps_first_ended_run_and_skips_unmatched_pins(self):
        first = self.remote.run(11, A)
        first.update(status="completed", conclusion="failure")
        self.remote.run(10, A).update(status="completed", conclusion="success")
        self.remote.run(12, B)
        self.assertIs(backlog.matching_parent(A, 10), first)
        self.assertEqual(self.remote.calls.count("actions/runs/12"), 1)
        self.assertEqual(self.remote.calls.count("actions/runs/10"), 2)
        self.assertEqual(self.remote.calls.count("actions/runs/11"), 2)

    def test_matching_parent_uses_the_refreshed_attempt(self):
        row = self.remote.run(11, A, attempt=1)
        row["run_attempt"] = 2
        self.assertIs(backlog.matching_parent(A), row)
        self.assertEqual(self.remote.calls[-1], "actions/runs/11/attempts/2/jobs?per_page=100")

    def test_missing_reader_blocks_parent_selection_until_restored(self):
        row = self.remote.run(11, A, attempt=2)
        for name in ("TRURETURING_REPORT_PHASE", "TRURETURING_REPORT_SESSION"):
            with self.subTest(name=name), patch.dict(os.environ):
                del os.environ[name]
                with self.assertRaisesRegex(KeyError, name):
                    backlog.matching_parent(A)
        self.assertIs(backlog.matching_parent(A), row)

    def test_matching_parent_stops_on_invalid_writer_actions_and_jobs_failure(self):
        self.remote.run(11, A, attempt=2)
        for decisions, jobs in ((["next"], 0), (["jobs", "admit"], 1)):
            self.remote.calls.clear()
            with patch.object(backlog, "phase_query", side_effect=[[0], *decisions]):
                with self.assertRaisesRegex(ValueError, "invalid compiler writer decision"):
                    backlog.matching_parent(A)
            self.assertEqual(sum("/jobs?" in path for path in self.remote.calls), jobs)
        with patch.object(backlog, "compiler_writer_started", side_effect=OSError("jobs failed")):
            with self.assertRaisesRegex(OSError, "jobs failed"):
                backlog.matching_parent(A)
        self.assertEqual(backlog.matching_parent(A)["id"], 11)

    def test_matching_parent_session_rejects_overflow_before_writer(self):
        self.remote.run(11, A, attempt=2)["run_attempt"] = 2**64
        with self.assertRaisesRegex(ValueError, "invalid compiler session observation"):
            backlog.matching_parent(A)
        self.assertEqual(self.remote.calls[-1], "actions/runs/11")

    def test_matching_parent_ignores_forks_and_matches_a_waiting_retry_by_pin(self):
        remote = self.remote
        owner = remote.run(13, A, head=C, status="waiting")
        owner["run_attempt"] = 2
        remote.run(14, C, head=A)
        remote.run(15, A, origin="fork/project")
        self.assertIs(backlog.matching_parent(A), owner)
        self.assertNotIn("actions/runs/15", remote.calls)

    def test_matching_parent_recovers_a_saved_run_after_failure(self):
        parent = self.remote.run(13, A, attempt=3, status="completed", conclusion="failure")
        self.remote.run(14, C)
        self.assertIs(backlog.matching_parent(A, 13), parent)

    def test_legacy_compiler_cannot_supply_split_report(self):
        self.remote.compiler(C, legacy=True)
        self.assertEqual(backlog.publication_status("compiler", C), "legacy")

    def test_rejects_mismatched_release_tag_and_mutated_metadata(self):
        version = self.remote.report(A)
        self.remote.ref["report"] = A
        self.remote.refs[version]["sha"] = SIDE
        with self.assertRaisesRegex(ValueError, "differs from its protected source"):
            backlog.publication_status("report", A)
        self.remote.refs[version]["sha"] = A
        row = self.remote.releases[version]["assets"][0]
        self.remote.assets[row["id"]] += b"\n"
        with self.assertRaisesRegex(ValueError, "differs from its digest or size"):
            backlog.publication_status("report", A)

    def test_rejects_promotion_receipt_for_other_index(self):
        self.remote.compiler(A, historical=True)
        row = self.remote.releases[tag(A)]["assets"][0]
        row["digest"] = "sha256:" + "a" * 64
        with self.assertRaisesRegex(ValueError, "promotion differs from its index"):
            backlog.publication_status("compiler", A)

    def test_rejects_unprotected_dev(self):
        self.remote.protected = False
        with self.assertRaisesRegex(ValueError, "dev must be protected"):
            backlog.pin.protected_tip("dev")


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
