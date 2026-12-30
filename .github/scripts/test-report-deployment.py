"""Report publisher activation, completion and replay against a recording GitHub API."""

from importlib import import_module
import gzip
import hashlib
import io
import json
import zipfile
import os
import subprocess
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import call, patch

observer = import_module("report-deployment")


class DeploymentTests(unittest.TestCase):
    def setUp(self):
        start = self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected process")))
        self.addCleanup(start.assert_not_called)
        self.run, self.attempt = 123, 1
        self.row = dict(id=123, run_attempt=1, name=observer.NAME, path=observer.WORKFLOW,
                        head_sha="a" * 40, head_branch="dev", head_repository={"full_name": observer.REPOSITORY},
                        repository={"full_name": observer.REPOSITORY}, event="workflow_run",
                        status="in_progress", conclusion=None)
        self.jobs = [dict(run_id=123, run_attempt=1, name="backlog / pin", status="queued",
                          conclusion=None, runner_id=None, steps=[])]
        self.deployments, self.states = [], {}
        self.enterContext(patch.dict(os.environ, {"GITHUB_REPOSITORY": observer.REPOSITORY}))
        self.enterContext(patch.object(observer, "api", side_effect=self.api))

    def api(self, path, *, body=None, pages=False):
        if path == "branches/dev":
            return dict(name="dev", protected=True)
        attempt = f"actions/runs/{self.run}/attempts/{self.attempt}"
        if path == attempt:
            return dict(self.row)
        if path == attempt + "/jobs?per_page=100" and pages:
            return [dict(jobs=self.jobs)]
        if path.startswith("deployments?") and pages:
            self.assertIn("environment=report-release", path)
            self.assertIn("task=lean-report-publish", path)
            self.assertIn("sha=" + self.row["head_sha"], path)
            return [list(self.deployments)]
        if path == "deployments":
            identifier = len(self.deployments) + 1
            self.assertEqual(body["auto_merge"], False)
            self.assertEqual(body["required_contexts"], [])
            self.assertTrue(body["transient_environment"])
            row = dict(body, id=identifier, sha=body["ref"])
            self.deployments.append(row)
            self.states[identifier] = []
            return row
        if path.startswith("deployments/"):
            identifier = int(path.split("/")[1])
            if path.endswith("/statuses?per_page=1"):
                return self.states[identifier][:1]
            self.assertTrue(path.endswith("/statuses"))
            self.assertFalse(body["auto_inactive"])
            if body["state"] != "in_progress":
                self.assertEqual(body["log_url"], body["environment_url"])
            self.assertTrue(body["log_url"].endswith(f"/{self.run}/attempts/{self.attempt}"))
            self.states[identifier].insert(0, body)
            return body
        self.fail(path)

    def reconcile(self):
        return observer.reconcile(self.run, self.attempt)

    def test_gateway_failure_recovers_only_jobs_from_the_requested_attempt(self):
        self.row.update(status="completed", conclusion="success")
        job = dict(self.jobs[0], status="completed", conclusion="success", runner_id=91)
        pages = [{"jobs": [dict(job, run_attempt=2), dict(job, run_id=124)]}, {"jobs": []}]

        def gateway(path, **options):
            if path == "actions/runs/123/attempts/1/jobs?per_page=100":
                raise subprocess.CalledProcessError(1, ["gh", "api"], stderr="gh: Server Error (HTTP 502)")
            if path == "actions/runs/123/jobs?filter=all&per_page=20":
                self.assertEqual(options, {"pages": True})
                return pages
            return self.api(path, **options)

        with patch.object(observer, "api", side_effect=gateway):
            self.assertIsNone(self.reconcile())
            self.assertEqual(self.deployments, [])
            pages[1]["jobs"].append(job)
            self.assertEqual(self.reconcile(), 1)
            self.assertEqual(self.states[1][0]["state"], "success")

    def test_forbidden_job_read_is_propagated(self):
        denied = subprocess.CalledProcessError(1, ["gh", "api"], stderr="gh: Forbidden (HTTP 403)")
        with patch.object(observer, "api", side_effect=denied) as request:
            with self.assertRaises(subprocess.CalledProcessError):
                observer.activation(self.run, self.attempt, self.row)
            request.assert_called_once_with("actions/runs/123/attempts/1/jobs?per_page=100", pages=True)

    def test_pin_queued_is_visible_and_callbacks_never_duplicate_or_regress(self):
        self.assertEqual(self.reconcile(), 1)
        self.jobs[0]["name"] = "writer / backlog / pin"
        self.reconcile()
        self.row.update(status="completed", conclusion="success")
        self.jobs = []
        self.reconcile()
        self.row.update(status="in_progress", conclusion=None)
        self.reconcile()
        self.assertEqual(len(self.deployments), 1)
        self.assertEqual([s["state"] for s in self.states[1]], ["success", "in_progress"])

    def test_completion_only_creates_terminal_record_for_an_attempt_that_ran(self):
        self.jobs[0].update(status="completed", conclusion="success", runner_id=55)
        for conclusion, expected in [("failure", "failure"), ("timed_out", "error"), ("cancelled", "inactive")]:
            self.attempt += 1
            self.row.update(run_attempt=self.attempt, status="completed", conclusion=conclusion)
            self.jobs[0]["run_attempt"] = self.attempt
            key = self.reconcile()
            self.assertEqual([s["state"] for s in self.states[key]], [expected])
        self.assertEqual(len(self.deployments), 3)

    def test_native_promotion_cannot_hide_the_outcome_of_an_older_activation(self):
        key = self.reconcile()
        self.states[key].insert(0, {"state": "inactive"})
        self.row.update(status="completed", conclusion="success")
        self.reconcile()
        self.reconcile()
        self.assertEqual([s["state"] for s in self.states[key]], ["success", "inactive", "in_progress"])

    def test_cancelled_pending_skips_and_unauthorized_manual_runs_create_no_record(self):
        self.row.update(status="completed", conclusion="cancelled")
        self.jobs[0].update(status="completed", conclusion="cancelled", runner_id=None)
        self.assertIsNone(self.reconcile())
        self.row.update(conclusion="skipped")
        self.assertIsNone(self.reconcile())
        self.row.update(status="in_progress", conclusion=None, event="workflow_dispatch",
                        actor={"login": "loning"}, triggering_actor={"login": "unauthorized"})
        self.assertIsNone(self.reconcile())
        self.assertFalse(self.deployments)

    def test_progress_counts_only_uploaded_layout_assets_once_across_matching_release_parts(self):
        source = self.row["head_sha"]
        tag = f"lean-modules-{source}-report"
        pin_name = f"report-pin-backlog-{self.run}"
        archive = io.BytesIO()
        with zipfile.ZipFile(archive, "w") as bundle:
            bundle.writestr("selection.json", json.dumps({"source": source}))
        layout = json.dumps(dict(schema="report-progress-v1", source=source, groups={
            "a": {"asset": "a", "members": {"A": "key", "B": "key"}},
            "b": {"asset": "b", "members": {"C": "key"}}, "c": {"asset": "c", "members": {"D": "key"}}})).encode()
        stamp = "2026-11-29T20:58:33Z"
        row = dict(state="uploaded", size=12, digest="sha256:" + "f"*64, created_at=stamp)
        metadata = dict(name="report-progress-v1.json", state="uploaded", id=7,
                        digest="sha256:" + hashlib.sha256(layout).hexdigest())
        refs = [dict(ref="refs/tags/" + tag + suffix, object=dict(type="commit", sha=sha))
                for suffix, sha in [("", source), ("-part-2", source), ("-part-3", "b"*40)]]
        beyond = [dict(row, name="a"), dict(row, name="b"), dict(row, name="unknown"), dict(row, name="c", state="starter")]
        self.jobs[0]["name"] = "writer / backlog / progress (17)"
        def get(path, **kwargs):
            if path.endswith("/jobs?per_page=100"):
                return [dict(jobs=self.jobs)]
            if path.startswith(f"actions/runs/{self.run}/artifacts?name={pin_name}"):
                return dict(artifacts=[dict(id=2, workflow_run=dict(id=self.run), name=pin_name, expired=False)])
            if path == "git/matching-refs/tags/" + tag:
                return refs
            if path == "releases/tags/" + tag:
                return dict(tag_name=tag, draft=False, assets=[metadata, dict(row, name="a", created_at="2026-11-29T20:00:00Z")])
            if path == "releases/tags/" + tag + "-part-2":
                return dict(tag_name=tag + "-part-2", draft=False, assets=beyond)
            self.fail(path)
        with patch.object(observer, "api", side_effect=get), patch.object(observer, "download", side_effect=[archive.getvalue(), layout]):
            text, link = observer.progress_snapshot(self.run, self.attempt)
        self.assertEqual(text, f"backlog/progress aaaaaaa | 2/3 early groups | 3/4 modules | last upload {stamp}")
        self.assertTrue(link.endswith("/releases/tag/" + tag))

    def test_split_physical_manifest_reuses_exact_members_and_marks_partial_reads(self):
        source, mathlib = "a"*40, "b"*40
        keys = {"D5.A": "1"*64, "D5.A.Child": "2"*64}
        name = "D5.A.Child"
        payload = json.dumps({name: {}}).encode()
        raw = io.BytesIO()
        fp = hashlib.sha256(json.dumps([["lean-module-shards-v1", "report"], mathlib, [[name, keys[name]]]],
                                      separators=(",", ":")).encode()).hexdigest()
        with gzip.GzipFile(filename=fp, mode="wb", fileobj=raw) as compressed, tarfile.open(fileobj=compressed, mode="w|") as tar:
            member = tarfile.TarInfo("shard-members.json")
            member.size = len(payload)
            tar.addfile(member, io.BytesIO(payload))
        digest = hashlib.sha256(raw.getvalue()).hexdigest()
        row = dict(name="v4-D5.A.Child.tar.gz-report", created_at="2026-11-29T00:00:00Z",
                   digest="sha256:" + digest, browser_download_url="https://github.com/example")
        with tempfile.TemporaryDirectory() as temp, patch.dict(os.environ, {"REPORT_OBSERVER_CACHE": temp}):
            seen = {"D5.A"}
            with patch.object(observer, "urlopen", return_value=io.BytesIO(raw.getvalue())) as get:
                self.assertFalse(observer.count_members(source, mathlib, keys, seen, [row]))
            self.assertEqual(seen, set(keys))
            self.assertEqual(get.call_args.args[0].get_header("Range"), "bytes=0-8388607")
            with patch.object(observer, "urlopen", side_effect=AssertionError("previously counted archive")):
                seen = set()
                self.assertFalse(observer.count_members(source, mathlib, keys, seen, [row]))
                self.assertEqual(seen, {name})
            (Path(temp) / source / digest).unlink()
            with patch.object(observer, "urlopen", return_value=io.BytesIO(raw.getvalue())):
                seen = set()
                self.assertTrue(observer.count_members(source, mathlib, dict(keys, **{name: "3"*64}), seen, [row]))
                self.assertEqual(seen, set())

    def test_observer_reads_latest_bound_unit_counts_from_one_artifact_listing(self):
        source = "c" * 40
        def artifact(batch, source=source, attempt=2):
            return dict(name=f"report-work-current-{attempt}-{batch}-source-{source}"
                        f"-ready-10-cached-{batch}-modules-{batch * 2}-shards-5",
                        created_at=f"time-{batch}", workflow_run=dict(id=123), expired=False)
        with patch.object(observer, "api", return_value={"artifacts": [
                artifact(3), artifact(1), artifact(8, attempt=1), artifact(9, "b" * 40)]}) as api:
            self.assertEqual(observer.observed_units(123, 2, "current", source), ((10, 3, 6, 5), "time-3"))
        api.assert_called_once_with("actions/runs/123/artifacts?per_page=100")

    def test_summary_renders_assignment_time_and_legacy_module_observations(self):
        source = self.row["head_sha"]
        tag = "lean-modules-" + source + "-report"
        stamp = "2026-12-02T09:36:39Z"
        pin = io.BytesIO()
        with zipfile.ZipFile(pin, "w") as archive:
            archive.writestr("selection.json", json.dumps({"source": source}))
        owners = dict(layout_kind="compiler-owners", groups={"D5": {"members": {"D5.A": "key"}}},
                      mathlib="b"*40, mathlib_version="v4")
        pin_name = f"report-pin-current-{self.run}"
        job = dict(self.jobs[0], status="in_progress")
        def get(path, **kwargs):
            if path.endswith("/jobs?per_page=100"):
                return [dict(jobs=self.jobs)]
            if f"artifacts?name={pin_name}" in path:
                return dict(artifacts=[dict(id=2, name=pin_name, workflow_run=dict(id=self.run), expired=False)])
            if path == "git/matching-refs/tags/" + tag:
                return [dict(ref="refs/tags/" + tag, object=dict(type="commit", sha=source))]
            self.fail(path)
        self.enterContext(patch.object(observer, "api", side_effect=get))
        self.enterContext(patch.object(observer, "download", return_value=pin.getvalue()))
        self.enterContext(patch.object(observer, "release_assets", return_value=[]))
        self.enterContext(patch.object(observer, "read_layout", side_effect=lambda _, name, __:
                                     owners if name == "report-compiler-owners-v1.json" else None))
        with tempfile.TemporaryDirectory() as directory:
            summary = Path(directory) / "summary"
            self.enterContext(patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(summary), GITHUB_RUN_ID="321"))
            for stages, stage, snapshot, module, expected in [
                    (["backfill-final-units / backfill"], "backfill-final-units",
                     ((29, 0, 0, 149), stamp), None, "已核验 149 分片"),
                    (["cache-published-reports / backfill"], "cache-published-reports",
                     None, [stamp, "D5.A"], "最近观察到的模块缓存：`D5.A`"),
                    (["cache-published-reports / backfill", "coordinate"], "coordinate", None, None, "CI 缓存已见 0/1")]:
                self.jobs = [dict(job, name="writer / current / " + name) for name in stages]
                with self.subTest(stages=stages, snapshot=snapshot, module=module), \
                        patch.object(observer, "observed_units", return_value=snapshot), \
                        patch.object(observer, "observed_module_cache", return_value=(int(bool(module)), module)) as legacy:
                    summary.write_text("")
                    text, link = observer.progress_snapshot(self.run, self.attempt)
                    self.assertTrue(text.startswith(f"current/{stage} "))
                    self.assertIn(text, summary.read_text())
                    self.assertIn(expected, summary.read_text())
                    self.assertEqual(stamp[11:19] in text, bool(snapshot or module))
                    self.assertTrue(link.endswith("/321#summary"))
                    self.assertEqual(legacy.call_count, int(snapshot is None))

    def test_cache_sample_deduplicates_current_inputs_and_resumes_older_pages(self):
        keys = {"D5.A": "1"*64, "D5.B": "2"*64}
        def entry(key, time):
            return dict(ref="refs/heads/dev", version=observer.CACHE_VERSION, created_at=time,
                        key=observer.CACHE_PREFIX + key + "-" + "a"*64 + "-40-" + "b"*40)
        a = entry(keys["D5.A"], "2026-11-29T20:00:00Z")
        b = entry(keys["D5.B"], "2026-11-29T19:00:00Z")
        pages = []
        def get(path):
            p = int(path.rsplit("=", 1)[1])
            pages.append(p)
            # An entry from a different scope or version cannot advance the array.
            rows = [a, dict(b, ref="refs/pull/1/merge"), dict(b, version="old"),
                    entry("3"*64, "2026-11-29T21:00:00Z")] * 25
            return {"actions_caches": rows if p < 7 else [b]}
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, REPORT_OBSERVER_CACHE=tmp), \
                patch.object(observer, "api", side_effect=get):
            self.assertEqual(observer.observed_module_cache("a"*40, keys), (1, [a["created_at"], "D5.A"]))
            self.assertEqual(pages, [1, 2, 3, 4, 5, 6])
            pages.clear()
            self.assertEqual(observer.observed_module_cache("a"*40, keys), (2, [a["created_at"], "D5.A"]))
            self.assertEqual(pages, [1, 7])

    def test_changed_progress_is_persisted_once_and_completion_wins_over_an_inflight_sample(self):
        snapshot = ("current/progress abcdef0 | 2/3 groups", "https://github.com/example/releases/tag/v1")
        with patch.object(observer, "progress_snapshot", return_value=snapshot):
            for _ in range(2):
                observer.reconcile(self.run, self.attempt, sample=True)
        self.assertEqual(len(self.states[1]), 1)
        self.assertEqual(self.states[1][0]["description"], snapshot[0])
        self.assertEqual(self.states[1][0]["environment_url"], snapshot[1])
        def finish(*args):
            self.row.update(status="completed", conclusion="success")
            return ("3/3 groups", snapshot[1])
        with patch.object(observer, "progress_snapshot", side_effect=finish):
            observer.reconcile(self.run, self.attempt, sample=True)
        self.assertEqual([s["state"] for s in self.states[1]], ["success", "in_progress"])

    def test_long_progress_description_fits_the_deployment_status_and_deduplicates(self):
        detail = "模块进度 " * 35
        summary_url = "https://github.com/example/actions/runs/321#summary"
        with patch.object(observer, "progress_snapshot", return_value=(detail, summary_url)):
            for _ in range(2):
                observer.reconcile(self.run, self.attempt, sample=True)
        status, = self.states[1]
        self.assertEqual(status["description"], detail[:139] + "…")
        self.assertEqual(status["environment_url"], summary_url)

    def test_active_attempts_retries_the_paginated_read(self):
        failure = subprocess.CalledProcessError(1, ["gh", "api"], stderr="gh: Server Error (HTTP 502)\n")
        pages = [{"workflow_runs": [dict(self.row, head_branch="other")]}, {"workflow_runs": [self.row]}]
        with (patch.object(observer, "api", __name__="api", side_effect=[failure, pages]) as api,
              patch("report_coordinator._observation", return_value=["transient", 5]) as observe,
              patch("report_coordinator.time.sleep") as sleep):
            self.assertEqual(list(observer.active_attempts()), [(self.run, self.attempt)])
        path = "actions/workflows/report-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100"
        self.assertEqual(api.call_args_list, [call(path, pages=True)] * 2)
        observe.assert_called_once_with(["read", str(failure), failure.stderr, 0])
        sleep.assert_called_once_with(5)

    def test_limited_status_write_resamples_the_publisher_after_reset(self):
        attempted = []
        failure = subprocess.CalledProcessError(
            1, ["gh", "api"], stderr="gh: API rate limit exceeded for installation. (HTTP 403)\n")

        def limited(path, **options):
            if path.endswith("/statuses"):
                attempted.append(options["body"]["state"])
                if len(attempted) == 1:
                    raise failure
            return self.api(path, **options)

        with (patch.object(observer, "api", side_effect=limited),
              patch("report_coordinator._observation", side_effect=["quota", [51, 120]]) as observe,
              patch.object(subprocess, "check_output", return_value=b'{"remaining":0,"reset":150}') as quota,
              patch("report_coordinator.time.time", return_value=100),
              patch("report_coordinator.time.sleep", side_effect=lambda _: self.row.update(
                  status="completed", conclusion="success")) as sleep):
            self.reconcile()
        self.assertEqual(observe.call_args_list, [
            call(["reconcile", str(failure), failure.stderr, 0]), call(["quota", 60, 0, 150, 100]),
        ])
        quota.assert_called_once_with(["gh", "api", "rate_limit", "--jq", ".resources.core"], timeout=30)
        sleep.assert_called_once_with(51)
        self.assertEqual(attempted, ["in_progress", "success"])
        self.assertEqual([s["state"] for s in self.states[1]], ["success"])

    def test_other_write_failures_propagate_without_replaying(self):
        for reply in ("propagate", ["transient", 5]):
            with self.subTest(reply=reply):
                failure = subprocess.CalledProcessError(
                    1, ["gh", "api"], stderr="gh: upstream API rate limit exceeded (HTTP 502)")
                writes = []

                def reject(path, **options):
                    if path.endswith("/statuses"):
                        writes.append(path)
                        self.assertEqual(len(writes), 1)
                        raise failure
                    return self.api(path, **options)

                with (patch.object(observer, "api", side_effect=reject),
                      patch("report_coordinator._observation", return_value=reply) as observe,
                      patch("report_coordinator.time.sleep") as sleep,
                      self.assertRaises(subprocess.CalledProcessError) as raised):
                    self.reconcile()
                self.assertIs(raised.exception, failure)
                observe.assert_called_once_with(["reconcile", str(failure), failure.stderr, 0])
                self.assertEqual(writes, ["deployments/1/statuses"])
                sleep.assert_not_called()

    def test_authorized_manual_and_schedule_track_the_publisher_attempt_sha(self):
        self.row.update(event="workflow_dispatch", actor={"login": "loning"}, triggering_actor={"login": "loning"})
        self.assertEqual(self.reconcile(), 1)
        self.attempt = 2
        self.row.update(run_attempt=2, event="schedule")
        self.jobs[0].update(run_attempt=2, runner_id=123)
        self.assertEqual(self.reconcile(), 2)
        self.assertTrue(all(d["sha"] == self.row["head_sha"] for d in self.deployments))

    def test_unrelated_repository_workflow_or_branch_is_ignored(self):
        for override in ({"path": ".github/workflows/cache-release-publish.yml"}, {"head_branch": "feature"},
                         {"head_repository": {"full_name": "fork/project"}}, {"event": "pull_request"}):
            with self.subTest(override=override), patch.dict(self.row, override):
                self.assertIsNone(self.reconcile())
        self.assertFalse(self.deployments)


if __name__ == "__main__":
    unittest.main()
