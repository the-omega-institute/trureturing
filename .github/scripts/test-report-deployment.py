"""Report publisher activation, completion and replay against a recording GitHub API."""

from importlib import import_module
import hashlib
import io
import json
import zipfile
import os
import unittest
from unittest.mock import patch

observer = import_module("report-deployment")


class DeploymentTests(unittest.TestCase):
    def setUp(self):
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

    def test_pin_queued_is_visible_and_callbacks_never_duplicate_or_regress(self):
        self.assertEqual(self.reconcile(), 1)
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
        self.jobs[0]["name"] = "backlog / progress (17)"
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
