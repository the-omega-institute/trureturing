"""Report publisher activation, completion and replay against a recording GitHub API."""

from importlib import import_module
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
