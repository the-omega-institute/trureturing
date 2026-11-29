"""Exercise report source handoff, exact retry ownership, and promotion boundaries."""

import importlib.util
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch


spec = importlib.util.spec_from_file_location(
    "pin", Path(__file__).resolve().parents[1] / "actions/lean-cache-shards/pin-source.py")
pin = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pin)


class ReportScheduleTest(unittest.TestCase):
    def setUp(self):
        self.old, self.live = "a" * 40, "b" * 40
        self.repo = "owner/project"
        directory = self.enterContext(tempfile.TemporaryDirectory())
        self.enterContext(patch.dict(os.environ, {
            "RUNNER_TEMP": directory, "GITHUB_REPOSITORY": self.repo, "GITHUB_RUN_ID": "88",
            "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "workflow_run",
            "GITHUB_OUTPUT": str(Path(directory) / "outputs"), "GITHUB_REF": "refs/heads/dev",
            "GITHUB_REF_PROTECTED": "true",
            "GITHUB_WORKFLOW_REF": self.repo + "/.github/workflows/report-release-publish.yml@refs/heads/dev",
        }))
        self.backlog = Mock()
        self.enterContext(patch.object(pin, "backlog_module", return_value=self.backlog))
        self.enterContext(patch.object(pin, "require_first_parent"))
        self.enterContext(patch.object(pin, "marker_source", return_value=None))
        self.outputs = self.enterContext(patch.object(pin, "outputs"))

    def run_row(self, attempt, **changes):
        row = dict(id=42, run_attempt=attempt, status="completed", conclusion="failure",
                   head_branch="dev", path=".github/workflows/cache-release-publish.yml", event="push",
                   repository={"full_name": self.repo}, head_repository={"full_name": self.repo})
        return dict(row, **changes)

    def test_verified_old_source_precedes_a_new_active_lookup_on_the_same_wake(self):
        self.backlog.select_backlog.return_value = dict(source=self.old, pending_source="", parent_run="")
        self.backlog.publication_status.return_value = "published"
        pin.pin_report_phase("backlog")
        self.outputs.assert_called_with(source=self.old, upload="true")
        self.backlog.active_compiler_runs.assert_not_called()
        pin.require_publication("report", self.old)
        self.backlog.active_compiler_runs.return_value = [self.run_row(2, status="in_progress", conclusion=None)]
        with patch.object(pin, "parent_source", return_value=self.live) as source, \
                patch.object(pin, "recover_compiler", return_value=(2, True)) as recover:
            pin.pin_report_phase("current")
        source.assert_called_once_with(42, 2)
        recover.assert_called_once_with(self.live, 42, self.backlog)
        self.outputs.assert_called_with(source=self.live, upload="true")

    def test_pending_old_source_without_compiler_never_completes_the_phase(self):
        self.backlog.select_backlog.return_value = dict(source="", pending_source=self.old, parent_run="")
        self.backlog.publication_status.return_value = "missing"
        with self.assertRaisesRegex(ValueError, "recoverable parent"):
            pin.pin_report_phase("backlog")
        self.outputs.assert_not_called()

    def test_exact_failed_run_is_retried_once_and_returns_new_active_attempt(self):
        self.backlog.recorded_parent_source.return_value = self.old
        active = self.run_row(3, status="queued", conclusion=None)
        with patch.object(pin, "api", side_effect=[self.run_row(2), active, active]), \
                patch.object(pin.subprocess, "run") as restart:
            self.assertEqual(pin.recover_compiler(self.old, 42, self.backlog), (3, True))
        restart.assert_called_once_with(
            ["gh", "api", "--method", "POST", "repos/owner/project/actions/runs/42/rerun-failed-jobs"], timeout=120)

    def test_a_different_run_pin_or_unauthorized_publisher_cannot_trigger_recovery(self):
        with patch.object(pin.subprocess, "run") as restart, patch.object(pin, "api", return_value=self.run_row(1)):
            self.backlog.recorded_parent_source.return_value = self.live
            with self.assertRaisesRegex(ValueError, "did not pin"):
                pin.recover_compiler(self.old, 42, self.backlog)
            self.backlog.recorded_parent_source.return_value = self.old
            with patch.dict(os.environ, {"GITHUB_REF_PROTECTED": "false"}):
                with self.assertRaisesRegex(ValueError, "protected report publisher"):
                    pin.recover_compiler(self.old, 42, self.backlog)
            restart.assert_not_called()

    def test_staged_index_cannot_open_next_phase_or_complete_publication_gate(self):
        self.backlog.publication_status.return_value = "staged"
        with self.assertRaisesRegex(ValueError, "staged"):
            pin.require_publication("report", self.old)
        with self.assertRaisesRegex(ValueError, "staged"):
            pin.require_compiler_release(self.old, None)
        self.outputs.assert_not_called()

    def test_accepted_compiler_parent_has_the_exact_repository_workflow_attempt_and_dispatch_owner(self):
        row = self.run_row(2, status="in_progress", conclusion=None)
        manual = dict(row, event="workflow_dispatch", actor=dict(login="loning"), triggering_actor=dict(login="loning"))
        with patch.object(pin, "api", return_value=manual):
            self.assertFalse(pin.parent_finished(42, 2))
        for changes in (dict(run_attempt=3), dict(head_repository=dict(full_name="fork/project")),
                        dict(head_branch="feature"), dict(path="another-workflow.yml"),
                        dict(triggering_actor=dict(login="someone")), dict(event="pull_request")):
            with self.subTest(changes=changes), patch.object(pin, "api", return_value=dict(manual, **changes)):
                with self.assertRaisesRegex(ValueError, "identity or attempt"):
                    pin.parent_finished(42, 2)

    def test_compiler_plan_artifact_must_be_created_by_the_effective_plan_job(self):
        job = dict(name="publish / plan", conclusion="success", run_id=42, run_attempt=1,
                   started_at="2026-01-01T10:00:00Z", completed_at="2026-01-01T10:05:00Z")
        coordinate = dict(name="publish / coordinate", run_id=42, run_attempt=2, status="in_progress")
        artifact = dict(name="module-plan-42", id=123, expired=False, created_at="2026-01-01T10:04:00Z",
                        digest="sha256:" + "a" * 64)
        with patch.object(pin, "parent_finished", return_value=False), \
                patch.object(pin, "api", return_value=[dict(jobs=[job, coordinate])]), \
                patch.object(pin, "run_artifacts", return_value=[artifact]):
            pin.wait_compiler_plan(42, 2)
            self.outputs.assert_called_with(artifact_id=123)
            self.outputs.reset_mock()
            artifact["created_at"] = "2026-01-01T10:06:00Z"
            with self.assertRaisesRegex(ValueError, "effective plan job"):
                pin.wait_compiler_plan(42, 2)
            self.outputs.assert_not_called()


if __name__ == "__main__":
    unittest.main()
