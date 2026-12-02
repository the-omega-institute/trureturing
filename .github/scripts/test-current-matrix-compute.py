import importlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

compute = importlib.import_module("current-matrix-compute")
PLAN = 829
BASE = compute.timestamp("2026-11-29T12:00:00Z")


def step(name, start=None, end=None, result="success", status="completed"):
    def stamp(second):
        return None if second is None else f"2026-11-29T12:00:{second:02}Z"

    return {"name": name, "started_at": stamp(start), "completed_at": stamp(end),
            "status": status, "conclusion": result}


def batch(index, *steps, attempt=1, plan=PLAN, success="success", status="completed"):
    return {"name": f"Current reports {plan} batch {index}", "run_attempt": attempt, "run_id": 75,
            "status": status, "conclusion": success, "steps": list(steps)}


def skipped_judge():
    return step(compute.JUDGE, result="skipped")


class ComputeTests(unittest.TestCase):
    def test_charges_union_excluding_transport_and_queued_time(self):
        jobs = [batch(1, skipped_judge(), step(compute.CHECK, 5, 10)),
                batch(0, step(compute.JUDGE, 0, 3), step("Restore seeds", 4, 7), step(compute.CHECK, 8, 14))]
        self.assertEqual(compute.allowance(jobs, PLAN, 2, 100, BASE + 40, final=True), 86)

    def test_reuses_prior_success_and_charges_failed_attempts_and_copied_rows_once(self):
        earlier = [skipped_judge(), step(compute.CHECK, 1, 3)]
        jobs = [batch(0, *earlier), batch(0, *earlier, attempt=2),
                batch(1, step(compute.JUDGE, 1, 4, "failure"), step(compute.CHECK, result="skipped"), success="failure"),
                batch(1, skipped_judge(), step(compute.CHECK, 11, 14), attempt=2),
                batch(2, skipped_judge(), step(compute.CHECK, 12, 15)),
                batch(1, skipped_judge(), step(compute.CHECK, 20, 39), plan=PLAN + 1, attempt=2)]
        self.assertEqual(compute.allowance(jobs, PLAN, 3, 100, BASE + 40, final=True), 91)
        jobs.append(batch(1, skipped_judge(), step(compute.CHECK, 21, 23, "failure"), success="failure", attempt=3))
        with self.assertRaisesRegex(ValueError, "did not succeed"):
            compute.allowance(jobs, PLAN, 3, 100, BASE + 40, final=True)

    def test_active_work_uses_current_time_and_unstarted_jobs_cost_zero(self):
        jobs = [batch(0, skipped_judge(), step(compute.CHECK, 8, status="in_progress", result=None),
                      success=None, status="in_progress"),
                batch(1, success=None, status="queued")]
        self.assertEqual(compute.allowance(jobs, PLAN, 2, 20, BASE + 12.5), 15.5)
        self.assertEqual(compute.allowance(jobs, PLAN, 2, 3, BASE + 12.5), 0)
        with self.assertRaisesRegex(ValueError, "did not succeed"):
            compute.allowance(jobs, PLAN, 2, 20, BASE + 12.5, final=True)

    def test_rejects_incomplete_or_ambiguous_evidence(self):
        judge, check = skipped_judge(), step(compute.CHECK, 3, 6)
        for jobs, reason in [
                ([batch(0, judge, check, plan=PLAN + 1)], "missing report batch"),
                ([batch(0, judge), batch(0, judge, check)], "duplicate job attempt"),
                ([batch(1, judge, check)], "unexpected batch index"),
                ([batch(0, judge, check, check)], "duplicate compute step"),
                ([batch(0, check)], "missing compute step"),
                ([batch(0, judge, step(compute.CHECK, result="skipped"))], "unsuccessful"),
                ([batch(0, judge, step(compute.CHECK, 12, 9))], "reversed")]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                compute.allowance(jobs, PLAN, 1, 7200, BASE + 10, final=True)

    def test_paged_api_bound_to_run_and_attempt(self):
        env = {"GITHUB_REPOSITORY": "org/repo", "GITHUB_RUN_ID": "75", "GITHUB_RUN_ATTEMPT": "2"}
        a, b = batch(0), batch(1, attempt=2)
        for pages, valid in [([{"total_count": 2, "jobs": [a]}, {"total_count": 2, "jobs": [b]}], True),
                             ([{"total_count": 2, "jobs": [a]}], False),
                             ([{"total_count": 1, "jobs": [dict(a, run_id=76)]}], False),
                             ([{"total_count": 1, "jobs": [dict(a, run_attempt=3)]}], False)]:
            with self.subTest(pages=pages), patch.dict(os.environ, env, clear=True), patch.object(
                    subprocess, "check_output", return_value=json.dumps(pages).encode()) as read:
                if valid:
                    self.assertEqual(compute.github_jobs(), [a, b])
                else:
                    with self.assertRaises(ValueError):
                        compute.github_jobs()
                self.assertIn("repos/org/repo/actions/runs/75/jobs?filter=all&per_page=100", read.call_args.args[0])


class CommandTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.dir = Path(self.temp.name)
        gh = self.dir / "gh"
        gh.write_text('#!/bin/sh\n[ "$GH_TOKEN" = test-read-token ] || exit 1\ncat "$MOCK_JOBS"\n')
        gh.chmod(0o755)
        self.pages = self.dir / "jobs.json"
        self.pages.write_text(json.dumps([{"total_count": 1, "jobs": [
            batch(0, skipped_judge(), step(compute.CHECK, 1, 3))]}]))
        self.env = {**os.environ, "GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "75",
                    "GITHUB_RUN_ATTEMPT": "1", "GITHUB_TOKEN": "test-token", "GH_TOKEN": "test-read-token",
                    "MOCK_JOBS": str(self.pages), "PATH": str(self.dir) + os.pathsep + os.environ["PATH"]}

    def cli(self, mode, remaining, *args):
        return subprocess.run([sys.executable, "-B", compute.__file__, mode, "--plan-id", str(PLAN),
                               "--count", "1", "--remaining", str(remaining), *args],
                              cwd=self.dir, env=self.env, capture_output=True, text=True)

    def test_run_uses_serial_timer_redacts_tokens_and_preserves_exit_status(self):
        probe = ("import os, pathlib, sys; "
                 "assert not ({'GH_TOKEN','GITHUB_TOKEN'} & os.environ.keys()); "
                 "assert os.environ['STRATALINT_CI_COMPUTE_ACTIVE']=='1'; "
                 "assert pathlib.Path(os.environ['STRATALINT_CI_COMPUTE_BUDGET']).is_file(); "
                 "sys.exit(17)")
        result = self.cli("run", 20, "--", sys.executable, "-c", probe)
        self.assertEqual(result.returncode, 17, result.stderr)
        self.assertIn("remaining_seconds=17.000", result.stderr)
        self.assertNotIn("test-read-token", result.stderr)

    def test_timer_stops_an_active_child_at_the_shared_deadline(self):
        result = self.cli("run", 3.25, "--", sys.executable, "-c", "import time; time.sleep(30)")
        self.assertEqual(result.returncode, 124, result.stderr)

    def test_exhaustion_blocks_execution_and_final_resume(self):
        result = self.cli("run", 3, "--", sys.executable, "-c", "raise SystemExit(32)")
        self.assertEqual(result.returncode, 124, result.stderr)
        file = self.dir / "budget"
        result = self.cli("resume", 3, "--budget-file", file)
        self.assertEqual(result.returncode, 124, result.stderr)
        self.assertEqual(float(file.read_text()), 0)

    def test_resume_creates_budget_once(self):
        file = self.dir / "budget"
        self.assertEqual(self.cli("resume", 100, "--budget-file", file).returncode, 0)
        self.assertEqual(float(file.read_text()), 97)
        self.assertNotEqual(self.cli("resume", 7200, "--budget-file", file).returncode, 0)
        self.assertEqual(float(file.read_text()), 97)


if __name__ == "__main__":
    unittest.main()
