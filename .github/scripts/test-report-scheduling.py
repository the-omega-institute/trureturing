"""Exercise report source handoff, exact retry ownership, and promotion boundaries."""

import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import textwrap
import tempfile
import unittest
from unittest.mock import Mock, call, patch
import zipfile


import report_schedule as schedule


class ReportScheduleTest(unittest.TestCase):
    def test_archive_free_report_loads_readers_from_the_pinned_package(self):
        scripts = Path(__file__).resolve().parent
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            host = root / "tools/scripts/worktree"
            pinned = root / "runtime/tools/scripts/worktree"
            for readers, name in ((host, "host"), (pinned, "pinned")):
                readers.mkdir(parents=True)
                (readers / "lean_artifact_inventory.py").write_text(f"raise SystemExit({name!r})\n")
            for script in ("report_progress.py", "restore_report_progress.py"):
                for binary, expected in (("", "host"), ("/publisher", "pinned")):
                    with self.subTest(script=script, binary=binary):
                        env = dict(os.environ, GITHUB_WORKSPACE=str(root), PYTHONPATH=str(pinned),
                                   TRURETURING_REPORT_TARGETS=binary, STRATALINT_LEAN_PRODUCER_DLL="")
                        entry = scripts / script
                        if script == "restore_report_progress.py":
                            entry = root / ".github/scripts" / script
                            entry.parent.mkdir(parents=True, exist_ok=True)
                            entry.write_bytes((scripts / script).read_bytes())
                        result = subprocess.run([sys.executable, "-B", str(entry)], cwd=root,
                                                env=env, capture_output=True, text=True)
                        self.assertEqual(result.returncode, 1)
                        self.assertEqual(result.stderr.strip(), expected)

    def test_protected_report_jobs_use_source_report_readers(self):
        github = Path(__file__).resolve().parents[1]
        for job, owner in (("report-source", "report-workflow"), ("report-backfill", "build/report-workflow"),
                           ("generation-compile", "report-workflow")):
            workflow = (github / f"workflows/ci-lean-{job}.yml").read_text()
            self.assertIn(f"uses: ./{owner}/.github/actions/lean-report-cache/readers", workflow)
            self.assertIn("/Meta/source-tool-route/mise.toml", workflow)
            self.assertIn("PYTHONPATH: ${{ steps.report_readers.outputs.readers }}", workflow)
            if job == "generation-compile":
                self.assertLess(workflow.index("id: report_readers"), workflow.index("lake -d tools/lean-inspector-reg"))
                transport = workflow.split("install-release-tools.sh --transport-only", 1)[0].split("      - ")[-1]
                self.assertIn("hashFiles('Meta/tools-release.json') != ''", transport)
                self.assertIn("hashFiles('report-workflow/Meta/tools-release.json') != ''", transport)
        action = github / "actions/lean-report-cache/readers/action.yml"
        command = textwrap.dedent(action.read_text().split("      run: |\n", 1)[1])
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            scripts = root / "report-workflow/.github/scripts"
            scripts.mkdir(parents=True)
            action_path = scripts.parent / "actions/lean-report-cache/readers"
            action_path.mkdir(parents=True)
            (action_path / "worker-profile.sh").write_bytes((action.parent / "worker-profile.sh").read_bytes())
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.org",
                            "-c", "commit.gpgsign=false", "commit", "--allow-empty", "-qm", "source"],
                           cwd=root, check=True)
            (scripts / "install-report-tools.sh").write_text('echo "source$*" >> calls\n')
            (scripts / "install-release-tools.sh").write_text('echo "transport$*" >> calls\n')
            profile = root / "Meta"
            profile.mkdir()
            publisher = root / "report-workflow/Meta"
            publisher.mkdir()
            worker = root / "reader"
            worker.write_text('#!/bin/bash\n[[ "$*" == "--host-root $PWD report-worker prepare" ]] || exit 2\n'
                              'echo "$PWD/readers"\n')
            worker.chmod(0o700)
            (root / "readers").mkdir()
            module = root / "readers/lean_module_remote.py"
            shim = """
            mise() {
              case "$3" in
                install) echo "install $4" >> calls ;;
                exec) echo "$ROUTE" ;;
                which) echo "$PWD/reader" ;;
                *) return 2 ;;
              esac
            }
            """
            for archived, old_controller, route, expected in [
                (True, True, "", ["source", "transport--transport-only"]),
                (True, False, "", ["source--source-only"]),
                (False, True, "route=pinned", ["install http:chrono-ci",
                                               "install http:trureturing-compiled-judge-runtime"]),
                (False, False, "route=pinned", ["install http:chrono-ci",
                                                "install http:trureturing-compiled-judge-runtime"]),
                (False, False, "route=historical", ["install http:chrono-ci"]),
            ]:
                with self.subTest(archived=archived, old_controller=old_controller, route=route):
                    for directory, present in ((profile, archived), (publisher, old_controller)):
                        pin = directory / "tools-release.json"
                        if present:
                            pin.touch()
                        else:
                            pin.unlink(missing_ok=True)
                    calls = root / "calls"
                    output = root / "output"
                    calls.unlink(missing_ok=True)
                    output.write_text("")
                    module.touch()
                    env = dict(os.environ, GITHUB_WORKSPACE=str(root), WORKFLOW_SHA="a" * 40,
                               GITHUB_ACTION_PATH=str(action_path),
                               GITHUB_OUTPUT=str(output), ROUTE=route)
                    args = ["bash", "-c", textwrap.dedent(shim) + command]
                    result = subprocess.run(args, cwd=root, env=env, capture_output=True)
                    self.assertEqual(result.returncode == 0, route != "route=historical", result.stderr)
                    self.assertEqual(calls.read_text().splitlines(), expected)
                    expected_outputs = f"readers={root}/readers\nruntime={worker}\n" if route == "route=pinned" else ""
                    self.assertEqual(output.read_text(), expected_outputs)
                    if route == "route=pinned":
                        module.unlink()
                        output.write_text("")
                        failed = subprocess.run(args, cwd=root, env=env)
                        self.assertNotEqual(failed.returncode, 0)
                        self.assertEqual(output.read_text(), "")

    def test_report_worker_recovery_requires_the_exact_source_and_profile(self):
        readers = Path(__file__).resolve().parents[1] / "actions/lean-report-cache/readers"
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            # Supply only the historical Git observations. Hash the recovery
            # profile with the real Git executable.
            git = root / "git"
            git.write_text("""#!/bin/bash
case "$1" in
  -C) echo "$SOURCE" ;;
  hash-object)
    if [[ "$3" == "$GITHUB_WORKSPACE/Meta/report-worker-managed-lean/mise.toml" ]]; then
      echo "$ORIGINAL"
    else
      PATH="$ORIGINAL_PATH" exec git "$@"
    fi ;;
  *) exit 2 ;;
esac
""")
            git.chmod(0o700)
            old = "a9d6bef9fa3cf47f592c12179f47a9031c69ba49"
            later = "deb2207c31c5a59b7457834eb67af988b9e44f86"
            for source, original in [
                ("0789dc8bdf4c07116fd619143fea58a8ec733020", old),
                ("f218090938d8d4e77e1adbdf837dae566f4b3803", later),
                ("c215b156ba1ea1f317e274d8b66ac956c9b28d2a", later),
            ]:
                for observed in [old, later, ""]:
                    env = dict(os.environ, PATH=f"{root}:{os.environ['PATH']}", ORIGINAL_PATH=os.environ["PATH"],
                               SOURCE=source, ORIGINAL=observed, GITHUB_WORKSPACE=str(root))
                    result = subprocess.run(["bash", readers / "worker-profile.sh"], env=env,
                                            capture_output=True, text=True)
                    self.assertEqual(result.returncode == 0, observed == original, result.stderr)
                    expected = f"{readers}/recovery-757\n" if original == observed else ""
                    self.assertEqual(result.stdout, expected)

    def test_report_worker_retries_gateway_errors_before_building_facets(self):
        workflow = Path(__file__).resolve().parents[1] / "workflows/report-release-publish.yml"
        step = workflow.read_text().split("      - name: Prepare pinned Omega package facets", 1)[1]
        command = textwrap.dedent(step.split("        run: |\n", 1)[1].split("      - name:", 1)[0])
        cases = [
            ("E_DISTRIBUTION: download failed: HTTP 502 (exit status: 22)", 1, 0, 2),
            ("E_DISTRIBUTION: download failed: HTTP 504", 3, 22, 3),
            ("E_DISTRIBUTION: digest mismatch", 1, 22, 1),
        ]
        for error, failures, status, attempts in cases:
            with self.subTest(error=error), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                setup = """
                trureturing-omega-release() {
                  test "$1" = --install-only || return 2
                  echo attempt >> calls
                  if (( $(wc -l < calls) <= FAILURES )); then echo "$ERROR" >&2; return 22; fi
                }
                sleep() { :; }
                lake() { touch built; }
                """
                result = subprocess.run(["bash", "-e", "-c", textwrap.dedent(setup) + command],
                                        cwd=root, capture_output=True,
                                        env=dict(os.environ, ERROR=error, FAILURES=str(failures)))
                self.assertEqual(result.returncode, status)
                self.assertEqual(len((root / "calls").read_text().splitlines()), attempts)
                self.assertEqual((root / "built").exists(), status == 0)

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
        self.enterContext(patch.object(schedule, "backlog", self.backlog))
        self.enterContext(patch.object(schedule, "require_first_parent"))
        self.outputs = self.enterContext(patch.object(schedule, "outputs"))

    def run_row(self, attempt, **changes):
        row = dict(id=42, run_attempt=attempt, status="completed", conclusion="failure",
                   head_branch="dev", path=".github/workflows/cache-release-publish.yml", event="push",
                   repository={"full_name": self.repo}, head_repository={"full_name": self.repo})
        return dict(row, **changes)

    def test_verified_old_source_precedes_a_new_active_lookup_on_the_same_wake(self):
        self.backlog.select_backlog.return_value = dict(source=self.old, pending_source="", parent_run="")
        self.backlog.publication_status.side_effect = lambda kind, source: (
            "staged" if kind == "report" and source == self.live else "published")
        schedule.pin_report_phase("backlog")
        self.outputs.assert_called_with(source=self.old, upload="true")
        self.backlog.active_compiler_runs.assert_not_called()
        schedule.require_publication("report", self.old)
        self.backlog.active_compiler_runs.return_value = [self.run_row(2, status="in_progress", conclusion=None)]
        self.backlog.compiler_writer_started.return_value = True
        self.backlog.matching_parent.return_value = self.backlog.active_compiler_runs.return_value[0]
        with patch.object(schedule, "parent_source", return_value=self.live) as source:
            schedule.pin_report_phase("current")
        source.assert_called_once_with(42, 2)
        self.backlog.matching_parent.assert_called_once_with(self.live, 42)
        self.outputs.assert_called_with(source=self.live, upload="true")

    def test_explicit_published_backfill_uses_only_its_pinned_source(self):
        self.enterContext(patch.dict(os.environ, REPORT_BACKFILL_SOURCE=self.old))
        self.backlog.publication_status.return_value = "published"
        with patch.object(schedule, "select_report") as select:
            schedule.pin_report_phase("backlog")
            select.assert_not_called()
        self.outputs.assert_has_calls([call(already_published="true", cache_source=self.old),
                                       call(source=self.old, upload="true")])
        self.backlog.publication_status.assert_has_calls([call("compiler", self.old), call("report", self.old)])
        self.assertEqual(json.loads(Path(os.environ["RUNNER_TEMP"], "pin/selection.json").read_text()),
                         {"source": self.old, "parent_run": None})
        for missing in ("compiler", "report"):
            self.outputs.reset_mock()
            self.backlog.publication_status.side_effect = lambda kind, source: "staged" if kind == missing else "published"
            with self.assertRaisesRegex(ValueError, "exact " + missing):
                schedule.pin_report_phase("backlog")
            self.outputs.assert_not_called()

    def test_pending_old_source_without_compiler_pins_work_for_the_waiter(self):
        self.backlog.select_backlog.return_value = dict(source="", pending_source=self.old, parent_run="")
        self.backlog.publication_status.return_value = "missing"
        schedule.pin_report_phase("backlog")
        self.outputs.assert_has_calls([call(cache_source=self.old, parent_active="false"),
                                       call(source=self.old, upload="true")])
        self.assertEqual(Path(os.environ["RUNNER_TEMP"], "pin", "selection.json").read_text(),
                         json.dumps(dict(source=self.old, parent_run=None)) + "\n")

    def test_failed_compiler_keeps_source_and_attempt_for_the_waiter(self):
        self.backlog.select_backlog.return_value = dict(source="", pending_source=self.old, parent_run=42)
        self.backlog.matching_parent.return_value = self.run_row(2)
        self.backlog.publication_status.return_value = "staged"
        schedule.pin_report_phase("backlog")
        self.outputs.assert_has_calls([call(cache_source=self.old, parent_active="false", parent_run=42, parent_attempt=2),
                                       call(source=self.old, upload="true")])
        self.backlog.active_compiler_runs.assert_not_called()
        self.backlog.publication_status.return_value = "published"
        schedule.pin_report_phase("backlog")
        self.outputs.assert_called_with(source=self.old, upload="true")

    def test_retry_preserves_a_successful_pin_under_the_writer(self):
        with (patch.dict(os.environ, GITHUB_RUN_ATTEMPT="2"),
              patch.object(schedule, "run_artifacts", return_value=[]),
              patch.object(schedule.pin, "api", return_value=[{"jobs": [{"name": "writer / current / pin",
                                                                         "conclusion": "success"}]}]),
              self.assertRaisesRegex(ValueError, "lost its source pin")):
            schedule.pin_report_phase("current")

    def test_automatic_and_manual_wakes_enter_the_same_exclusive_report_job(self):
        workflows = Path(__file__).resolve().parents[1] / "workflows"
        entry = (workflows / "report-release-publish.yml").read_text()
        source = (workflows / "ci-lean-report-source.yml").read_text()
        writer = (workflows / "ci-lean-report-writer.yml").read_text()
        concurrency, jobs = entry.split("concurrency:", 1)[1].split("jobs:", 1)
        for trigger in ("workflow_run", "schedule", "workflow_dispatch"):
            self.assertIn(f"github.event_name == '{trigger}'", concurrency)
            self.assertIn(f"github.event_name == '{trigger}'", jobs)
        self.assertIn("github.run_attempt == 1 && !inputs.source && 'lean-report-generation-intake-v1'", concurrency)
        self.assertIn("format('lean-report-request-{0}-{1}', github.run_id, github.run_attempt)", concurrency)
        self.assertIn("queue: single", concurrency)
        self.assertNotIn("lean-report-generation-publisher-v1", concurrency)
        self.assertEqual(jobs.count("group: lean-report-generation-publisher-v1"), 1)
        self.assertIn("group: lean-report-generation-publisher-v1\n      cancel-in-progress: false\n      queue: max", jobs)
        self.assertIn("uses: ./.github/workflows/ci-lean-report-writer.yml", jobs)
        self.assertNotIn("concurrency:", writer)
        self.assertIn("cancel-in-progress: false", concurrency)
        self.assertIn("backfill_source: ${{ inputs.source || '' }}", jobs)
        self.assertIn("if: ${{ !inputs.backfill_source }}", writer)
        parent, worker = jobs.split("\n  worker:", 1)
        self.assertEqual(parent.count("actions: write"), 1)
        self.assertNotIn("actions: write", worker)
        self.assertIn("actions: read", worker)
        self.assertIn("github.actor == 'github-actions[bot]' && github.triggering_actor == 'github-actions[bot]'", worker)
        self.assertIn("!inputs.owner_run", parent)
        self.assertIn("lean-report-worker-{0}-{1}-{2}-{3}-{4}", concurrency)
        self.assertIn("Report worker {0}/{1} {2}/{3}/{4}", entry)
        self.assertEqual(source.count("actions: write"), 1)
        self.assertIn("operation: coordinate", source)
        self.assertNotIn("  progress:\n", source)
        self.assertNotIn("strategy:", source)
        self.assertNotIn("steps.compiler_plan", source)
        self.assertNotIn("needs.pin.outputs.parent_active", source)
        self.assertLess(worker.index("report_coordinator.py verify"), worker.index("ref: ${{ inputs.source }}"))
        verifier, source_checkout = worker.split("- name: Check out the verified report source", 1)
        self.assertIn("path: report-verifier\n", verifier)
        self.assertIn("working-directory: report-verifier\n", verifier)
        source_checkout = source_checkout.split("- name:", 1)[0]
        self.assertNotIn("path:", source_checkout)
        self.assertNotIn("sparse-checkout", source_checkout)
        self.assertIn("ref: ${{ steps.owner.outputs.workflow_sha }}", worker)
        self.assertIn("run-id: ${{ inputs.owner_run }}", worker)
        self.assertIn("artifact-ids: ${{ inputs.artifact }}", worker)
        self.assertIn("digest-mismatch: error", worker)
        self.assertIn("needs: backlog", writer)
        self.assertEqual(writer.count("uses: ./.github/workflows/ci-lean-report-source.yml"), 2)

    def test_child_plan_must_agree_with_verified_source_attempt_and_nonempty_lane(self):
        workflow = Path(__file__).resolve().parents[1] / "workflows/report-release-publish.yml"
        block = workflow.read_text().split("      - name: Check assignment source, compiler attempt and lane\n", 1)[1]
        command = textwrap.dedent(block.split("        run: |\n", 1)[1].split("      - ", 1)[0])
        source = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        plan = dict(layout={"source": source}, parent={"run": 57, "attempt": 2},
                    lanes=[{"modules": ["D5.Ready"], "owners": []}, {"modules": [], "owners": ["Alpha"]}])
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp) / "report-progress"
            directory.mkdir()
            compiler = dict(kind="compiler", source=source, compiler_dag={})
            (directory / "module-plan.json").write_text(json.dumps(compiler))
            env = dict(os.environ, RUNNER_TEMP=temp, SOURCE=source, COMPILER_RUN="57", COMPILER_ATTEMPT="2")
            cases = [(plan, "0", True), (plan, "1", True), (plan, "2", False),
                     (dict(plan, layout={"source": "a" * 40}), "0", False),
                     (dict(plan, parent={"run": 57, "attempt": 1}), "0", False),
                     (dict(plan, lanes=[{"modules": [], "owners": []}]), "0", False)]
            for item, lane, valid in cases:
                with self.subTest(plan=item, lane=lane):
                    (directory / "report-plan.json").write_text(json.dumps(item))
                    result = subprocess.run(["bash", "-c", command], env=dict(env, LANE=lane))
                    self.assertEqual(result.returncode == 0, valid)

    def test_staged_index_cannot_open_next_phase_or_complete_publication_gate(self):
        self.backlog.publication_status.return_value = "staged"
        with self.assertRaisesRegex(ValueError, "staged"):
            schedule.require_publication("report", self.old)
        with patch.object(schedule.time, "sleep", side_effect=TimeoutError), self.assertRaises(TimeoutError):
            schedule.require_compiler_release(self.old, None)
        self.outputs.assert_not_called()

    def test_exact_publication_from_later_attempt_satisfies_carried_report_pin(self):
        self.backlog.publication_status.return_value = "published"
        with patch.object(schedule, "parent_finished") as parent:
            schedule.require_compiler_release(self.old, (42, 1))
        parent.assert_not_called()
        self.backlog.publication_status.assert_called_once_with("compiler", self.old)
        self.outputs.assert_called_once_with(ready="true")

    def test_changed_attempt_waits_through_pause_until_same_source_publication(self):
        self.backlog.publication_status.side_effect = ["missing", "missing", "staged", "published"]
        with patch.object(schedule.time, "sleep", side_effect=lambda _: self.outputs.assert_not_called()) as sleep:
            schedule.require_compiler_release(self.old, (42, 1))
        self.assertEqual(sleep.call_count, 3)
        self.assertEqual(self.backlog.publication_status.call_args_list, [call("compiler", self.old)] * 4)
        self.outputs.assert_called_once_with(ready="true")

    def test_accepted_compiler_parent_has_the_exact_repository_workflow_attempt_and_dispatch_owner(self):
        row = self.run_row(2, status="in_progress", conclusion=None)
        manual = dict(row, event="workflow_dispatch", actor=dict(login="loning"), triggering_actor=dict(login="loning"))
        with patch.object(schedule.pin, "api", return_value=manual):
            self.assertFalse(schedule.parent_finished(42, 2))
        for changes in (dict(run_attempt=3), dict(head_repository=dict(full_name="fork/project")),
                        dict(head_branch="feature"), dict(path="another-workflow.yml"),
                        dict(triggering_actor=dict(login="someone")), dict(event="pull_request")):
            with self.subTest(changes=changes), patch.object(schedule.pin, "api", return_value=dict(manual, **changes)):
                with self.assertRaisesRegex(ValueError, "identity or attempt"):
                    schedule.parent_finished(42, 2)

    def test_protected_session_and_plan_lifetime(self):
        import report_backlog as backlog
        runtime = os.environ.get("TRURETURING_REPORT_SESSION")
        if not runtime:
            profile = Path(__file__).resolve().parents[2] / "Meta/report-publisher-facts"
            env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
                       MISE_CEILING_PATHS=str(profile.parent), MISE_TRUSTED_CONFIG_PATHS=str(profile))
            tool = "trureturing-compiled-judge-runtime"
            runtime = subprocess.check_output(["mise", "-q", "-C", profile, "exec", "http:" + tool,
                                               "--", "/usr/bin/which", tool], env=env, text=True).strip()
        self.enterContext(patch.dict(os.environ, TRURETURING_REPORT_SESSION=runtime, TRURETURING_REPORT_PLAN=runtime,
                                     TRURETURING_REPORT_PHASE=runtime))
        self.assertEqual(backlog.phase_query("backlog", [[self.live, self.old], [self.live, self.old], None]),
                         [self.old, self.live])
        self.assertEqual(backlog.phase_query("pending", ["missing", [42, 2], [42, 1, "waiting", None]]), "stale")
        self.backlog.active_compiler_runs.return_value = [self.run_row(2, id=43), self.run_row(1)]
        self.backlog.compiler_writer_started.return_value = False
        self.backlog.recorded_parent_source.return_value = self.live
        with patch.object(schedule, "current_attempt", return_value=True):
            self.assertEqual(schedule.select_report("current"), (self.live, 42))
        self.backlog.recorded_parent_source.assert_called_once_with(42)
        self.backlog.compiler_writer_started.assert_called_once_with(self.run_row(2, id=43))
        row = self.run_row(2, status="in_progress", conclusion=None)
        self.assertEqual(backlog.session_state(42, 2, row), "active")
        self.assertEqual(backlog.session_state(42, 1, row), "changed")
        self.assertEqual(backlog.session_state(42, 2, dict(row, conclusion="failure")), "ended")
        job = dict(name="writer / publish / plan", run_id=42, run_attempt=2, runner_id=8,
                   conclusion="success", started_at="2026-01-01T10:00:00Z", completed_at="2026-01-01T10:05:00Z")
        artifact = dict(id=33, name="module-plan-42", digest="sha256:" + "f" * 64,
                        expired=False, created_at="2026-01-01T11:05:00+01:00")
        with (patch.object(schedule.pin, "api", return_value=[dict(jobs=[job])]),
              patch.object(schedule, "run_artifacts", return_value=[artifact])):
            self.assertTrue(backlog.compiler_writer_started(row))
            self.assertFalse(backlog.compiler_writer_started(dict(row, run_attempt=3)))
            self.assertEqual(schedule.effective_plan_artifact(42, 2),
                             dict(run=42, attempt=2, artifact_id=33, digest=artifact["digest"]))
            for change in [dict(expired=True), dict(created_at="2026-01-01T10:05:00.000001Z")]:
                with patch.dict(artifact, change), self.assertRaisesRegex(ValueError, "effective plan job"):
                    schedule.effective_plan_artifact(42, 2)

    def test_compiler_plan_artifact_must_be_created_by_the_effective_plan_job(self):
        job = dict(name="publish / plan", conclusion="success", run_id=42, run_attempt=1,
                   started_at="2026-01-01T10:00:00Z", completed_at="2026-01-01T10:05:00Z")
        coordinate = dict(name="publish / coordinate", run_id=42, run_attempt=2, status="in_progress")
        artifact = dict(name="module-plan-42", id=123, expired=False, created_at="2026-01-01T10:04:00Z",
                        digest="sha256:" + "a" * 64)
        with patch.object(schedule, "parent_finished", return_value=False), \
                patch.object(schedule.pin, "api", return_value=[dict(jobs=[job, coordinate])]), \
                patch.object(schedule, "run_artifacts", return_value=[artifact]):
            schedule.wait_compiler_plan(42, 2)
            self.outputs.assert_called_with(artifact_id=123)
            self.outputs.reset_mock()
            artifact["created_at"] = "2026-01-01T10:06:00Z"
            with self.assertRaisesRegex(ValueError, "effective plan job"):
                schedule.wait_compiler_plan(42, 2)
            self.outputs.assert_not_called()

    def test_publisher_selects_one_job_before_requesting_the_compiler_artifact(self):
        plan = dict(name="publish / plan", conclusion="success", run_id=42, run_attempt=2,
                    started_at="2026-01-01T10:00:00Z", completed_at="2026-01-01T10:05:00Z")
        reader = Mock()
        with (patch.dict(os.environ, TRURETURING_REPORT_PLAN="/pinned/report",
                         TRURETURING_REPORT_SESSION="/pinned/report"),
              patch.object(schedule, "_archive_checks", reader._archive_checks),
              patch.object(schedule.pin, "api", return_value=[dict(jobs=[plan])]),
              patch.object(schedule, "run_artifacts", return_value=[]) as artifacts):
            query = reader._archive_checks.return_value
            for invalid in (None, True, -1, 1, "ambiguous", "invalid"):
                query.return_value = invalid
                with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                    schedule.effective_plan_artifact(42, 2)
            query.return_value = "wait"
            self.assertIsNone(schedule.effective_plan_artifact(42, 2))
            artifacts.assert_not_called()
            query.side_effect = [0, "wait"]
            self.assertIsNone(schedule.effective_plan_artifact(42, 2))
            artifacts.assert_called_once_with(42)
            query.assert_any_call("report-plan-job", [42, 2, False, [["publish / plan", 42, 2, "success", None]]])
            self.assertEqual(query.call_args.args[0], "report-plan-artifact")

    def test_gateway_fallback_keeps_the_effective_plan_across_attempts(self):
        plan = dict(name="publish / plan", conclusion="success", run_id=42, run_attempt=1,
                    started_at="2026-01-01T10:00:00Z", completed_at="2026-01-01T10:05:00Z")
        coordinator = dict(name="publish / coordinate", run_id=42, run_attempt=2, status="in_progress")
        artifact = dict(name="module-plan-42", id=123, expired=False, created_at="2026-01-01T10:04:00Z",
                        digest="sha256:" + "a" * 64)
        history = [dict(jobs=[plan, dict(coordinator, run_attempt=1)]), dict(jobs=[coordinator])]

        def list_jobs(path, *, pages):
            self.assertTrue(pages)
            if path == "actions/runs/42/jobs?filter=latest&per_page=100":
                raise RuntimeError("gh: Server Error (HTTP 502)")
            self.assertEqual(path, "actions/runs/42/jobs?filter=all&per_page=20")
            return history

        with (patch.object(schedule.pin, "api", side_effect=list_jobs),
              patch.object(schedule, "run_artifacts", return_value=[artifact])):
            self.assertEqual(schedule.effective_plan_artifact(42, 2)["artifact_id"], 123)
            history[1]["jobs"].append(dict(plan, run_attempt=2, conclusion="failure"))
            self.assertIsNone(schedule.effective_plan_artifact(42, 2))
            history[1]["jobs"].append(dict(plan, run_attempt=2))
            with self.assertRaisesRegex(ValueError, "single effective compiler plan"):
                schedule.effective_plan_artifact(42, 2)
            history[1]["jobs"] = [dict(plan, run_attempt=3)]
            with self.assertRaisesRegex(ValueError, "later attempt"):
                schedule.effective_plan_artifact(42, 2)

    def test_waiter_looks_up_resumed_or_replacement_run_by_pinned_source(self):
        with self.assertRaisesRegex(ValueError, "invalid report source"):
            schedule.compiler_session(None, 42)
        self.backlog.matching_parent.side_effect = [
            None, self.run_row(2), self.run_row(3, status="in_progress", conclusion=None),
            self.run_row(1, id=73, status="in_progress", conclusion=None),
        ]
        artifact = dict(run=73, attempt=1, artifact_id=300, digest="sha256:" + "c" * 64)
        with patch.object(schedule, "effective_plan_artifact", side_effect=[None, artifact]) as plan, \
                patch.object(schedule, "current_attempt", return_value=True):
            self.assertEqual([schedule.compiler_session(self.old, 42) for _ in range(4)], [None, None, None, artifact])
        self.assertEqual(plan.call_args_list, [call(42, 3), call(73, 1)])
        self.assertEqual(self.backlog.matching_parent.call_args_list, [call(self.old, 42)] * 4)

    def test_carried_plan_needs_current_consumer_in_same_run(self):
        plan = dict(name="publish / plan", conclusion="success", run_id=42, run_attempt=1)
        coordinator = dict(name="publish / coordinate", run_id=42, run_attempt=2, status="in_progress")
        for changes in (dict(run_id=73), dict(run_attempt=1), dict(status="queued")):
            with self.subTest(changes=changes), patch.object(schedule.pin, "api",
                    return_value=[dict(jobs=[plan, dict(coordinator, **changes)])]):
                self.assertIsNone(schedule.effective_plan_artifact(42, 2))

    def test_first_attempt_durable_pin_avoids_job_inventory(self):
        self.backlog.active_compiler_runs.return_value = [self.run_row(1)]
        self.backlog.recorded_parent_source.return_value = self.live
        with patch.object(schedule, "current_attempt", return_value=True):
            self.assertEqual(schedule.select_report("current"), (self.live, 42))
        self.backlog.compiler_writer_started.assert_not_called()

    def test_waiting_intake_rechecks_ownership_and_stale_skip_uses_latest_publication(self):
        self.backlog.active_compiler_runs.side_effect = [[self.run_row(2)], [self.run_row(2)], []]
        self.backlog.compiler_writer_started.side_effect = [False, True]
        with patch.object(schedule, "parent_source", return_value=None), \
                patch.object(schedule.time, "sleep") as sleep, \
                patch.object(schedule.pin, "published_source", return_value=self.old):
            self.assertEqual(schedule.select_report("current"), (self.old, None))
            self.assertEqual(sleep.call_count, 2)

    def test_nested_plan_matches_only_its_own_current_coordinator(self):
        plan = dict(name="writer / publish / plan", conclusion="success", run_id=42, run_attempt=1,
                    started_at="2026-01-01T10:00:00Z", completed_at="2026-01-01T10:05:00Z")
        coordinate = dict(name="publish / coordinate", run_id=42, run_attempt=2, status="in_progress")
        artifact = dict(name="module-plan-42", id=123, expired=False, created_at="2026-01-01T10:04:00Z",
                        digest="sha256:" + "a" * 64)
        with patch.object(schedule.pin, "api", return_value=[dict(jobs=[plan, coordinate])]), \
                patch.object(schedule, "run_artifacts", return_value=[artifact]):
            self.assertIsNone(schedule.effective_plan_artifact(42, 2))
            coordinate["name"] = "writer / publish / coordinate"
            self.assertEqual(schedule.effective_plan_artifact(42, 2)["artifact_id"], 123)

    def test_new_waiter_and_intentional_skip_yield_to_the_pinned_writer(self):
        waiter, writer = self.run_row(2, id=43), self.run_row(2)
        self.backlog.active_compiler_runs.return_value = [waiter, writer]
        self.backlog.compiler_writer_started.side_effect = [False, True]
        with patch.object(schedule, "parent_source", return_value=self.live) as source:
            self.assertEqual(schedule.select_report("current"), (self.live, 42))
        source.assert_called_once_with(42, 2)

        self.backlog.recorded_parent_source.return_value = None
        job = dict(name="publish / pin", run_id=42, run_attempt=1, conclusion="success",
                   steps=[dict(name=schedule.pin.SUPERSEDED_WORKFLOW_STEP, conclusion="success")])
        with patch.object(schedule, "parent_finished", return_value=True), \
                patch.object(schedule.pin, "api", return_value=[dict(jobs=[job])]):
            self.assertIsNone(schedule.parent_source(42, 1))
            job["steps"] = []
            with self.assertRaisesRegex(ValueError, "no source pin"):
                schedule.parent_source(42, 1)

    def test_read_authenticates_plan_bytes_and_source_across_attempt_rollover(self):
        expected = dict(schema=schedule.INDEX_SCHEMA, source=self.old, version=schedule.PREFIX + self.old,
                        kind="compiler", compiler_dag={})

        def plan_zip(fields, members=("module-plan.json",)):
            data = io.BytesIO()
            with zipfile.ZipFile(data, "w") as archive:
                for name in members:
                    archive.writestr(name, json.dumps(fields) if name == "module-plan.json" else b"bundle")
            return data.getvalue()

        data = plan_zip(expected)
        session = dict(run=42, attempt=2, artifact_id=123, digest="sha256:" + hashlib.sha256(data).hexdigest())
        self.backlog.recorded_parent_source.return_value = self.old
        live = self.enterContext(patch.object(schedule, "current_attempt", return_value=True))
        official = self.enterContext(patch.object(schedule, "effective_plan_artifact", return_value=session))
        download = self.enterContext(patch.object(schedule.pin, "gh_read", return_value=(data, {})))
        self.assertEqual(schedule.read_compiler_plan(self.old, session), expected)
        download.assert_called_once_with("api", f"repos/{self.repo}/actions/artifacts/123/zip")
        reader = Mock()
        with (patch.dict(os.environ, TRURETURING_REPORT_PLAN="/pinned/report"),
              patch.object(schedule, "_archive_checks", reader._archive_checks)):
            query = reader._archive_checks.return_value
            query.return_value = None
            with self.assertRaisesRegex(ValueError, "invalid metadata"):
                schedule.read_compiler_plan(self.old, session)
            query.assert_called_with("report-plan-source", [self.old, schedule.INDEX_SCHEMA, self.old,
                                                             schedule.PREFIX + self.old, "compiler", True])
            query.return_value = True
            self.assertEqual(schedule.read_compiler_plan(self.old, session), expected)
        live.side_effect = [True, False]
        self.assertIsNone(schedule.read_compiler_plan(self.old, session))
        live.side_effect = None

        with self.assertRaisesRegex(ValueError, "selected artifact"):
            schedule.read_compiler_plan(self.old, dict(session, artifact_id=55))
        self.backlog.recorded_parent_source.return_value = self.live
        with self.assertRaisesRegex(ValueError, "differs from report source"):
            schedule.read_compiler_plan(self.old, session)
        self.backlog.recorded_parent_source.return_value = self.old
        download.return_value = (data + b"changed", {})
        with self.assertRaisesRegex(ValueError, "differs from its digest"):
            schedule.read_compiler_plan(self.old, session)

        def select_archive(data):
            selected = dict(session, digest="sha256:" + hashlib.sha256(data).hexdigest())
            official.return_value = selected
            download.return_value = (data, {})
            return selected

        root = "module-plan.json"
        bundle = "compiler-producer/StrataLint.Lean.dll"
        bundled = plan_zip(expected, (bundle, root))
        self.assertEqual(schedule.read_compiler_plan(self.old, select_archive(bundled)), expected)

        with self.assertWarnsRegex(UserWarning, "Duplicate name"):
            duplicate = plan_zip(expected, (root, root))
        for reason, invalid in [("duplicate plan", duplicate), ("missing plan", plan_zip(expected, (bundle,))),
                                ("unexpected member", plan_zip(expected, (root, "unexpected.json")))]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, "invalid compiler plan archive"):
                schedule.read_compiler_plan(self.old, select_archive(invalid))

        for changes in (dict(source=self.live), dict(version=schedule.PREFIX + self.live), dict(kind="report"),
                        dict(schema="other"), dict(compiler_dag=[])):
            with self.subTest(changes=changes):
                changed = plan_zip(dict(expected, **changes))
                with self.assertRaisesRegex(ValueError, "invalid metadata"):
                    schedule.read_compiler_plan(self.old, select_archive(changed))


if __name__ == "__main__":
    unittest.main()
