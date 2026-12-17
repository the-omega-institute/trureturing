import base64
import contextlib
import gzip
import hashlib
import importlib.util
import io
import json
import random
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch
import zipfile


spec = importlib.util.spec_from_file_location("coordinator", Path(__file__).with_name("compiler-release-coordinator.py"))
controller = importlib.util.module_from_spec(spec)
spec.loader.exec_module(controller)


def key(n):
    return f"{n:064x}"


def example(dependencies, lanes):
    units = {}
    for n, deps in enumerate(dependencies):
        name = f"compiler-unit-{key(n)}.tar.gz"
        units[key(n)] = dict(key=name, asset=name, fingerprint=key(n), members=[f"M{n}"], artifact_kind="compiler",
                             rank=len(deps), deps=[key(d) for d in deps])
    groups = {str(i): {"members": [f"M{n}" for n in deps]} for i, deps in enumerate(lanes)}
    return (dict(shards=groups, lanes=[[group] for group in groups], compiler_dag={"units": units}),
            dict(units=list(units), lanes=list(range(len(lanes))),
                 lane_units={str(i): [key(n) for n in deps] for i, deps in enumerate(lanes)}))


def receipt(plan, k):
    row = plan["compiler_dag"]["units"][k]
    return {**row, "bytes": 16, "version": "test", "sha256": key(42)}


class CompilerRuns:
    repo = "owner/repo"
    workflow_id = 74

    def row(self, **fields):
        return dict(workflow_id=self.workflow_id, event="workflow_dispatch", head_branch="dev",
                    actor={"login": "github-actions[bot]"}, repository={"full_name": self.repo},
                    head_repository={"full_name": self.repo}, **fields)


class Actions(CompilerRuns):
    def __init__(self, plan, latency=0):
        self.plan = plan
        self.latency = latency
        self.jobs = {}
        self.submitted = []
        self.receipts = {}
        self.tick = 0
        self.peak = 0

    def title(self, batch, phase):
        return f"{batch}/{phase}"

    def dispatch(self, batch, phase, assignment, receipts):
        run = 1000 + batch
        self.jobs[run] = (batch, phase, assignment, self.tick + self.latency)
        self.submitted.append((phase, assignment))
        self.receipts[batch] = receipts
        self.peak = max(self.peak, len(self.jobs))
        return run

    def runs(self, *args, **options):
        self.tick += 1
        return [self.row(id=run, display_title=self.title(batch, phase),
                     status="completed" if self.tick >= due else "in_progress", conclusion="success")
                for run, (batch, phase, _, due) in self.jobs.items()]

    def result(self, run, batch):
        assert self.jobs[run][0] == batch
        _, phase, assignment, _ = self.jobs.pop(run)
        if phase == "shards":
            return {"lanes": assignment}
        return {k: receipt(self.plan, k) for k in assignment}


class MatrixActions(CompilerRuns):
    def __init__(self, plan, latency=1):
        self.plan = plan
        self.latency = latency
        self.matrices = {}
        self.submitted = []
        self.receipts = {}
        self.delays = {}
        self.conclusions = {}
        self.missing_jobs = set()
        self.dispatched_at = {}
        self.accepted = []
        self.tick = 0
        self.peak = 0

    def title(self, batch, phase):
        return f"{batch}/{phase}"

    def dispatch_group(self, assignments):
        assert 0 < len(assignments) <= 256
        run = 1000 + assignments[0][0]
        self.matrices[run] = {}
        for batch, phase, values, receipts in assignments:
            due = self.tick + self.delays.get(batch, self.latency)
            self.matrices[run][batch] = (phase, values, due)
            self.submitted.append((phase, values))
            self.receipts[batch] = receipts
            self.dispatched_at[batch] = self.tick
        running = sum(due > self.tick for matrix in self.matrices.values() for _, _, due in matrix.values())
        self.peak = max(self.peak, running)
        return run

    def run_row(self, run):
        matrix = self.matrices[run]
        terminal = all(self.tick >= due for _, _, due in matrix.values())
        return self.row(id=run, display_title=self.title(min(matrix), "matrix"),
                    status="completed" if terminal else "in_progress",
                    conclusion="success" if terminal else None)

    def runs(self, *args, **options):
        self.tick += 1
        return [self.run_row(run) for run in self.matrices]

    def json(self, endpoint):
        return self.run_row(int(endpoint.rsplit("/", 1)[1]))

    def jobs(self, run):
        return [dict(run_id=run, name=f"compiler batch {batch}",
                     status="completed" if self.tick >= due else "in_progress",
                     conclusion=self.conclusions.get(batch, "success") if self.tick >= due else None)
                for batch, (_, _, due) in self.matrices[run].items() if batch not in self.missing_jobs]

    def result(self, run, batch):
        self.accepted.append((run, batch))
        phase, assignment, _ = self.matrices[run][batch]
        if phase == "shards":
            return {"lanes": assignment}
        return {k: receipt(self.plan, k) for k in assignment}



class CompilerReaderTests(unittest.TestCase):
    def test_matrix_uses_protected_workflow_and_stops_on_failure(self):
        self.assertEqual(controller.MATRIX_PROFILE, Path("release-workflow/Meta/compiler-matrix-publisher"))
        with tempfile.TemporaryDirectory() as work:
            profile = Path(work).resolve() / controller.MATRIX_PROFILE
            profile.mkdir(parents=True)
            (profile / "mise.toml").touch()
            error = subprocess.CalledProcessError(1, "compose-compiler-matrix")
            with (patch.object(controller, "MATRIX_PROFILE", profile),
                  patch.object(subprocess, "check_output", side_effect=error) as run,
                  patch.object(controller, "upload_matrix") as upload,
                  patch.object(controller.GitHub, "submit") as submit):
                github = object.__new__(controller.GitHub)
                with self.assertRaisesRegex(ValueError, "compiler matrix rejected"):
                    github.dispatch_group([(1, "shards", [0], {})])
                upload.assert_not_called()
                submit.assert_not_called()
                run.assert_called_once()
                command = run.call_args.args[0]
                self.assertEqual(command[:-2], ["mise", "-q", "-C", str(profile), "exec",
                                                "http:trureturing-compiler-cache", "--",
                                                "trureturing-compiler-publication", "compose-compiler-matrix"])
                env = run.call_args.kwargs["env"]
                self.assertEqual(env["MISE_OVERRIDE_CONFIG_FILENAMES"], "mise.toml")
                self.assertEqual(env["MISE_CEILING_PATHS"], str(profile.parent))
                self.assertEqual(env["MISE_TRUSTED_CONFIG_PATHS"], str(profile / "mise.toml"))

    def test_read_and_resume_with_installed_compiler(self):
        with tempfile.TemporaryDirectory() as work, patch.object(controller, "compiler_reader", return_value="/pin/reader"):
            root = Path(work)
            plan, output, resume = root / "plan", root / "pending", root / "resumed"
            pair = {"pending": {"lanes": [0]}, "resume_plan": {"source": "a" * 40}}
            with patch.object(subprocess, "check_output", return_value=json.dumps(pair).encode()) as run:
                controller.cache("compiler-pending-shards", plan, output, "--resume-plan", resume)
                run.assert_called_once_with(["/pin/reader", "compiler-pending-shards", str(plan), "--resume"])
                self.assertEqual(controller.read(resume), pair["resume_plan"])
                self.assertEqual(controller.read(output), pair["pending"])
            for command in ("compiler-receipts", "compiler-pending-shards"):
                with patch.object(subprocess, "check_output", return_value=b'{"x":1}') as run:
                    controller.cache(command, plan, output)
                    run.assert_called_once_with(["/pin/reader", command, str(plan)])
                    self.assertEqual(controller.read(output), {"x": 1})

    def test_reader_failure_does_not_invoke_tools(self):
        with tempfile.TemporaryDirectory() as work, patch.object(controller, "compiler_reader", return_value="/pin/reader"):
            output = Path(work) / "result"
            error = subprocess.CalledProcessError(1, "compiler-receipts")
            with patch.object(subprocess, "check_output", side_effect=error), patch.object(subprocess, "run") as fallback:
                with self.assertRaises(subprocess.CalledProcessError):
                    controller.cache("compiler-receipts", Path("plan"), output)
                fallback.assert_not_called()
                self.assertFalse(output.exists())

    def test_prior_compiler_pin_preserves_source_command(self):
        with patch.object(controller, "compiler_reader", return_value=None), patch.object(subprocess, "run") as run:
            controller.cache("compiler-pending-shards", Path("plan"), Path("pending"), "--resume-plan", Path("resume"))
            run.assert_called_once_with([controller.sys.executable, controller.CACHE_TOOL, "compiler-pending-shards",
                                         "--plan", "plan", "--output", "pending", "--resume-plan", "resume"], check=True)


class ScheduleTests(unittest.TestCase):
    def setUp(self):
        profile = Path(__file__).resolve().parents[2] / "Meta/compiler-ready"
        self.enterContext(patch.object(controller, "READY_PROFILE", profile))

    def test_compiler_controller_takes_a_whole_wave_without_claiming_receipts(self):
        plan, pending = example([[], [], [0, 1]], [[], [2]])
        schedule = controller.Schedule(plan, pending, {})
        batches = schedule.take_batches(1, 1, slots=3, limit=256)
        self.assertEqual(batches, [["shards", [0]], ["units", [key(0)]], ["units", [key(1)]]])
        self.assertEqual(schedule.waiting, {key(2)})
        self.assertEqual(schedule.lanes, {1})
        self.assertEqual(schedule.receipts, {})
        self.assertEqual(schedule.take_batches(1, 1, slots=1, limit=1), [])

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_publication_plan_requires_a_source_archive_for_historical_tools(self):
        import yaml

        action = Path(__file__).resolve().parents[1] / "actions/lean-publication-plan/action.yml"
        steps = yaml.safe_load(action.read_text())["runs"]["steps"]
        keys = next(step["run"] for step in steps if step.get("id") == "historical_keys")
        build = next(step["run"] for step in steps if step.get("name") == "Build the shared compiler cache reader")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            stale = root / "tools/scripts/workflow/judge-lean-producer.sh"
            stale.parent.mkdir(parents=True)
            stale.touch()
            tool = root / "tools/scripts/worktree/lean_actions.py"
            tool.parent.mkdir()
            tool.write_text("print('historical')\n")
            env = {"GITHUB_WORKSPACE": temp, "PATH": "/usr/bin:/bin"}
            result = subprocess.run(["bash", "-e", "-c", keys], cwd=root, env=env, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")
            subprocess.run(["bash", "-e", "-c", build], cwd=root, env=env, check=True)
            (root / "Meta").mkdir()
            (root / "Meta/tools-release.json").touch()
            self.assertEqual(subprocess.check_output(["bash", "-e", "-c", keys], cwd=root, env=env), b"historical\n")

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_controller_setup_does_not_install_the_source_archive(self):
        import yaml

        workflow = Path(__file__).resolve().parents[1] / "workflows/ci-compiler-release-writer.yml"
        jobs = yaml.safe_load(workflow.read_text())["jobs"]
        for name in ("prepare", "coordinate"):
            with self.subTest(job=name), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                scripts = root / ".github/scripts"
                scripts.mkdir(parents=True)
                protected = root / "release-workflow/.github/scripts"
                protected.mkdir(parents=True)
                (protected / "install-release-tools.sh").write_text("exit 19\n")
                filename = "compiler-release-coordinator.py"
                (protected / filename).write_text("# protected\n")
                setup, = [s["run"] for s in jobs[name]["steps"] if filename in s.get("run", "")]
                subprocess.run(["bash", "-e", "-c", setup], cwd=root, check=True)
                self.assertEqual((scripts / filename).read_text(), "# protected\n")

    def test_prior_controller_installs_source_tools_once(self):
        with tempfile.TemporaryDirectory() as temp, patch.object(Path, "cwd", return_value=Path(temp)):
            profile = Path(temp) / "release-workflow/Meta/module-plan"
            profile.mkdir(parents=True)
            (profile / "mise.toml").write_text(
                '[tools."http:trureturing-compiler-cache"]\nversion = "0.1.0-alpha.87.pr.417"\n')
            controller.compiler_reader.cache_clear()
            self.addCleanup(controller.compiler_reader.cache_clear)
            error = subprocess.CalledProcessError(19, "install-release-tools.sh")
            with patch.object(subprocess, "run", side_effect=error) as failed:
                with self.assertRaises(subprocess.CalledProcessError):
                    controller.cache("compiler-receipts", Path("plan"), Path("receipts"))
                failed.assert_called_once_with(["bash", "release-workflow/.github/scripts/install-release-tools.sh"],
                                               check=True)
            with patch.object(subprocess, "run") as run:
                self.assertIsNone(controller.compiler_reader())
                self.assertIsNone(controller.compiler_reader())
                run.assert_called_once_with(["bash", "release-workflow/.github/scripts/install-release-tools.sh"],
                                            check=True)

    def test_native_controller_resolves_only_the_pinned_reader(self):
        with tempfile.TemporaryDirectory() as temp, patch.object(Path, "cwd", return_value=Path(temp)):
            profile = Path(temp) / "release-workflow/Meta/module-plan"
            profile.mkdir(parents=True)
            (profile / "mise.toml").write_text(
                '[tools."http:trureturing-compiler-cache"]\nversion = "0.1.0-alpha.89.pr.421"\n')
            controller.compiler_reader.cache_clear()
            self.addCleanup(controller.compiler_reader.cache_clear)
            with patch.object(subprocess, "run") as run, \
                    patch.object(subprocess, "check_output", return_value="/pin/reader\n"):
                self.assertEqual(controller.compiler_reader(), "/pin/reader")
                self.assertEqual(run.call_count, 1)
                self.assertEqual(run.call_args.args[0], ["mise", "-q", "-C", str(profile),
                                                         "install", "http:trureturing-compiler-cache"])

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_prepared_inputs_cross_the_first_attempt_job_boundary(self):
        import yaml

        workflows = Path(__file__).resolve().parents[1] / "workflows"
        jobs = yaml.safe_load((workflows / "ci-compiler-release-writer.yml").read_text())["jobs"]
        prepare = jobs["prepare"]
        coordinate = jobs["coordinate"]
        self.assertIn("github.run_attempt == 1", prepare["if"])
        self.assertEqual(prepare["permissions"], {"contents": "read", "actions": "read"})
        self.assertIn("prepare", coordinate["needs"])
        self.assertIn("github.run_attempt > 1 && needs.prepare.result == 'skipped'", coordinate["if"])
        uploads = {step["with"]["name"]: step["with"]["path"] for step in prepare["steps"]
                   if step.get("uses", "").startswith("actions/upload-artifact@")}
        downloads = [step for step in coordinate["steps"]
                     if step.get("uses", "").startswith("actions/download-artifact@")]
        restored = {}
        for step in downloads:
            self.assertEqual(step["with"]["digest-mismatch"], "error")
            name = step["with"]["name"]
            if name in uploads:
                self.assertEqual(step["if"], "github.run_attempt == 1")
                paths = uploads[name].strip().splitlines()
                if name.startswith("compiler-resume-plan-"):
                    self.assertEqual(paths[1:], ["${{ runner.temp }}/compiler-resume/compiler-producer/"])
                filename = Path(paths[0]).name
                restored[filename] = f'{step["with"]["path"]}/{filename}'
            else:
                self.assertEqual(name, "module-plan-${{ github.run_id }}")
                self.assertEqual(step["if"], "github.run_attempt > 1")
        self.assertEqual(restored, {filename: "${{ runner.temp }}/compiler-resume/" + filename
                                    for filename in ("module-plan.json", "pending.json")})
        retry = [step for step in coordinate["steps"]
                 if step.get("with", {}).get("operation") == "compiler-coordinate-prepare"]
        self.assertEqual([step["if"] for step in retry],
                         ["github.run_attempt > 1 && steps.staged.outputs.staged_complete != 'true'"])

    def test_dispatch_rejects_mismatched_source_before_loading_receipts(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "plan.json"
            path.write_text(json.dumps(dict(kind="compiler", source="a" * 40, version="lean-modules-" + "b" * 40)))
            argv = ["coordinator", "--plan", str(path), "--pending", str(path)]
            with (patch.object(controller.sys, "argv", argv), patch.object(controller, "cache") as cache,
                  patch.object(controller, "GitHub") as github,
                  self.assertRaisesRegex(ValueError, "invalid pinned compiler release")):
                controller.main()
            cache.assert_not_called()
            github.assert_not_called()

    def test_dispatch_uses_prepared_receipts_and_refreshes_after_failure(self):
        plan, pending = example([[]], [[0]])
        source = "a" * 40
        plan.update(kind="compiler", source=source, version="lean-modules-" + source)
        fresh = {key(0): receipt(plan, key(0))}
        with tempfile.TemporaryDirectory() as directory:
            plan_path = Path(directory, "plan.json")
            pending_path = Path(directory, "pending.json")
            plan_path.write_text(json.dumps(plan))

            def scan(operation, path, output, *options):
                self.assertEqual(path, plan_path)
                if operation == "compiler-receipts":
                    output.write_text(json.dumps(fresh))
                else:
                    self.assertEqual(operation, "compiler-pending-shards")
                    snapshot = dict(lanes=[])
                    if options:
                        self.assertEqual(options, ("--resume-plan", output.with_name("module-plan.json")))
                        self.assertNotEqual(options[1], plan_path)
                        snapshot["receipts"] = fresh
                    output.write_text(json.dumps(snapshot))

            for prepared in ({}, {"receipts": {}}, {"receipts": fresh}):
                with self.subTest(prepared=prepared):
                    pending_path.write_text(json.dumps({**pending, **prepared}))
                    argv = ["coordinator", "--plan", str(plan_path), "--pending", str(pending_path)]

                    def dispatch(github, schedule, maximum, unit_size, shard_size, refresh):
                        self.assertEqual(schedule.receipts, prepared.get("receipts", fresh))
                        self.assertEqual(cache.call_count, int("receipts" not in prepared))
                        self.assertEqual(refresh("units"), (fresh, None))
                        cache.reset_mock()
                        self.assertEqual(refresh("shards"), (fresh, {"lanes": []}))
                        operations = [call.args[0] for call in cache.call_args_list]
                        expected = ["compiler-pending-shards"]
                        if "receipts" not in prepared:
                            expected.insert(0, "compiler-receipts")
                        self.assertEqual(operations, expected)

                    with patch("sys.argv", argv), patch.object(controller, "cache", side_effect=scan) as cache, \
                            patch.object(controller, "coordinate", side_effect=dispatch):
                        controller.main()

    def test_schedule_admission_uses_pending_and_recovered_prerequisites(self):
        plan, pending = example([[], [0]], [[0, 1]])
        pending["units"] = [key(1)]
        recovered = {key(0): receipt(plan, key(0))}
        schedule = controller.Schedule(plan, pending, recovered)
        self.assertEqual(schedule.waiting, {key(1)})
        with self.assertRaises(ValueError):
            controller.Schedule(plan, pending, {})
        for change in [dict(units=[key(1)] * 2), dict(lanes=[False]), dict(lanes=[0, 0]),
                       dict(lane_units={}), dict(lane_units={"0": [key(0)] * 2})]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                controller.Schedule(plan, {**pending, **change}, recovered)

    def test_progress_counts_only_accepted_work_and_uses_the_pinned_scope(self):
        plan, pending = example([[], [], []], [[0], [1]])
        pending = dict(units=[key(0), key(1)], lanes=[1], lane_units={"1": [key(1)]})
        schedule = controller.Schedule(plan, pending, {key(0): receipt(plan, key(0)), key(2): receipt(plan, key(2))})
        progress = controller.CompilerProgress(schedule)
        output = io.StringIO()
        active = {7: (1, "units", [key(1)])}
        with contextlib.redirect_stdout(output):
            progress.report(active)
        self.assertIn("pinned DAG units 3", output.getvalue())
        self.assertIn("1/2 (50.0%) | recovered at start 1 | in flight 1 | waiting 0", output.getvalue())
        self.assertIn("Physical lanes [##########----------] 1/2", output.getvalue())
        with self.assertRaisesRegex(ValueError, "receipt"):
            schedule.accept("units", [key(1)], {key(1): receipt(plan, key(2))})
        self.assertEqual(progress.counts(), (1, 1))
        schedule.accept("units", [key(1)], {key(1): receipt(plan, key(1))})
        schedule.accept("shards", [1], {"lanes": [1]})
        self.assertEqual(progress.counts(), (2, 2))

    def test_progress_eta_samples_recent_completions_and_stops_extrapolating(self):
        plan, pending = example([[] for _ in range(10)], [[i] for i in range(10)])
        progress = controller.CompilerProgress(controller.Schedule(plan, pending, {}))
        self.assertEqual(progress.eta(0, (0, 0)), "sampling")
        self.assertEqual(progress.eta(30, (1, 1)), "sampling")
        self.assertIn("~4m", progress.eta(60, (2, 2)))
        self.assertEqual(progress.eta(400, (2, 2)), "sampling")
        self.assertEqual(progress.eta(401, (1, 2)), "sampling")
        self.assertEqual(progress.eta(402, (10, 10)), "0m")

    def test_empty_and_hot_schedules_write_a_summary_without_contacting_github(self):
        for keys, lanes in [([], []), ([[]], [[0]])]:
            plan, _ = example(keys, lanes)
            schedule = controller.Schedule(plan, dict(units=[], lanes=[], lane_units={}), {})
            with tempfile.TemporaryDirectory() as directory:
                summary = Path(directory) / "summary"
                with patch.dict(controller.os.environ, GITHUB_STEP_SUMMARY=str(summary)), \
                        patch.object(controller, "GitHub", side_effect=AssertionError), contextlib.redirect_stdout(io.StringIO()):
                    controller.coordinate(None, schedule, None, 1, 1)
                self.assertIn("scheduling complete", summary.read_text())
                self.assertIn(f"{len(lanes)}/{len(lanes)} (100.0%)", summary.read_text())

    def test_heartbeat_uses_local_snapshot_while_dispatch_is_blocked(self):
        plan, pending = example([[]], [])
        schedule = controller.Schedule(plan, pending, {})
        with patch.object(controller.time, "monotonic", side_effect=[0, 0, 1, 60]), contextlib.redirect_stdout(io.StringIO()) as log:
            progress = controller.CompilerProgress(schedule)
            progress.report({})
            progress.report({1: (1, "units", [key(0)])})
            stop = Mock()
            stop.wait.side_effect = [False, True]
            progress.heartbeat(stop)
        self.assertEqual(log.getvalue().count("Compiler scheduling progress"), 2)
        self.assertIn("elapsed 0:01:00", log.getvalue())
        self.assertIn("0/1 (0.0%) | recovered at start 0 | in flight 1 | waiting 0", log.getvalue())

    def test_failed_dispatch_summary_leaves_unconfirmed_work_outstanding(self):
        plan, pending = example([[]], [])
        schedule = controller.Schedule(plan, pending, {})
        github = Mock()
        github.dispatch.side_effect = RuntimeError("dispatch failed")
        with tempfile.TemporaryDirectory() as directory:
            summary = Path(directory) / "summary"
            with patch.dict(controller.os.environ, GITHUB_STEP_SUMMARY=str(summary)), contextlib.redirect_stdout(io.StringIO()), \
                    self.assertRaisesRegex(RuntimeError, "dispatch failed"):
                controller.coordinate(github, schedule, None, 1, 1)
            self.assertIn("scheduling failed", summary.read_text())
            self.assertIn("0/1 (0.0%) | recovered at start 0 | in flight 0 | waiting 1", summary.read_text())

    def test_full_matrices_and_immediate_tail_can_use_all_runner_slots(self):
        plan, pending = example([[] for _ in range(600)], [])
        for limit, sizes in [(None, [256, 256, 88]), (500, [256, 244, 100])]:
            with self.subTest(limit=limit), contextlib.redirect_stdout(io.StringIO()):
                github = MatrixActions(plan)
                github.jobs = Mock(wraps=github.jobs)
                controller.coordinate(github, controller.Schedule(plan, pending, {}), limit, 1, 1, matrix=True)
                self.assertEqual([len(matrix) for matrix in github.matrices.values()], sizes)
                self.assertEqual(github.peak, limit or 600)
                self.assertEqual(github.jobs.call_count, len(sizes))
                self.assertEqual(len(set(github.accepted)), 600)

    def test_dependents_start_while_slow_siblings_in_the_same_matrix_run(self):
        plan, pending = example([[], [], [], [0], [2]], [])
        github = MatrixActions(plan)
        github.delays[2] = 5
        with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), 3, 1, 1, matrix=True)
        self.assertEqual([list(matrix) for matrix in github.matrices.values()], [[1, 2, 3], [4, 5]])
        self.assertEqual(github.dispatched_at[4], 1)
        self.assertEqual(github.dispatched_at[5], 1)
        self.assertEqual(github.receipts[4], {key(0): receipt(plan, key(0))})
        self.assertEqual(github.receipts[5], {key(2): receipt(plan, key(2))})

    def test_missing_job_and_failed_job_retry_without_repeating_successful_or_running_siblings(self):
        plan, pending = example([[], [], [], []], [])
        github = MatrixActions(plan)
        github.delays[3] = 4
        github.conclusions[1] = "failure"
        github.missing_jobs.add(4)
        refresh = Mock(return_value=({}, None))
        with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), 4, 1, 1, refresh, matrix=True)
        self.assertEqual([list(matrix) for matrix in github.matrices.values()], [[1, 2, 3, 4], [5], [6]])
        self.assertEqual(github.submitted[4:], [("units", [key(0)]), ("units", [key(3)])])
        self.assertEqual(github.dispatched_at[5], 1)
        self.assertEqual(github.dispatched_at[6], 4)
        self.assertEqual(refresh.call_count, 2)
        self.assertEqual(len(github.accepted), 4)

    def test_dispatch_hands_off_only_verified_prerequisites(self):
        plan, pending = example([[], [], [0], [2]], [[0, 2, 3]])
        first = {key(0): receipt(plan, key(0)), key(1): receipt(plan, key(1))}
        github = Actions(plan)
        with contextlib.redirect_stdout(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, first), 1, 1, 1)
        claimed = [set(github.receipts[i]) for i in (1, 2, 3)]
        self.assertEqual(claimed, [{key(0)}, {key(0), key(2)}, {key(0), key(2), key(3)}])

    def test_receipts_release_only_ready_dependents_and_physical_shards(self):
        plan, pending = example([[], [0], [], [1, 2]], [[0], [0, 1, 2, 3]])
        schedule = controller.Schedule(plan, pending, {key(0): receipt(plan, key(0))})
        self.assertEqual(schedule.take(2, 1), ("shards", [0]))
        phase, assignment = schedule.take(2, 1, slots=1)
        self.assertEqual(assignment, [key(1), key(2)])
        self.assertIsNone(schedule.take(2, 1))
        schedule.accept(phase, assignment, {k: receipt(plan, k) for k in assignment})
        self.assertEqual(schedule.take(2, 1), ("units", [key(3)]))
        schedule.accept("units", [key(3)], {key(3): receipt(plan, key(3))})
        self.assertEqual(schedule.take(2, 1), ("shards", [1]))

    def test_dispatch_handoff_contains_complete_closure_and_completed_assignment_members(self):
        plan, pending = example([[], [0], [1], [0], []], [[2, 3]])
        pending["lane_units"]["0"] = [key(3)]  # The other physical piece was previously assembled.
        rows = {k: receipt(plan, k) for k in (key(0), key(1), key(4))}
        schedule = controller.Schedule(plan, pending, rows)
        units, = schedule.receipt_groups(controller.READY_PROFILE, [["units", [key(1), key(2)]]], plan)
        self.assertEqual(set(units), {key(0), key(1)})
        schedule.accept("units", [key(2), key(3)], {k: receipt(plan, k) for k in (key(2), key(3))})
        shard, = schedule.receipt_groups(controller.READY_PROFILE, [["shards", [0]]], plan)
        self.assertEqual(set(shard), {key(0), key(1), key(2), key(3)})

    def test_retry_scopes_keep_order_across_dispatch_groups(self):
        plan, pending = example([[], [0], []], [[1]])
        rows = {k: receipt(plan, k) for k in (key(0), key(2))}
        schedule = controller.Schedule(plan, pending, rows)
        groups = [["shards", [0]]] * 256 + [["units", [key(2)]]]
        projected = schedule.receipt_groups(controller.READY_PROFILE, groups, plan)
        self.assertEqual(projected, [{key(0): rows[key(0)]}] * 256 + [{key(2): rows[key(2)]}])

    def test_incomplete_receipt_scopes_prevent_dispatch(self):
        plan, pending = example([[], []], [])
        schedule = controller.Schedule(plan, pending, {})
        with patch.object(schedule, "query", return_value=[[]]):
            with self.assertRaises(ValueError):
                schedule.receipt_groups(controller.READY_PROFILE,
                                        [["units", [key(0)]], ["units", [key(1)]]], plan)

    def test_one_inventory_refresh_recovers_a_wave_of_failed_children(self):
        plan, pending = example([[], [], []], [])
        github = Actions(plan)
        runs = github.runs
        github.runs = lambda *a, **kw: [dict(row, conclusion="failure") for row in runs(*a, **kw)]
        receipts = {k: receipt(plan, k) for k in pending["units"]}
        refresh = Mock(return_value=(receipts, None))
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), 3, 1, 1, refresh)
        refresh.assert_called_once_with("units")
        self.assertEqual(len(github.submitted), 3)

    def test_chains_share_setup_and_forks_release_work_to_other_runners(self):
        plan, pending = example([[], [0], [1], [2], [2], [3], [4]], [])
        schedule = controller.Schedule(plan, pending, {})
        phase, prefix = schedule.take(8, 1)
        self.assertEqual(prefix, [key(0), key(1), key(2)])
        self.assertIsNone(schedule.take(8, 1))
        schedule.accept(phase, prefix, {k: receipt(plan, k) for k in prefix})
        phase, left = schedule.take(2, 1)
        self.assertEqual(left, [key(3), key(5)])
        self.assertEqual(schedule.take(2, 1), ("units", [key(4), key(6)]))

    def test_narrow_joined_tail_stays_on_one_worker_until_a_shard_can_start(self):
        deps = [[], [0], [0], [1, 2], [1], [3, 4], [4], [5, 6]]
        plan, pending = example(deps, [[3], [7]])
        github = Actions(plan)
        with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), None, 8, 1)
        self.assertEqual(github.submitted[0], ("units", [key(n) for n in (0, 1, 2, 3)]))
        self.assertEqual(github.submitted[1], ("shards", [0]))
        self.assertEqual(github.submitted[-1], ("shards", [1]))
        done = set()
        for phase, group in github.submitted:
            if phase == "units":
                for k in group:
                    self.assertTrue(done.issuperset(plan["compiler_dag"]["units"][k]["deps"]))
                    done.add(k)
        self.assertEqual(done, set(pending["units"]))

    def test_serial_prefix_larger_plan_preserves_batch_cap_and_shard_boundary(self):
        deps = [[], [0], [0], [1, 2], [3], [3], [4, 5]] + [[6] for _ in range(10)]
        for cap, lanes in [(5, []), (8, [[3]])]:
            with self.subTest(cap=cap, lanes=lanes):
                plan, pending = example(deps, lanes)
                schedule = controller.Schedule(plan, pending, {})
                phase, prefix = schedule.take(cap, 1)
                self.assertEqual((phase, prefix), ("units", [key(i) for i in range(4)]))
                schedule.accept(phase, prefix, {k: receipt(plan, k) for k in prefix})
                if lanes:
                    self.assertEqual(schedule.take(cap, 1), ("shards", [0]))
                self.assertEqual(schedule.take(cap, 1), ("units", [key(i) for i in (4, 5, 6)]))

    def test_narrow_tail_waits_for_active_units_and_keeps_parallel_batches(self):
        deps = [[], [0], [0], [1, 2]] + [[3] for _ in range(6)] + [[i] for i in range(4, 10)]
        plan, pending = example(deps + [[]], [])
        schedule = controller.Schedule(plan, pending, {})
        schedule.waiting.remove(key(16))  # Independent root on another worker.
        self.assertEqual(schedule.take(16, 1), ("units", [key(0)]))

        plan, pending = example(deps, [])
        schedule = controller.Schedule(plan, pending, {})
        phase, prefix = schedule.take(16, 1)
        self.assertEqual(prefix, [key(n) for n in (0, 1, 2, 3)])
        schedule.accept(phase, prefix, {k: receipt(plan, k) for k in prefix})
        left, right = schedule.take(16, 1)[1], schedule.take(16, 1)[1]
        self.assertTrue(set(left).isdisjoint(right))
        self.assertEqual(set(left + right), set(pending["units"]) - set(prefix))

    def test_partial_narrow_tail_failure_recovers_only_uncheckpointed_units(self):
        plan, pending = example([[], [0], [0], [1, 2]], [[3]])
        github = Actions(plan)
        normal = github.runs
        def runs(*args, **options):
            rows = normal(*args, **options)
            for row in rows:
                if row["id"] == 1001:
                    row["conclusion"] = "failure"
            return rows
        github.runs = runs
        fresh = {key(n): receipt(plan, key(n)) for n in (0, 1, 2)}
        with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), None, 4, 1,
                                  lambda phase: (fresh, None))
        self.assertEqual(github.submitted, [("units", [key(n) for n in range(4)]),
                                            ("units", [key(3)]), ("shards", [0])])

    def test_wide_batches_share_setup_across_more_than_64_children(self):
        plan, pending = example([[] for _ in range(600)], [])
        schedule = controller.Schedule(plan, pending, {})
        assignments = []
        while schedule.waiting:
            phase, group = schedule.take(8, 1, slots=500 - len(assignments))
            self.assertEqual(phase, "units")
            assignments.append(group)
        self.assertEqual(len(assignments), 75)
        self.assertTrue(all(len(group) == 8 for group in assignments))
        self.assertCountEqual([k for group in assignments for k in group], pending["units"])

    def test_many_waiting_successors_do_not_force_single_unit_runners(self):
        roots = 12
        deps = [[] for _ in range(roots)] + [[i % roots] for i in range(120)]
        plan, pending = example(deps, [])
        schedule = controller.Schedule(plan, pending, {})
        for first in range(0, roots, 4):
            self.assertEqual(schedule.take(8, 1, slots=500), ("units", [key(k) for k in range(first, first + 4)]))
        self.assertIsNone(schedule.take(8, 1))

    def test_three_unit_batches_fill_before_dispatch_without_waiting_for_blocked_work(self):
        roots = 8
        deps = [[] for _ in range(roots)] + [[i % roots] for i in range(32)]
        plan, pending = example(deps, [])
        schedule = controller.Schedule(plan, pending, {})
        for group in ([0, 1, 2], [3, 4, 5], [6, 7]):
            self.assertEqual(schedule.take(3, 1), ("units", [key(k) for k in group]))
        self.assertIsNone(schedule.take(3, 1))

    def test_more_than_64_concurrent_children_and_optional_active_bound(self):
        plan, pending = example([[] for _ in range(140)], [[n] for n in range(140)])
        for limit in (None, 7):
            github = Actions(plan, latency=9)
            with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()):
                controller.coordinate(github, controller.Schedule(plan, pending, {}), limit, 1, 3)
            if limit is None:
                self.assertGreater(github.peak, 64)
            else:
                self.assertEqual(github.peak, limit)
            units = [k for phase, rows in github.submitted if phase == "units" for k in rows]
            lanes = [n for phase, rows in github.submitted if phase == "shards" for n in rows]
            self.assertCountEqual(units, list(plan["compiler_dag"]["units"]))
            self.assertCountEqual(lanes, list(range(140)))

    def test_bounded_retries_and_partial_checkpoint_recovery(self):
        plan, pending = example([[], [], [0, 1]], [[0, 1, 2]])
        github = Actions(plan)
        original = github.runs
        def interrupted(*args, **kwargs):
            rows = original(*args, **kwargs)
            for row in rows:
                if row["id"] == 1001:
                    row["conclusion"] = "cancelled"
            return rows
        github.runs = interrupted
        refresh = Mock(return_value=({key(0): receipt(plan, key(0))}, None))
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), None, 8, 1, refresh)
        refresh.assert_called_once_with("units")
        self.assertEqual(github.submitted, [("units", [key(0), key(1), key(2)]),
                                            ("units", [key(1), key(2)]), ("shards", [0])])

    def test_evicted_parent_is_scheduled_again_before_the_child_retry(self):
        plan, pending = example([[], [0]], [[0, 1]])
        github = Actions(plan)
        runs = github.runs

        def evict_parent(*args, **kwargs):
            rows = runs(*args, **kwargs)
            for row in rows:
                if row["id"] == 1001:
                    row["conclusion"] = "failure"
            return rows

        github.runs = evict_parent
        schedule = controller.Schedule(plan, pending, {key(0): receipt(plan, key(0))})
        with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            controller.coordinate(github, schedule, None, 1, 1, lambda phase: ({}, None))
        self.assertEqual(github.submitted, [("units", [key(1)]), ("units", [key(0)]),
                                            ("units", [key(1)]), ("shards", [0])])

    def test_failed_physical_worker_can_have_completed_the_release_artifact(self):
        plan, pending = example([], [[]])
        github = Actions(plan)
        github.runs = Mock(return_value=[github.row(id=1001, display_title="1/shards", status="completed",
                                              conclusion="cancelled")])
        with contextlib.redirect_stdout(io.StringIO()) as output, contextlib.redirect_stderr(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), None, 1, 1,
                                  lambda phase: (None, {"lanes":[]}))
        self.assertEqual(github.submitted, [("shards", [0])])
        self.assertIn("Physical lanes [####################] 1/1 (100.0%)", output.getvalue())

    def test_persistent_failure_lists_exact_runs_and_blocks_downstream(self):
        plan, pending = example([[], [0]], [[0, 1]])
        github = Actions(plan)
        original = github.runs
        github.runs = lambda *a, **kw: [dict(row, conclusion="failure") for row in original(*a, **kw)]
        with self.assertRaisesRegex(RuntimeError, r"1001, 1002, 1003"), contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), None, 1, 1)
        self.assertEqual(github.submitted, [("units", [key(0)])] * 3)

    def test_rejects_omitted_dependencies_duplicate_keys_and_mismatched_receipts(self):
        plan, pending = example([[], [0]], [[0, 1]])
        with self.assertRaises(ValueError):
            controller.Schedule(plan, dict(pending, units=[key(1)]), {})
        with self.assertRaises(ValueError):
            controller.Schedule(plan, dict(pending, units=[key(0)] * 2), {})
        schedule = controller.Schedule(plan, pending, {})
        for rows in [{}, {key(0): receipt(plan, key(1))}, {key(0): dict(receipt(plan, key(0)), sha256="bad")}]:
            with self.assertRaises(ValueError):
                schedule.accept("units", [key(0)], rows)
        with self.assertRaises(ValueError):
            schedule.accept("shards", [0], {"lanes": [False]})

    def test_rejected_batch_leaves_received_units_and_finished_lanes_unchanged(self):
        plan, pending = example([[], []], [[], []])
        schedule = controller.Schedule(plan, pending, {})
        first = {key(0): receipt(plan, key(0))}
        for phase, assignment, result in [
            ("units", [key(0), key(1)], first),
            ("units", [key(1)], first),
            ("shards", [0, 1], {"lanes": [1, 0]}),
            ("shards", [0, 1], {"lanes": [False, 1]}),
            ("shards", [1], {"lanes": [1], "extra": True}),
        ]:
            with self.subTest(phase=phase, result=result), self.assertRaises(ValueError):
                schedule.accept(phase, assignment, result)
            self.assertEqual(schedule.receipts, {})
            self.assertEqual(schedule.finished_lanes, set())
        schedule.accept("units", [key(0)], first)
        schedule.accept("shards", [0, 1], {"lanes": [0, 1]})
        self.assertEqual(schedule.receipts, first)
        self.assertEqual(schedule.finished_lanes, {0, 1})

    def test_invalid_artifact_size_never_reaches_the_receipt_inventory(self):
        plan, pending = example([[]], [])
        schedule = controller.Schedule(plan, pending, {})
        for size in (True, 0, 1 << 64):
            with self.subTest(size=size), self.assertRaisesRegex(ValueError, "receipt"):
                schedule.accept("units", [key(0)], {key(0): dict(receipt(plan, key(0)), bytes=size)})
            self.assertEqual(schedule.receipts, {})

    def test_cycle_fails_without_dispatch(self):
        plan, pending = example([[1], [0]], [[0, 1]])
        with self.assertRaisesRegex(ValueError, "do not admit"):
            controller.coordinate(Actions(plan), controller.Schedule(plan, pending, {}), None, 1, 1)

    def test_pending_run_metadata_can_arrive_after_dispatch(self):
        plan, pending = example([[]], [])
        github = Actions(plan, latency=2)
        listing = github.runs

        def runs(*args, **options):
            return [dict(row, display_title=None) if row["status"] != "completed" else row
                    for row in listing(*args, **options)]

        github.runs = runs
        with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), None, 1, 1)
        self.assertEqual(github.submitted, [("units", [key(0)])])

    def test_completed_run_identity_is_checked_against_exact_run(self):
        plan, pending = example([[]], [])
        for exact_title in ("1/units", "unrelated"):
            with self.subTest(exact_title=exact_title), contextlib.redirect_stdout(io.StringIO()):
                github = Actions(plan)
                github.runs = Mock(return_value=[dict(id=1001, status="completed", display_title=None)])
                github.json = Mock(return_value=github.row(id=1001, status="completed", conclusion="success",
                                                     display_title=exact_title))
                schedule = controller.Schedule(plan, pending, {})
                if exact_title == "1/units":
                    controller.coordinate(github, schedule, None, 1, 1)
                    self.assertEqual(set(schedule.receipts), {key(0)})
                else:
                    with self.assertRaisesRegex(ValueError, "untrusted compiler workflow run 1001"):
                        controller.coordinate(github, schedule, None, 1, 1)
                    self.assertEqual(schedule.receipts, {})
                github.json.assert_called_once_with("actions/runs/1001")


class CheckpointHandoffTests(unittest.TestCase):
    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_dispatch_preserves_named_volume(self):
        import shlex
        import yaml

        action = Path(__file__).resolve().parents[1] / "actions/lean-cache-release-seed/action.yml"
        steps = yaml.safe_load(action.read_text())["runs"]["steps"]
        script = next(s["run"] for s in steps if s.get("env", {}).get("SAVED"))
        env = dict(GITHUB_SHA="a" * 40, GITHUB_RUN_ID="1234", GITHUB_REPOSITORY="owner/repo",
                   GITHUB_REF_NAME="integration-ci-example-tests", MODE="none", INTERVAL="10800", SAVED="2033")
        for volume in ("", "registered-lean-indexed-d0ddddd9143f"):
            with self.subTest(volume=volume):
                result = subprocess.run(["bash", "-eu", "-c", script], capture_output=True, text=True,
                                        env=dict(env, LEAN_CACHE_VOLUME_TEST_ID=volume))
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn("gh run rerun 1234 --repo owner/repo --failed", result.stderr)
                command = result.stderr.split("continue in a new run with ")[1].strip()
                expected = ["gh", "workflow", "run", "ci-publication-verify.yml", "--repo", "owner/repo",
                            "--ref", env["GITHUB_REF_NAME"], "-f", "mode=none", "-f", "checkpoint_run=1234",
                            "-f", "checkpoint_seconds=10800"]
                if volume:
                    expected.extend(["-f", "volume_test_id=" + volume])
                self.assertEqual(shlex.split(command), expected)
        empty = subprocess.run(["bash", "-eu", "-c", script], capture_output=True, text=True,
                               env=dict(env, SAVED="0"))
        self.assertEqual(empty.returncode, 2)
        self.assertNotIn("gh workflow run", empty.stderr)


class GitHubTransportTests(unittest.TestCase):
    def setUp(self):
        self.sleep = self.enterContext(patch.object(controller.time, "sleep"))
        self.enterContext(patch.object(controller.time, "time", return_value=100))
        self.run = self.enterContext(patch.object(controller.subprocess, "run"))
        self.github = object.__new__(controller.GitHub)
        self.github.repo = "owner/repo"

    def rejected(self, status, headers):
        return subprocess.CompletedProcess([], 1, f"HTTP/2.0 {status}\r\n{headers}\r\n{{}}".encode(),
                                           f"gh: request refused (HTTP {status})".encode())

    def jobs_page(self, rows, total, link=""):
        headers = f"Link: {link}\r\n" if link else ""
        body = json.dumps({"total_count": total, "jobs": rows}).encode()
        return subprocess.CompletedProcess([], 0, f"HTTP/2.0 200 OK\r\n{headers}\r\n".encode() + body, b"")

    def test_matrix_jobs_retry_a_later_page_using_quota_headers(self):
        rows = [{"id": n} for n in range(1, 257)]
        endpoint = "repos/owner/repo/actions/runs/91/attempts/1/jobs?per_page=100"
        other = "https://foreign.example/repos/other/repo/actions/runs/92/attempts/2/jobs"
        for status, headers, delay in (
            (403, "X-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 701\r\n", 602),
            (429, "Retry-After: 480\r\n", 480),
        ):
            with self.subTest(status=status), contextlib.redirect_stderr(io.StringIO()):
                self.run.reset_mock()
                self.sleep.reset_mock()
                responses = iter([
                    self.jobs_page(rows[:100], 256, f'<{other}?page=2>; rel="next", <{other}?page=3>; rel="last"'),
                    self.rejected(status, headers),
                    self.jobs_page(rows[100:200], 256, f'<{other}?page=3>; rel="next"'),
                    self.jobs_page(rows[200:], 256, f'<{other}?page=2>; rel="prev"'),
                ])

                def fetch(command, **options):
                    if "--include" not in command:
                        return subprocess.CompletedProcess([], 1, b"[]", b"gh: API rate limit exceeded (HTTP 403)")
                    if self.run.call_count == 3:
                        self.sleep.assert_called_once_with(delay)
                    return next(responses)

                self.run.side_effect = fetch
                self.assertEqual(self.github.jobs(91), rows)
                self.sleep.assert_called_once_with(delay)
                commands = [call.args[0] for call in self.run.call_args_list]
                self.assertEqual([command[-1] for command in commands],
                                 [endpoint, f"{endpoint}&page=2", f"{endpoint}&page=2", f"{endpoint}&page=3"])
                self.assertEqual(commands[1], commands[2])

    def test_matrix_jobs_permission_denial_fails_without_returning_partial_jobs(self):
        endpoint = "repos/owner/repo/actions/runs/91/attempts/1/jobs?per_page=100"
        denial = self.rejected(403, "X-RateLimit-Remaining: 900\r\n")

        def fetch(command, **options):
            if "--include" not in command:
                return subprocess.CompletedProcess([], 1, b"[]", denial.stderr)
            if command[-1] == endpoint:
                return self.jobs_page([{"id": 1}], 2, f'<https://api.github.com/{endpoint}&page=2>; rel="next"')
            return denial

        self.run.side_effect = fetch
        with self.assertRaisesRegex(RuntimeError, "HTTP 403"):
            self.github.jobs(91)
        self.sleep.assert_not_called()
        self.assertEqual([call.args[0][-1] for call in self.run.call_args_list], [endpoint, f"{endpoint}&page=2"])

    def test_matrix_jobs_stop_at_a_full_page_without_next_link(self):
        rows = [{"id": n} for n in range(1, 101)]

        def fetch(command, **options):
            self.run.assert_called_once()
            if "--include" not in command:
                return subprocess.CompletedProcess([], 0, json.dumps([{"total_count": 100, "jobs": rows}]).encode(), b"")
            return self.jobs_page(rows, 100)

        self.run.side_effect = fetch
        self.assertEqual(self.github.jobs(91), rows)
        self.sleep.assert_not_called()

    def test_ordinary_get_honors_rate_reset_and_preserves_binary_body(self):
        archive = b"PK\x03\x04\r\n\r\ncache"
        self.run.side_effect = [
            self.rejected(403, "X-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 500\r\n"),
            subprocess.CompletedProcess([], 0, b"HTTP/2.0 200 OK\r\n\r\n" + archive, b""),
        ]
        api = controller.GitHubAPI("owner/repo")
        self.assertEqual(api.api("actions/artifacts/91/zip"), archive)
        self.sleep.assert_called_once_with(401)
        for call in self.run.call_args_list:
            self.assertIn("--include", call.args[0])

    def test_permission_denial_is_immediate(self):
        self.run.return_value = self.rejected(403, "X-RateLimit-Remaining: 900\r\n")
        with self.assertRaisesRegex(RuntimeError, "HTTP 403"):
            controller.GitHubAPI("owner/repo").api("actions/artifacts/91/zip")
        self.sleep.assert_not_called()


@contextlib.contextmanager
def transport(program, **options):
    actual = subprocess.run
    fake = Mock(**options)
    def run(args, **kwargs):
        return (fake if args[0] == program else actual)(args, **kwargs)
    with patch.object(controller.subprocess, "run", side_effect=run):
        yield fake


class ApiTests(unittest.TestCase):
    def setUp(self):
        ready = Path(__file__).resolve().parents[2] / "Meta/compiler-ready"
        self.enterContext(patch.object(controller, "READY_PROFILE", ready))
        profile = Path(__file__).resolve().parents[2] / "Meta/compiler-matrix-publisher"
        self.enterContext(patch.object(controller, "MATRIX_PROFILE", profile))
        self.github = object.__new__(controller.GitHub)
        self.github.dispatch_profile = ready.parent / "publisher-dispatch"
        self.github.repo = "owner/repo"
        self.github.workflow_id = 74
        self.github.parent = "700"
        self.github.attempt = "2"
        self.github.source = "a" * 40
        self.github.path = "actions/workflows/" + controller.WORKFLOW
        self.github.last_dispatch = 0
        self.github.run_page = {}
        self.row = dict(id=91, workflow_id=74, event="workflow_dispatch", display_title=self.github.title(1, "units"),
                        actor={"login":"github-actions[bot]"}, head_branch="dev",
                        repository={"full_name":"owner/repo"}, head_repository={"full_name":"owner/repo"})

    def page(self, status, etag=None, rows=()):
        headers = f"ETag: {etag}\r\n" if etag else ""
        body = json.dumps({"workflow_runs": list(rows)}).encode() if status == 200 else b""
        return subprocess.CompletedProcess([], int(status != 200),
                                           f"HTTP/2.0 {status}\r\n{headers}\r\n".encode() + body, b"")

    def test_polls_revalidate_the_page_and_return_updated_run_rows(self):
        pending = dict(self.row, status="in_progress")
        done = dict(self.row, status="completed", conclusion="success")
        responses = [self.page(200, 'W/"one"', [pending]), self.page(304),
                     self.page(200, '"two"', [done]), self.page(304, 'W/"two"')]
        with patch.object(controller.subprocess, "run", side_effect=responses) as fetch:
            for row in (pending, pending, done, done):
                self.assertEqual(self.github.runs("t1", all_pages=False), [row])
        commands = [call.args[0] for call in fetch.call_args_list]
        self.assertNotIn("-H", commands[0])
        for command, etag in zip(commands[1:], ['W/"one"', 'W/"one"', '"two"']):
            self.assertIn("If-None-Match: " + etag, command)
            self.assertEqual(command[-1], commands[0][-1])

    def test_changed_filters_pagination_and_absent_validator(self):
        responses = [self.page(200, '"one"', [self.row]), self.page(200, '"two"'),
                     self.page(200, None, []), self.page(200, '"three"', [self.row]),
                     subprocess.CompletedProcess([], 0, b'[{"workflow_runs":[]},{"workflow_runs":[{"id":9}]}]', b"")]
        with patch.object(controller.subprocess, "run", side_effect=responses) as fetch:
            self.assertEqual(self.github.runs("t1", all_pages=False), [self.row])
            self.assertEqual(self.github.runs("t2", all_pages=False), [])
            self.assertEqual(len(self.github.run_page), 1)
            self.assertEqual(self.github.runs("t1", all_pages=False), [])
            self.assertEqual(self.github.run_page, {})
            self.assertEqual(self.github.runs("t1", all_pages=False), [self.row])
            self.assertEqual(self.github.runs("t1"), [{"id": 9}])
        for call in fetch.call_args_list:
            self.assertNotIn("-H", call.args[0])
        self.assertIn("--paginate", fetch.call_args_list[-1].args[0])

    def test_unsolicited_304_and_mismatched_validator_never_supply_stale_rows(self):
        responses = [self.page(304), self.page(200, '"first"', [self.row]),
                     self.page(304, '"other"'), self.page(200, '"last"', [])]
        with patch.object(controller.subprocess, "run", side_effect=responses) as fetch:
            with self.assertRaisesRegex(RuntimeError, "unexpected HTTP 304"):
                self.github.runs(None, all_pages=False)
            self.assertEqual(self.github.runs(None, all_pages=False), [self.row])
            self.assertEqual(self.github.runs(None, all_pages=False), [])
        self.assertNotIn("-H", fetch.call_args_list[-1].args[0])

    def test_unusable_validator_and_oversized_page_still_return_fresh_rows(self):
        for tag, limit in (("*", 4096), ('"one"', 2)):
            with self.subTest(tag=tag), patch.object(controller, "RUN_PAGE_CACHE_LIMIT", limit), \
                    patch.object(controller.subprocess, "run", return_value=self.page(200, tag, [self.row])):
                self.assertEqual(self.github.runs(None, all_pages=False), [self.row])
                self.assertEqual(self.github.run_page, {})

    def test_lost_dispatch_response_recovers_only_matching_bot_run_and_never_reposts(self):
        self.github.json = Mock(side_effect=RuntimeError("connection reset"))
        self.github.runs = Mock(return_value=[dict(self.row, actor={"login":"someone"}), self.row])
        with patch.object(controller.time, "sleep"), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.github.dispatch(1, "units", [key(1)], {}), 91)
        self.assertEqual(self.github.json.call_count, 1)
        self.github.runs.return_value = [self.row, dict(self.row, id=92)]
        with patch.object(controller.time, "sleep"), contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaisesRegex(ValueError, "multiple"):
                self.github.dispatch(1, "units", [key(1)], {})

    def test_uncertain_dispatch_accepts_the_last_poll_or_exhausts_without_reposting(self):
        for last in ([], [self.row]):
            clock = Mock(wraps=controller.time, sleep=Mock())
            with self.subTest(last=last), patch.object(controller, "time", clock):
                self.github.json = Mock(return_value=None)
                self.github.runs = Mock(side_effect=[[], [], [], [], last])
                if last:
                    self.assertEqual(self.github.dispatch(1, "units", [key(1)], {}), 91)
                else:
                    with self.assertRaisesRegex(RuntimeError, "cannot identify the child run"):
                        self.github.dispatch(1, "units", [key(1)], {})
                self.github.json.assert_called_once()
                self.assertEqual(self.github.runs.call_count, 5)
                self.assertEqual([call.args[0] for call in clock.sleep.call_args_list[1:]], [1, 4, 10, 20, 40])

    def test_dispatch_return_run_details_variants(self):
        for response in ({"workflow_run_id":91,"run_url":"example"}, {"run_id":91}, {"id":91}):
            self.github.json = Mock(return_value=response)
            with patch.object(controller.time, "sleep"):
                self.assertEqual(self.github.dispatch(1, "units", [key(1)], {}), 91)
            payload = self.github.json.call_args.kwargs["payload"]
            self.assertEqual(payload["inputs"]["assignment"], json.dumps([key(1)]))
            self.assertTrue(payload["return_run_details"])
            self.assertEqual(payload["ref"], "dev")

    def test_dispatch_large_receipts_by_exact_digest_and_include_headers_in_the_limit(self):
        opaque = base64.b64encode(random.Random(1).randbytes(70_000)).decode()
        rows = {key(1): {"physical": [opaque]}}
        def save(command, **options):
            data = Path(command[-1]).read_bytes()
            self.assertEqual(json.loads(data), rows)
            self.assertEqual(hashlib.sha256(data).hexdigest(), command[-2])
            self.assertEqual(command[-3], "compiler-receipts-put")
        self.github.json = Mock(return_value={"id": 91})
        with transport("node", side_effect=save) as upload:
            self.assertEqual(self.github.dispatch(1, "units", [key(1)], rows), 91)
        upload.assert_called_once()
        payload = self.github.json.call_args.kwargs["payload"]
        self.assertNotIn("receipts", payload["inputs"])
        self.assertEqual(payload["inputs"]["receipt_digest"], upload.call_args.args[0][-2])
        self.assertLessEqual(len(json.dumps(payload).encode()), 65535)

    def test_full_batch_fits_the_actual_dispatch_envelope(self):
        plan, pending = example([[] for _ in range(1_000)], [])
        github = Actions(plan)
        with contextlib.redirect_stdout(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), 1, 1_000, 1)
        assignment = github.submitted[0][1]
        self.assertEqual(len(assignment), 940)
        with (patch.object(self.github, "json", return_value={"id": 91}) as api,
              patch.object(controller, "INLINE_RECEIPT_LIMIT", 1),
              transport("node")):
            self.github.dispatch(1, "units", assignment, {})
        payload = api.call_args.kwargs["payload"]
        self.assertIn("receipt_digest", payload["inputs"])
        self.assertLessEqual(len(json.dumps(payload).encode()), controller.DISPATCH_INPUT_LIMIT)

    def test_classifier_failure_after_post_only_observes_the_child(self):
        result = subprocess.CompletedProcess([], 1, b"HTTP/2 429\r\n\r\n", b"")
        with (transport("gh", return_value=result) as send,
              patch.object(controller, "dispatch_classifier", return_value="/missing/chrono-ci"),
              patch.object(self.github, "runs", return_value=[self.row]) as observe,
              patch.object(controller.time, "sleep")):
            self.assertEqual(self.github.submit({}, title=self.row["display_title"]), 91)
        send.assert_called_once()
        observe.assert_called_once()

    def test_dispatch_rate_reset_retries_rejections_without_looking_for_phantom_runs(self):
        rejected = subprocess.CompletedProcess([], 1, b"HTTP/2.0 403 Forbidden\r\nX-RateLimit-Remaining: 0\r\n"
                                              b"X-RateLimit-Reset: 500\r\n\r\n{}", b"HTTP 403: API rate limit exceeded")
        accepted = subprocess.CompletedProcess([], 0, b'HTTP/2.0 200 OK\r\n\r\n{"id":91}', b'')
        self.github.runs = Mock(side_effect=AssertionError("rejection cannot have created a child"))
        with patch.object(controller.time, "sleep") as sleep, patch.object(controller.time, "time", return_value=100), \
                transport("gh", side_effect=[rejected, accepted]):
            self.assertEqual(self.github.dispatch(1, "units", [key(1)], {}), 91)
        sleep.assert_any_call(401)
        with patch.object(controller.time, "sleep"), transport("gh", return_value=rejected), \
                self.assertRaises(controller.DispatchRejected):
            self.github.dispatch(1, "units", [key(1)], {})
        self.github.runs.assert_not_called()

    def test_truncated_dispatch_rejection_uses_response_headers(self):
        for status, limited in ((403, False), (422, False), (403, True), (429, True)):
            with self.subTest(status=status, limited=limited):
                retry = "Retry-After: 17\r\n" if limited else ""
                headers = f"HTTP/2.0 {status}\r\n{retry}X-GitHub-Request-Id: A:B\r\n\r\n"
                response = subprocess.CompletedProcess([], 1, headers.encode(), b"unexpected end of JSON input")
                accepted = subprocess.CompletedProcess([], 0, b'HTTP/2.0 200 OK\r\n\r\n{"id":91}', b'')
                with (transport("gh", side_effect=[response, accepted]) as run,
                      patch.object(controller.time, "sleep") as sleep,
                      patch.object(self.github, "runs") as observe,
                      contextlib.redirect_stderr(io.StringIO()) as log):
                    if limited:
                        self.assertEqual(self.github.dispatch(1, "units", [key(1)], {}), 91)
                        sleep.assert_any_call(17)
                        self.assertEqual(run.call_args_list[0], run.call_args_list[1])
                        self.assertIn("Retry-After: 17", log.getvalue())
                        self.assertIn("A:B", log.getvalue())
                    else:
                        with self.assertRaisesRegex(controller.DispatchRejected, f"HTTP {status}.*A:B"):
                            self.github.dispatch(1, "units", [key(1)], {})
                        run.assert_called_once()
                    observe.assert_not_called()

    def test_large_matrix_uploads_one_deduplicated_manifest_by_digest(self):
        opaque = base64.b64encode(random.Random(1).randbytes(70_000)).decode()
        rows = {key(1): {"physical": [opaque]}}
        assignments = [(batch, "shards", [batch], rows) for batch in range(1, 257)]
        def save(digest, path):
            data = path.read_bytes()
            manifest = json.loads(data)
            self.assertEqual(data, json.dumps(manifest, separators=(",", ":"), sort_keys=True).encode("ascii"))
            self.assertEqual(len(manifest["batches"]), 256)
            self.assertEqual(manifest["receipts"], rows)
            self.assertEqual(data.count(opaque.encode()), 1)
            for batch, phase, values, _ in assignments:
                self.assertEqual(manifest["batches"][str(batch)],
                                 dict(phase=phase, assignment=values, receipts=[key(1)]))
            self.assertEqual(hashlib.sha256(data).hexdigest(), digest)
            with patch.object(controller.subprocess, "run") as run:
                original_upload(digest, path)
                run.assert_called_once_with(["node", ".github/actions/lean-cache-shards/run.mjs",
                                             "compiler-receipts-put", digest, str(path)], check=True)
        original_upload = controller.upload_matrix
        self.github.json = Mock(return_value={"id": 91})
        with patch.object(controller, "upload_matrix", side_effect=save) as upload:
            self.assertEqual(self.github.dispatch_group(assignments), 91)
        upload.assert_called_once()
        self.github.json.assert_called_once()
        payload = self.github.json.call_args.kwargs["payload"]
        self.assertEqual(json.loads(payload["inputs"]["assignment"]),
                         [{"batch": n, "phase": "shards"} for n in range(1, 257)])
        self.assertEqual(payload["inputs"]["bundle"], "sha256:" + upload.call_args.args[0])
        self.assertLessEqual(len(json.dumps(payload).encode()), controller.DISPATCH_INPUT_LIMIT)

    def test_matrix_rejects_duplicate_batches_and_conflicting_receipts_before_dispatch(self):
        first = (1, "units", [key(1)], {key(0): {"bytes": 1}})
        self.github.json = Mock()
        for invalid in ([], [first] * 257, [first, first], [first, (2, "shards", [0], {key(0): {"bytes": 2}})]):
            with self.subTest(size=len(invalid)), self.assertRaises(ValueError):
                self.github.dispatch_group(invalid)
        self.github.json.assert_not_called()

    def test_inlines_exactly_fitting_matrix_or_uses_one_shared_cache_entry(self):
        plan, _ = example([[]], [])
        receipts = {key(0): receipt(plan, key(0))}
        group = [(8, "units", [key(1)], receipts), (9, "shards", [0], {})]
        self.github.json = Mock(return_value={"id": 91})
        with patch.object(controller.time, "sleep"):
            self.github.dispatch_group(group)
        payload = self.github.json.call_args.kwargs["payload"]
        inputs = payload["inputs"]
        self.assertEqual(inputs["batch"], "8")
        self.assertEqual(json.loads(inputs["assignment"]), [
            {"batch": 8, "phase": "units"}, {"batch": 9, "phase": "shards"}])
        self.assertEqual(inputs["source"], self.github.source)
        decoded = json.loads(gzip.decompress(base64.b64decode(inputs["bundle"])))
        self.assertEqual(decoded, dict(receipts=receipts, batches={
            "8": dict(phase="units", assignment=[key(1)], receipts=[key(0)]),
            "9": dict(phase="shards", assignment=[0], receipts=[])}))
        size = len(json.dumps(payload).encode())
        with (patch.object(controller.time, "sleep"), patch.object(controller, "upload_matrix") as upload,
              patch.object(controller, "DISPATCH_INPUT_LIMIT", size)):
            self.github.dispatch_group(group)
            upload.assert_not_called()
            self.assertEqual(self.github.json.call_args.kwargs["payload"], payload)
        with (patch.object(controller.time, "sleep"), patch.object(controller, "upload_matrix") as upload,
              patch.object(controller, "DISPATCH_INPUT_LIMIT", size - 1)):
            self.github.dispatch_group(group)
            upload.assert_called_once()
            self.assertEqual(self.github.json.call_args.kwargs["payload"]["inputs"]["bundle"],
                             "sha256:" + upload.call_args.args[0])

    def test_oversized_assignment_fails_before_upload_or_dispatch(self):
        with (patch.object(controller, "upload_matrix") as upload, patch.object(self.github, "json") as api,
              self.assertRaisesRegex(ValueError, "exceeds the workflow dispatch limit")):
            self.github.dispatch(1, "units", [key(i) for i in range(1000)], {})
        upload.assert_not_called()
        api.assert_not_called()

    def test_dispatch_encodes_receipts_and_preserves_large_assignment_fallback(self):
        plan, _ = example([[]], [])
        receipts = {key(0): receipt(plan, key(0))}
        with patch.object(self.github, "json", return_value={"id": 91}) as api:
            self.github.dispatch(1, "units", [key(1)], receipts)
        inputs = api.call_args.kwargs["payload"]["inputs"]
        self.assertEqual(json.loads(gzip.decompress(base64.b64decode(inputs["receipts"]))), receipts)
        limit = len(json.dumps(api.call_args.kwargs["payload"]).encode()) - 1
        with (patch.object(controller, "DISPATCH_INPUT_LIMIT", limit),
              transport("node") as upload,
              patch.object(self.github, "json", return_value={"id": 91}) as api,
              patch.object(controller.time, "sleep")):
            self.github.dispatch(1, "units", [key(1)], receipts)
        oversized = api.call_args.kwargs["payload"]["inputs"]
        self.assertNotIn("receipts", oversized)
        self.assertEqual(oversized["receipt_digest"], upload.call_args.args[0][-2])

    def test_artifact_is_bound_to_exact_child_digest_and_result_member(self):
        archive = io.BytesIO()
        with zipfile.ZipFile(archive, "w") as z:
            z.writestr("result.json", json.dumps({"lanes":[0]}))
        raw = archive.getvalue()
        row = dict(id=133, name="compiler-result-2-1", expired=False, workflow_run={"id":91},
                   digest="sha256:" + hashlib.sha256(raw).hexdigest())
        self.github.api = Mock(return_value=raw)
        self.github.json = Mock(return_value={"artifacts":[row]})
        self.assertEqual(self.github.result(91, 1), {"lanes":[0]})
        self.assertIn("actions/runs/91/artifacts?", self.github.json.call_args.args[0])
        self.github.json = Mock(side_effect=[{"artifacts":[]}, {"artifacts":[row]}])
        with patch.object(controller.time, "sleep"):
            self.assertEqual(self.github.result(91, 1), {"lanes":[0]})
        self.github.json = Mock()
        # Older run-scoped responses can omit the redundant workflow_run field.
        self.github.json.return_value = {"artifacts":[{k:v for k,v in row.items() if k != "workflow_run"}]}
        self.assertEqual(self.github.result(91, 1), {"lanes":[0]})
        for invalid in (dict(row, expired=True), dict(row, workflow_run={"id":92}), dict(row, digest=key(0))):
            self.github.json.return_value = {"artifacts":[invalid]}
            with self.assertRaises(ValueError):
                self.github.result(91, 1)

    def test_only_missing_artifacts_are_retried_before_download(self):
        row = dict(id=133, name="compiler-result-2-1", expired=False)
        self.github.api = Mock()
        for rows, calls in [([], 4), ([row, row], 1), ([dict(row, expired=True)], 1)]:
            self.github.json = Mock(return_value={"artifacts": rows})
            with patch.object(controller.time, "sleep"), self.assertRaises(ValueError):
                self.github.result(91, 1)
            self.assertEqual(self.github.json.call_count, calls)
            self.github.api.assert_not_called()

    def test_reads_recover_from_timeout_and_recent_404_without_dispatch(self):
        args = ["gh", "api"]
        events = [subprocess.TimeoutExpired(args, 120),
                  subprocess.CompletedProcess(args, 1, b"", b"gh: Not Found (HTTP 404)"),
                  subprocess.CompletedProcess(args, 0, b'{"id":91}', b"")]
        with patch.object(controller.subprocess, "run", side_effect=events) as call, patch.object(controller.time, "sleep"):
            self.assertEqual(self.github.json("actions/runs/91"), {"id":91})
        self.assertEqual(call.call_count, 3)
        self.assertTrue(all("POST" not in c.args[0] for c in call.call_args_list))

    def test_cli_dial_timeout_retries_reads_and_recovers_dispatch_by_identity(self):
        message = b'Get "https://api.github.com": dial tcp 140.82.114.5:443: i/o timeout'
        timeout = subprocess.CompletedProcess([], 1, b"", message)
        success = subprocess.CompletedProcess([], 0, json.dumps({"workflow_runs": [self.row]}).encode(), b"")
        with (patch.object(controller.subprocess, "run", side_effect=[timeout, success]) as call,
              patch.object(controller.time, "sleep") as pause):
            self.assertEqual(self.github.runs(None, all_pages=False), [self.row])
            self.assertEqual(call.call_args_list[0], call.call_args_list[1])
            pause.assert_called_once_with(1)
        with patch.object(controller.subprocess, "run", return_value=timeout) as call, patch.object(controller.time, "sleep"):
            with self.assertRaisesRegex(RuntimeError, "i/o timeout"):
                self.github.runs(None, all_pages=False)
            self.assertEqual(call.call_count, 4)
        real_run = subprocess.run
        def timeout_for_gh(args, **options):
            return timeout if args[0] == "gh" else real_run(args, **options)
        with (patch.object(controller.subprocess, "run", side_effect=timeout_for_gh) as call,
              patch.object(self.github, "runs", return_value=[self.row]),
              patch.object(controller.time, "sleep")):
            self.assertEqual(self.github.dispatch(1, "units", [key(1)], {}), 91)
            self.assertEqual(sum(c.args[0][0] == "gh" for c in call.call_args_list), 1)

    def test_wrong_repository_event_or_workflow_rejected(self):
        for field, value in (("workflow_id",75), ("event","push"), ("head_branch","feature"),
                             ("actor", None), ("head_repository", {"full_name":"other/repo"}),
                             ("head_repository", None), ("display_title","other")):
            with self.subTest(field=field):
                self.github.json = Mock(return_value=None)
                self.github.runs = Mock(side_effect=[[dict(self.row, **{field:value})], [self.row]])
                with patch.object(controller.time, "sleep"):
                    self.assertEqual(self.github.dispatch(1, "units", [key(1)], {}), 91)
                self.assertEqual(self.github.runs.call_count, 2)
                self.github.json.assert_called_once()


if __name__ == "__main__":
    unittest.main()
