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


class Actions:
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
        return dict(id=run, display_title=self.title(min(matrix), "matrix"),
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

    def matches(self, row, title):
        return row["display_title"] == title

    def result(self, run, batch):
        self.accepted.append((run, batch))
        phase, assignment, _ = self.matrices[run][batch]
        if phase == "shards":
            return {"lanes": assignment}
        return {k: receipt(self.plan, k) for k in assignment}


class ScheduleTests(unittest.TestCase):
    def test_progress_uses_planned_shards_and_verified_results(self):
        plan, pending = example([[], [0]], [[0], [1], []])
        plan["lanes"] = [["0", "1"], ["2"]]
        plan["shards"]["inherited"] = {"members": []}
        pending.update(lanes=[0], lane_units={"0": [key(0), key(1)]})
        schedule = controller.Schedule(plan, pending, {key(0): receipt(plan, key(0))})
        log = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(log):
            summary = Path(tmp) / "summary"
            with patch.dict(controller.os.environ, GITHUB_STEP_SUMMARY=str(summary)):
                schedule.report_progress()
                phase, values = schedule.take(1, 1)
                schedule.report_progress()
                schedule.accept(phase, values, {key(1): receipt(plan, key(1))})
                phase, values = schedule.take(1, 1)
                schedule.report_progress()
                schedule.accept(phase, values, {"lanes": values})
                schedule.report_progress(summary=True)
            self.assertIn("4/4 (100.0%)", summary.read_text())
        rows = log.getvalue().splitlines()
        self.assertEqual(len(rows), 3)
        self.assertIn("2/4 (50.0%) | Compiler units ready for this attempt 1/2 (50.0%)", rows[0])
        self.assertIn("2/4 (50.0%) | Compiler units ready for this attempt 2/2 (100.0%)", rows[1])
        self.assertIn("4/4 (100.0%)", rows[2])

    def test_progress_for_empty_work_and_nearly_complete_large_plans(self):
        self.assertEqual(controller.progress_ratio(0, 0), "0/0 (no work)")
        self.assertEqual(controller.progress_ratio(9999, 10000), "9999/10000 (99.9%)")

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
        self.assertEqual(set(schedule.assignment_receipts("units", [key(1), key(2)])), {key(0), key(1)})
        schedule.accept("units", [key(2), key(3)], {k: receipt(plan, k) for k in (key(2), key(3))})
        self.assertEqual(set(schedule.assignment_receipts("shards", [0])), {key(0), key(1), key(2), key(3)})

    def test_one_inventory_refresh_recovers_a_wave_of_failed_children(self):
        plan, pending = example([[], [], []], [])
        github = Actions(plan)
        github.conclusions = {batch: "failure" for batch in (1, 2, 3)}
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

    def test_full_matrices_and_immediate_tail_can_use_all_runner_slots(self):
        plan, pending = example([[] for _ in range(600)], [])
        for limit, sizes in [(None, [256, 256, 88]), (500, [256, 244, 100])]:
            with self.subTest(limit=limit), contextlib.redirect_stdout(io.StringIO()):
                github = Actions(plan)
                github.jobs = Mock(wraps=github.jobs)
                controller.coordinate(github, controller.Schedule(plan, pending, {}), limit, 1, 1)
                self.assertEqual([len(matrix) for matrix in github.matrices.values()], sizes)
                self.assertEqual(github.peak, limit or 600)
                self.assertEqual(github.jobs.call_count, len(sizes))
                self.assertEqual(len(set(github.accepted)), 600)

    def test_dependents_start_while_slow_siblings_in_the_same_matrix_run(self):
        plan, pending = example([[], [], [], [0], [2]], [])
        github = Actions(plan)
        github.delays[2] = 5
        with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), 3, 1, 1)
        self.assertEqual([list(matrix) for matrix in github.matrices.values()], [[1, 2, 3], [4, 5]])
        self.assertEqual(github.dispatched_at[4], 1)
        self.assertEqual(github.dispatched_at[5], 1)
        self.assertEqual(github.receipts[4], {key(0): receipt(plan, key(0))})
        self.assertEqual(github.receipts[5], {key(2): receipt(plan, key(2))})

    def test_missing_job_and_failed_job_retry_without_repeating_successful_or_running_siblings(self):
        plan, pending = example([[], [], [], []], [])
        github = Actions(plan)
        github.delays[3] = 4
        github.conclusions[1] = "failure"
        github.missing_jobs.add(4)
        refresh = Mock(return_value=({}, None))
        with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), 4, 1, 1, refresh)
        self.assertEqual([list(matrix) for matrix in github.matrices.values()], [[1, 2, 3, 4], [5], [6]])
        self.assertEqual(github.submitted[4:], [("units", [key(0)]), ("units", [key(3)])])
        self.assertEqual(github.dispatched_at[5], 1)
        self.assertEqual(github.dispatched_at[6], 4)
        self.assertEqual(refresh.call_count, 2)
        self.assertEqual(len(github.accepted), 4)

    def test_jobs_must_belong_to_the_exact_verified_run_and_have_unique_names(self):
        plan, pending = example([[]], [])
        row = dict(run_id=1001, name="compiler batch 1", status="completed", conclusion="success")
        for jobs in ([row, row], [dict(row, run_id=9999)], [dict(row, run_attempt=2)]):
            with self.subTest(jobs=jobs), contextlib.redirect_stdout(io.StringIO()):
                github = Actions(plan)
                github.jobs = Mock(return_value=jobs)
                with self.assertRaisesRegex(ValueError, "untrusted job"):
                    controller.coordinate(github, controller.Schedule(plan, pending, {}), 1, 1, 1)
                self.assertEqual(github.accepted, [])

    def test_bounded_retries_and_partial_checkpoint_recovery(self):
        plan, pending = example([[], [], [0, 1]], [[0, 1, 2]])
        github = Actions(plan)
        github.conclusions[1] = "cancelled"
        refresh = Mock(return_value=({key(0): receipt(plan, key(0))}, None))
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            controller.coordinate(github, controller.Schedule(plan, pending, {}), None, 8, 1, refresh)
        refresh.assert_called_once_with("units")
        self.assertEqual(github.submitted, [("units", [key(0), key(1), key(2)]),
                                            ("units", [key(1), key(2)]), ("shards", [0])])

    def test_evicted_parent_is_scheduled_again_before_the_child_retry(self):
        plan, pending = example([[], [0]], [[0, 1]])
        github = Actions(plan)
        github.conclusions[1] = "failure"
        schedule = controller.Schedule(plan, pending, {key(0): receipt(plan, key(0))})
        with patch.object(controller.time, "sleep"), contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            controller.coordinate(github, schedule, None, 1, 1, lambda phase: ({}, None))
        self.assertEqual(github.submitted, [("units", [key(1)]), ("units", [key(0)]),
                                            ("units", [key(1)]), ("shards", [0])])

    def test_failed_physical_worker_can_have_completed_the_release_artifact(self):
        plan, pending = example([], [[]])
        github = Actions(plan)
        github.conclusions[1] = "cancelled"
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            schedule = controller.Schedule(plan, pending, {})
            controller.coordinate(github, schedule, None, 1, 1, lambda phase: (None, {"lanes":[]}))
        self.assertEqual(github.submitted, [("shards", [0])])
        self.assertEqual(schedule.unfinished_lanes, set())

    def test_persistent_failure_lists_exact_runs_and_blocks_downstream(self):
        plan, pending = example([[], [0]], [[0, 1]])
        github = Actions(plan)
        github.conclusions = {batch: "failure" for batch in (1, 2, 3)}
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
        for exact_title in ("1/matrix", "unrelated"):
            with self.subTest(exact_title=exact_title), contextlib.redirect_stdout(io.StringIO()):
                github = Actions(plan)
                github.delays[1] = 0
                github.runs = Mock(return_value=[dict(id=1001, status="completed", display_title=None)])
                github.json = Mock(return_value=dict(id=1001, status="completed", conclusion="success",
                                                     display_title=exact_title))
                schedule = controller.Schedule(plan, pending, {})
                if exact_title == "1/matrix":
                    controller.coordinate(github, schedule, None, 1, 1)
                    self.assertEqual(set(schedule.receipts), {key(0)})
                else:
                    with self.assertRaisesRegex(ValueError, "untrusted compiler workflow run 1001"):
                        controller.coordinate(github, schedule, None, 1, 1)
                    self.assertEqual(schedule.receipts, {})
                    self.assertEqual(github.accepted, [])
                github.json.assert_called_once_with("actions/runs/1001")


class ApiTests(unittest.TestCase):
    def setUp(self):
        self.github = object.__new__(controller.GitHub)
        self.github.repo = "owner/repo"
        self.github.workflow_id = 74
        self.github.parent = "700"
        self.github.attempt = "2"
        self.github.source = "a" * 40
        self.github.path = "actions/workflows/" + controller.WORKFLOW
        self.github.last_dispatch = 0
        self.row = dict(id=91, workflow_id=74, event="workflow_dispatch", display_title=self.github.title(1, "matrix"),
                        actor={"login":"github-actions[bot]"}, head_branch="dev",
                        repository={"full_name":"owner/repo"}, head_repository={"full_name":"owner/repo"})

    def test_lost_dispatch_response_recovers_only_matching_bot_run_and_never_reposts(self):
        self.github.json = Mock(side_effect=RuntimeError("connection reset"))
        self.github.runs = Mock(return_value=[dict(self.row, actor={"login":"someone"}), self.row])
        with patch.object(controller.time, "sleep"), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.github.dispatch_group([(1, "units", [key(1)], {})]), 91)
        self.assertEqual(self.github.json.call_count, 1)
        self.github.runs.return_value = [self.row, dict(self.row, id=92)]
        with patch.object(controller.time, "sleep"), contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaisesRegex(ValueError, "multiple"):
                self.github.dispatch_group([(1, "units", [key(1)], {})])

    def test_dispatch_return_run_details_variants(self):
        for response in ({"workflow_run_id":91,"run_url":"example"}, {"run_id":91}, {"id":91}):
            self.github.json = Mock(return_value=response)
            with patch.object(controller.time, "sleep"):
                self.assertEqual(self.github.dispatch_group([(1, "units", [key(1)], {})]), 91)
            payload = self.github.json.call_args.kwargs["payload"]
            self.assertEqual(json.loads(payload["inputs"]["assignment"]), [{"batch": 1, "phase": "units"}])
            self.assertEqual(payload["inputs"]["phase"], "matrix")
            self.assertTrue(payload["return_run_details"])
            self.assertEqual(payload["ref"], "dev")

    def test_large_matrix_uploads_one_deduplicated_manifest_by_digest(self):
        opaque = base64.b64encode(random.Random(1).randbytes(70_000)).decode()
        rows = {key(1): {"physical": [opaque]}}
        assignments = [(batch, "shards", [batch], rows) for batch in range(1, 257)]
        def save(command, **options):
            data = Path(command[-1]).read_bytes()
            manifest = json.loads(data)
            self.assertEqual(len(manifest["batches"]), 256)
            self.assertEqual(manifest["receipts"], rows)
            self.assertEqual(data.count(opaque.encode()), 1)
            for batch, phase, values, _ in assignments:
                self.assertEqual(manifest["batches"][str(batch)],
                                 dict(phase=phase, assignment=values, receipts=[key(1)]))
            self.assertEqual(hashlib.sha256(data).hexdigest(), command[-2])
            self.assertEqual(command[-3], "compiler-receipts-put")
        self.github.json = Mock(return_value={"id": 91})
        with patch.object(controller.subprocess, "run", side_effect=save) as upload:
            self.assertEqual(self.github.dispatch_group(assignments), 91)
        upload.assert_called_once()
        self.github.json.assert_called_once()
        payload = self.github.json.call_args.kwargs["payload"]
        self.assertEqual(json.loads(payload["inputs"]["assignment"]),
                         [{"batch": n, "phase": "shards"} for n in range(1, 257)])
        self.assertEqual(payload["inputs"]["bundle"], "sha256:" + upload.call_args.args[0][-2])
        self.assertLessEqual(len(json.dumps(payload).encode()), controller.DISPATCH_INPUT_LIMIT)

    def test_matrix_rejects_duplicate_batches_and_conflicting_receipts_before_dispatch(self):
        first = (1, "units", [key(1)], {key(0): {"bytes": 1}})
        self.github.json = Mock()
        for invalid in ([], [first] * 257, [first, first], [first, (2, "shards", [0], {key(0): {"bytes": 2}})]):
            with self.subTest(size=len(invalid)), self.assertRaises(ValueError):
                self.github.dispatch_group(invalid)
        self.github.json.assert_not_called()

    def test_all_jobs_on_attempt_one_use_complete_pages(self):
        jobs = [{"id": n, "name": f"Batch {n}"} for n in range(1, 257)]
        self.github.json = Mock(return_value=[{"jobs": jobs[:100]}, {"jobs": jobs[100:200]}, {"jobs": jobs[200:]}])
        self.assertEqual(self.github.jobs(91), jobs)
        self.github.json.assert_called_once_with("actions/runs/91/attempts/1/jobs?per_page=100", pages=True)

    def test_dispatch_rate_reset_retries_rejections_without_looking_for_phantom_runs(self):
        rejected = subprocess.CompletedProcess([], 1, b"HTTP/2.0 403 Forbidden\r\nX-RateLimit-Remaining: 0\r\n"
                                              b"X-RateLimit-Reset: 500\r\n\r\n{}", b"HTTP 403: API rate limit exceeded")
        accepted = subprocess.CompletedProcess([], 0, b'HTTP/2.0 200 OK\r\n\r\n{"id":91}', b'')
        self.github.runs = Mock(side_effect=AssertionError("rejection cannot have created a child"))
        with patch.object(controller.time, "sleep") as sleep, patch.object(controller.time, "time", return_value=100), \
                patch.object(controller.subprocess, "run", side_effect=[rejected, accepted]):
            self.assertEqual(self.github.dispatch_group([(1, "units", [key(1)], {})]), 91)
        sleep.assert_any_call(401)
        with patch.object(controller.time, "sleep"), patch.object(controller.subprocess, "run", return_value=rejected), \
                self.assertRaises(controller.DispatchRejected):
            self.github.dispatch_group([(1, "units", [key(1)], {})])
        self.github.runs.assert_not_called()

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
        with (patch.object(controller.time, "sleep"), patch.object(controller.subprocess, "run") as upload,
              patch.object(controller, "DISPATCH_INPUT_LIMIT", size)):
            self.github.dispatch_group(group)
            upload.assert_not_called()
            self.assertEqual(self.github.json.call_args.kwargs["payload"], payload)
        with (patch.object(controller.time, "sleep"), patch.object(controller.subprocess, "run") as upload,
              patch.object(controller, "DISPATCH_INPUT_LIMIT", size - 1)):
            self.github.dispatch_group(group)
            upload.assert_called_once()
            self.assertEqual(self.github.json.call_args.kwargs["payload"]["inputs"]["bundle"],
                             "sha256:" + upload.call_args.args[0][-2])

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

    def test_reads_recover_from_timeout_and_recent_404_without_dispatch(self):
        args = ["gh", "api"]
        events = [subprocess.TimeoutExpired(args, 120),
                  subprocess.CompletedProcess(args, 1, b"", b"gh: Not Found (HTTP 404)"),
                  subprocess.CompletedProcess(args, 0, b'{"id":91}', b"")]
        with patch.object(controller.subprocess, "run", side_effect=events) as call, patch.object(controller.time, "sleep"):
            self.assertEqual(self.github.json("actions/runs/91"), {"id":91})
        self.assertEqual(call.call_count, 3)
        self.assertTrue(all("POST" not in c.args[0] for c in call.call_args_list))

    def test_wrong_repository_event_or_workflow_rejected(self):
        for field, value in (("workflow_id",75), ("event","push"), ("head_branch","feature"),
                             ("actor", None), ("head_repository", {"full_name":"other/repo"}),
                             ("head_repository", None), ("display_title","other")):
            with self.subTest(field=field):
                self.assertFalse(self.github.matches(dict(self.row, **{field:value}), self.row["display_title"]))


if __name__ == "__main__":
    unittest.main()
