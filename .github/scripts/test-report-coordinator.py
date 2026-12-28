"""Check report dispatch identities and the number of occupied worker slots."""

import contextlib
from http.client import RemoteDisconnected
import io
import json
import unittest
from pathlib import Path
import os
import subprocess
import sys
import tempfile
from unittest.mock import ANY, Mock, patch

import report_coordinator as coordinator


@contextlib.contextmanager
def dispatch_transport(response):
    actual = subprocess.run
    send = Mock(return_value=response)
    def run(args, **options):
        return (send if args[0] == "gh" else actual)(args, **options)
    profile = Path(__file__).resolve().parents[2] / "Meta/publisher-dispatch"
    with (patch.object(coordinator.Dispatch, "dispatch_profile", profile),
          patch.object(coordinator.subprocess, "run", side_effect=run)):
        yield send


class CoordinatorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if "TRURETURING_REPORT_DISPATCH" not in os.environ:
            profile = Path(__file__).resolve().parents[2] / "Meta/report-publisher-facts"
            tool = "trureturing-compiled-judge-runtime"
            env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
                       MISE_CEILING_PATHS=str(profile.parent), MISE_TRUSTED_CONFIG_PATHS=str(profile))
            reader = subprocess.check_output(["mise", "-q", "-C", profile, "exec", "http:" + tool,
                                              "--", "/usr/bin/which", tool], env=env, text=True).strip()
            cls.enterClassContext(patch.dict(os.environ, TRURETURING_REPORT_DISPATCH=reader))
        from restore_report_progress import _archive_checks
        runtime = os.environ["TRURETURING_REPORT_DISPATCH"]
        cls.enterClassContext(patch.dict(os.environ, TRURETURING_REPORT_SESSION=runtime))
        cls.reader = staticmethod(_archive_checks(runtime))

    def test_limited_observation_resumes_after_reset_without_losing_the_assignment(self):
        reads = []
        limits = [RuntimeError("gh: API rate limit exceeded for installation. (HTTP 403)"),
                  subprocess.CalledProcessError(1, ["gh", "api"], stderr="HTTP 429")]
        def inventory(slots, occupied):
            reads.append((slots, occupied))
            if limits:
                raise limits.pop(0)
            return ["ready"]
        with (patch.object(coordinator.subprocess, "check_output", side_effect=[b'{"remaining":0,"reset":800}',
                                                                                subprocess.TimeoutExpired("gh", 30)]),
              patch.object(coordinator.time, "time", return_value=100), patch.object(coordinator.time, "sleep") as sleep):
            self.assertEqual(coordinator.retry_observation(inventory, 3, {"assigned"}), ["ready"])
        self.assertEqual(reads, [(3, {"assigned"})] * 3)
        self.assertEqual([call.args[0] for call in sleep.call_args_list], [701, 120])
        with patch.object(coordinator.time, "sleep") as sleep, self.assertRaisesRegex(RuntimeError, "permission"):
            coordinator.retry_observation(Mock(side_effect=RuntimeError("permission denied (HTTP 403)")))
        sleep.assert_not_called()

    def test_rejected_download_retries_the_same_observation_with_a_bound(self):
        error = subprocess.CalledProcessError(1, ["GitHub", "GET"], stderr="HTTP 618:")
        reads = Mock(side_effect=[error, "ready"], __name__="discover")
        with patch.object(coordinator.time, "sleep") as sleep:
            self.assertEqual(coordinator.retry_observation(reads, 1, {"busy"}), "ready")
        self.assertEqual([call.args for call in reads.call_args_list], [(1, {"busy"})] * 2)
        sleep.assert_called_once_with(5)
        reads.side_effect = error
        with patch.object(coordinator.time, "sleep") as sleep, self.assertRaises(subprocess.CalledProcessError):
            coordinator.retry_observation(reads)
        self.assertEqual(sleep.call_count, 5)

    def test_report_inventory_uses_only_the_coordinator_retry_budget(self):
        import report_progress as progress

        dispatch = Mock()
        dispatch.children.return_value = []
        key = "b" * 64
        targets = {"D5.A": dict(key=key, report_inputs=["D5.A"])}
        failure = RemoteDisconnected("Remote end closed connection without response")
        first_page = json.dumps({"actions_caches": [{"key": "", "created_at": "now"}] * 100}).encode()
        for units in (False, True):
            with self.subTest(units=units):
                remote = progress.Remote(progress.ROOT, kind="report", deadline=900)
                remote.http.token = "test-token"
                state = "_report_unit_listing" if units else "_report_cache_listing"
                prior_state = (0, None, {})
                setattr(remote, state, prior_state)
                unit_rows = {"unit": {"id": key}} if units else None

                def discover(*_):
                    return progress.wave_evidence({}, targets, {}, remote, None, unit_rows=unit_rows)

                def open_page(request, *, timeout):
                    if request.full_url.endswith("&page=2"):
                        raise failure
                    return io.BytesIO(first_page)

                with (patch.object(remote.http.opener, "open", side_effect=open_page) as request,
                      patch.object(coordinator.time, "monotonic", return_value=100),
                      patch.object(coordinator.time, "sleep") as sleep,
                      self.assertRaises(progress.host.GitHubCommandError) as raised):
                    coordinator.supervise(dispatch, "a" * 40, 1, discover, Mock(), lambda: False)
                self.assertIs(raised.exception.__cause__, failure)
                self.assertIs(getattr(remote, state), prior_state)
                self.assertEqual([c.args[0].full_url.rsplit("&page=", 1)[-1] for c in request.call_args_list],
                                 ["1", "2"] * 6)
                self.assertEqual([c.args[0] for c in sleep.call_args_list], [5, 10, 20, 40, 80])
        dispatch.dispatch.assert_not_called()

    def test_protected_entry_loads_the_source_tools_in_a_fresh_interpreter(self):
        script = Path(coordinator.__file__).resolve()
        env = dict(os.environ, GITHUB_WORKSPACE=str(script.parents[2]), GITHUB_REPOSITORY="test/local")
        import lean_module_cache
        env["PYTHONPATH"] = str(Path(lean_module_cache.__file__).resolve().parent)
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run([sys.executable, "-B", str(script), "coordinate"], cwd=directory,
                                    env=env, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("only the protected generation publisher", result.stderr)

    def test_uncertain_dispatch_checks_one_assignment_without_reposting(self):
        env = dict(GITHUB_RUN_ID="700", GITHUB_RUN_ATTEMPT="1", PHASE="backlog")
        cases = [(408, 1, b"", b"gh: HTTP 408"), (502, 1, b"", b"unexpected end of JSON input"),
                 (502, 1, b"", b"gh: upstream HTTP 429"), (None, 1, b"", b"gh: HTTP 429"),
                 (200, 0, b'{"id":', b""), (200, 0, b"", b"")]
        for status, returncode, body, stderr in cases:
            with self.subTest(status=status, body=body, stderr=stderr), patch.dict(os.environ, env):
                dispatch = coordinator.Dispatch()
                headers = f"HTTP/2.0 {status}\r\nRetry-After: 12\r\nX-GitHub-Request-Id: A:B\r\n\r\n" if status else ""
                response = subprocess.CompletedProcess([], returncode, headers.encode() + body, stderr)
                row = dict(id=91, display_title="Report worker 700/1 backlog/3/1", status="queued")
                # The real classifier subprocess can sleep while waiting for its child.
                clock = Mock(wraps=coordinator.time, sleep=Mock())
                with (dispatch_transport(response) as run,
                      patch.object(coordinator, "time", clock),
                      patch.object(dispatch, "children", return_value=[row]) as observe,
                      contextlib.redirect_stdout(io.StringIO()) as log):
                    self.assertEqual(dispatch.dispatch(3, 1, 25, "a"*40, (42, 1), ["D5.A"], self.reader), 91)
                    run.assert_called_once()
                    observe.assert_called_once()
                    clock.sleep.assert_called_once_with(1)
                    if status:
                        self.assertIn(f"HTTP {status}", log.getvalue())
                        self.assertIn("Retry-After: 12", log.getvalue())
                        self.assertIn("A:B", log.getvalue())

    def test_unconfirmed_dispatch_keeps_the_worker_identity_without_reposting(self):
        env = dict(GITHUB_RUN_ID="700", GITHUB_RUN_ATTEMPT="1", PHASE="current")
        response = subprocess.CompletedProcess(
            [], 1, b"HTTP/2.0 500\r\n\r\n", b"unexpected end of JSON input")
        with patch.dict(os.environ, env):
            dispatch = coordinator.Dispatch()
        clock = Mock(wraps=coordinator.time, sleep=Mock())
        with (dispatch_transport(response) as run,
              patch.object(coordinator, "time", clock),
              patch.object(dispatch, "children", return_value=[]) as observe):
            self.assertEqual(dispatch.dispatch(3, 1, 25, "a"*40, (42, 1), ["D5.A"], self.reader),
                             "Report worker 700/1 current/3/1")
        run.assert_called_once()
        self.assertEqual(observe.call_count, 5)
        self.assertEqual([c.args[0] for c in clock.sleep.call_args_list], [1, 4, 10, 20, 40])

    def test_late_report_confirmation_requires_one_run_for_the_reservation(self):
        with patch.dict(os.environ, GITHUB_RUN_ID="700", GITHUB_RUN_ATTEMPT="1", PHASE="current"):
            dispatch = coordinator.Dispatch()
        name = "Report worker 700/1 current/3/1"
        row = dict(id=91, display_title=name, status="completed", conclusion="success")
        other = dict(row, id=90, display_title="Report worker 700/1 current/3/0")
        for matches in ([row], [row, dict(row, id=92)], [row, row], [dict(row, id=0)]):
            reader = Mock(wraps=self.reader)
            with (self.subTest(matches=matches), patch.object(dispatch, "json", return_value={}) as send,
                  patch.object(dispatch, "children", side_effect=[[other], [other, *matches]]) as observe,
                  patch.object(coordinator.time, "sleep")):
                args = (3, 1, 25, "a"*40, (42, 1), ["D5.A"], reader)
                if matches == [row]:
                    self.assertEqual(dispatch.dispatch(*args), 91)
                else:
                    with self.assertRaisesRegex(ValueError, "invalid report worker observations"):
                        dispatch.dispatch(*args)
                send.assert_called_once()
                self.assertEqual(observe.call_count, 2)
                reader.assert_called_with("report-workers", [1, False, ANY, [], {name: (["D5.A"], ANY)}, {}, ANY])

    def test_supervisor_reserves_unconfirmed_lane_and_drains_visible_workers(self):
        worker = "Report worker 700/1 current/1/0"
        running = dict(id=51, status="in_progress", display_title=worker)
        done = dict(running, status="completed", conclusion="success")
        sibling = dict(id=52, status="completed", conclusion="success", display_title="sibling")
        execution = dict(parent=dict(run=42, attempt=1),
                         lanes=[dict(modules=["D5.A"]), dict(modules=["D5.B"])])
        for late in (False, True):
            with self.subTest(late=late):
                dispatch = Mock(phase="current", attempt="1")
                dispatch.dispatch.side_effect = [worker, 52]
                listings = [[sibling], [running] if late else []]
                if late:
                    listings.append([done])
                dispatch.children.side_effect = lambda **args: [] if "status" in args else listings.pop(0)
                discovery = []

                def discover(slots, occupied):
                    discovery.append((slots, set(occupied)))
                    return execution if len(discovery) == 1 else None

                published = Mock(side_effect=[False, False, True])

                with patch.object(coordinator.time, "sleep"):
                    coordinator.supervise(dispatch, "a"*40, 2, discover, Mock(return_value=25), published)

                self.assertEqual(discovery, [(2, set()), (1, {"D5.A", "D5.B"})])
                self.assertEqual(dispatch.dispatch.call_count, 2)
                self.assertEqual(listings, [])
                dispatch.json.assert_not_called()

    def test_report_plans_follow_the_saved_identity_until_wait_or_replacement(self):
        import report_progress as progress

        source = "a" * 40
        first = dict(run=72, attempt=1, artifact_id=5, digest="sha256:" + "1" * 64)
        next_run = dict(run=73, attempt=2, artifact_id=8, digest="sha256:" + "2" * 64)
        inputs, requests = [], []
        answers = iter([dict(state="reuse"), dict(state="replace", session=first, plan={"first": 1}),
                        dict(state="reuse"), dict(state="wait"),
                        dict(state="replace", session=next_run, plan={"next": 2})])

        def observe(command, selected, request=None):
            self.assertEqual(selected, source)
            if command == "compiler-published":
                return "false"
            self.assertEqual(command, "follow-compiler-plan")
            requests.append(request)
            return next(answers)

        def supervise(dispatch, selected, maximum, discover, stage, published):
            with self.assertRaises(ValueError):
                published()
            with self.assertRaises(ValueError):
                discover(2, set())
            for second in (1, 120, 121, 241, 361):
                clock.return_value = second
                discover(2, set())

        def prepare(root, selected, plan, free, reports, run, attempt, **options):
            inputs.append((plan, run, attempt, options["inventory"]))

        with (patch.dict(os.environ, SOURCE=source, PARENT_RUN="71", LEAN_REPORT_WORKERS="2", RUNNER_TEMP="/private"),
              patch.object(coordinator, "Dispatch"), patch.object(coordinator, "supervise", supervise),
              patch.object(coordinator, "compiler_observation", observe),
              patch.object(coordinator.time, "monotonic", return_value=0) as clock,
              patch.object(progress, "Remote"), patch.object(progress, "ReportCompilerInputs"),
              patch.object(progress, "publisher"), patch.object(progress, "prepare", prepare),
              patch.object(progress, "check_inputs", side_effect=["old", "fresh"]) as check,
              patch.object(progress, "write") as write):
            coordinator.coordinate()
        self.assertEqual([(item["preferred_run"], item["session"]) for item in requests],
                         [(71, None), (71, None), (72, first), (72, first), (72, None)])
        self.assertEqual(inputs, [({"first": 1}, 72, 1, "old")] * 3 + [({"next": 2}, 73, 2, "fresh")])
        self.assertEqual(check.call_count, 2)
        self.assertEqual(check.call_args.kwargs["inventory"], "old")
        self.assertEqual([call.args[1] for call in write.call_args_list], [{"first": 1}, {"next": 2}])

    def test_compiler_observation_uses_the_protected_tool_and_preserves_rate_limits(self):
        source = "a" * 40
        command = "/protected/compiler"
        request = dict(preferred_run=77, session=None)
        limited = subprocess.CompletedProcess([], 1, "", "Too Many Requests (HTTP 429)")
        denied = subprocess.CompletedProcess([], 1, "", "Resource not accessible by integration (HTTP 403)")
        ready = subprocess.CompletedProcess([], 0, "true", "")
        waiting = subprocess.CompletedProcess([], 0, '{"state":"wait"}', "")
        with (patch.dict(os.environ, TRURETURING_REPORT_COMPILER=command),
              patch.object(subprocess, "run", side_effect=[limited, waiting, ready, denied]) as call,
              patch.object(subprocess, "check_output", return_value=b'{"remaining":1}'),
              patch.object(coordinator.time, "sleep") as sleep):
            read = coordinator.compiler_observation
            self.assertEqual(coordinator.retry_observation(read, "follow-compiler-plan", source, request),
                             {"state": "wait"})
            sleep.assert_called_once_with(60)
            for invocation in call.call_args_list:
                self.assertEqual(invocation.args[0], [command, "follow-compiler-plan", source])
                self.assertEqual(json.loads(invocation.kwargs["input"]), request)
            self.assertIs(read("compiler-published", source), True)
            self.assertEqual(call.call_args.args[0], [command, "compiler-published", source])
            with self.assertRaisesRegex(RuntimeError, "HTTP 403"):
                coordinator.retry_observation(read, "compiler-published", source)
            self.assertEqual(call.call_count, 4)
            sleep.assert_called_once_with(60)

    def test_upload_uses_an_immutable_artifact_and_reads_the_action_output(self):
        def upload(args, *, env, check):
            self.assertEqual(env["INPUT_INCLUDE-HIDDEN-FILES"], "false")
            self.assertEqual(env["INPUT_OVERWRITE"], "false")
            self.assertEqual(env["INPUT_NAME"], "report-work-current-1-1")
            Path(env["GITHUB_OUTPUT"]).write_text("artifact-id<<ghadelimiter_xyz\n123\nghadelimiter_xyz\n")
        with patch.dict(coordinator.os.environ, GITHUB_WORKSPACE="/workspace"), patch.object(
                coordinator.subprocess, "run", side_effect=upload):
            self.assertEqual(coordinator.upload(Path("/batch"), "report-work-current-1-1"), 123)

    def test_idle_ticks_open_nothing_then_refill_a_finished_slot(self):
        host = Mock(phase="backlog", attempt="1")
        host.children.side_effect = lambda **args: []
        host.dispatch.side_effect = [51, 52, 53]
        host.json.side_effect = lambda path: {"status": "completed", "conclusion": "success"} if (
            (path.endswith("/51") or stage[0] >= 3)) else {"status": "in_progress"}
        stage = [0]
        def discover(slots, occupied):
            stage[0] += 1
            schedules = {1: [], 2: [["A"], ["B"]], 3: [["C"]], 4: []}
            if stage[0] == 3:
                self.assertEqual(slots, 1)
                self.assertIn("A", occupied)
                self.assertIn("B", occupied)
            return dict(parent=dict(run=42, attempt=1), lanes=[dict(modules=m, owners=[]) for m in schedules[stage[0]]])
        stage_artifact = Mock(return_value=25)
        with patch.object(coordinator.time, "sleep"):
            coordinator.supervise(host, "a"*40, 2, discover, stage_artifact, lambda: stage[0] >= 4)
        self.assertEqual(host.dispatch.call_count, 3)
        self.assertEqual(stage_artifact.call_count, 2)

    def test_ambiguous_artifact_upload_uses_new_name_and_dispatches_only_confirmed_id(self):
        dispatch = Mock(phase="backlog", attempt="1")
        dispatch.dispatch.return_value = 51
        dispatch.children.return_value = []
        dispatch.json.return_value = dict(status="completed", conclusion="success")
        execution = dict(lanes=[dict(modules=["D5.A"])], parent=dict(run=21, attempt=1))
        failure = subprocess.CalledProcessError(1, ["node", "upload"])
        stage = Mock(side_effect=[failure, 123])
        with patch.object(coordinator.time, "sleep"):
            coordinator.supervise(dispatch, "source", 1, lambda *_: execution, stage,
                                  lambda: bool(dispatch.dispatch.call_count))
        self.assertEqual([call.args for call in stage.call_args_list],
                         [(execution, "report-work-backlog-1-1"), (execution, "report-work-backlog-1-2")])
        dispatch.dispatch.assert_called_once_with(2, 0, 123, "source", (21, 1), ["D5.A"], ANY)
        dispatch.reset_mock()
        stage.side_effect = failure
        with patch.object(coordinator.time, "sleep"), self.assertRaises(subprocess.CalledProcessError):
            coordinator.supervise(dispatch, "source", 1, lambda *_: execution, stage, lambda: False)
        dispatch.dispatch.assert_not_called()

    def test_rejected_dispatch_cannot_upload_a_batch_or_fall_back(self):
        host = Mock(phase="current", attempt="1")
        host.children.return_value = []
        stage = Mock(side_effect=AssertionError("unexpected upload"))
        batch = dict(lanes=[dict(modules=["A"])])
        reader = Mock()
        with (patch.dict(os.environ, TRURETURING_REPORT_DISPATCH="/pinned/reader"),
              patch.dict(sys.modules, restore_report_progress=reader)):
            for result in ("conflict", "capacity", None):
                reader._archive_checks.return_value.side_effect = [
                    dict(active=[], pending={}, cooldown={}, occupied=[], confirmed={}, completed=[], free=1, done=False),
                    result,
                ]
                with self.subTest(result=result), self.assertRaises(ValueError):
                    coordinator.supervise(host, "a"*40, 1, lambda *_: batch, stage, lambda: False)
                reader._archive_checks.return_value.assert_called_with("report-dispatch", [1, [], [["A"]]])
        stage.assert_not_called()
        host.dispatch.assert_not_called()

    def test_invalid_worker_observations_stop_before_discovery(self):
        host = Mock(phase="current", attempt="1")
        host.children.return_value = []
        stage, discover, reader = Mock(), Mock(), Mock()
        reader._archive_checks.return_value.return_value = None
        with (patch.dict(sys.modules, restore_report_progress=reader),
              self.assertRaisesRegex(ValueError, "invalid report worker observations")):
            coordinator.supervise(host, "a"*40, 2, discover, stage, lambda: False)
        discover.assert_not_called()
        stage.assert_not_called()
        host.dispatch.assert_not_called()

    def test_overlapping_or_empty_assignment_is_rejected_before_dispatch(self):
        host = Mock()
        host.children.return_value = []
        for names in [["A"], []]:
            lanes = [{"modules": ["A"]}, {"modules": names}]
            with self.assertRaisesRegex(ValueError, "empty or overlapping"):
                coordinator.supervise(host, "a"*40, 2, lambda *_: dict(lanes=lanes), Mock(), lambda: False)
        host.dispatch.assert_not_called()

    def test_parent_and_artifact_belong_to_this_protected_run_attempt(self):
        sha = "f"*40
        repo = coordinator.REPOSITORY
        env = dict(GITHUB_REPOSITORY=repo, GITHUB_REF="refs/heads/dev", GITHUB_REF_PROTECTED="true",
                   GITHUB_EVENT_NAME="workflow_dispatch", GITHUB_ACTOR="github-actions[bot]",
                   GITHUB_TRIGGERING_ACTOR="github-actions[bot]",
                   GITHUB_WORKFLOW_REF=f"{repo}/.github/workflows/report-release-publish.yml@refs/heads/dev",
                   OWNER_RUN="700", OWNER_ATTEMPT="2", PHASE="backlog", BATCH="3", LANE="1", ARTIFACT="9")
        parent = dict(path=".github/workflows/report-release-publish.yml", status="in_progress", id=700,
                      run_attempt=2, repository={"full_name": repo}, head_repository={"full_name": repo},
                      head_branch="dev", head_sha=sha, event="workflow_run",
                      referenced_workflows=[dict(path=f"{repo}/.github/workflows/ci-lean-report-source.yml@{sha}",
                                                 ref="refs/heads/dev", sha=sha)])
        artifact = dict(name="report-work-backlog-2-3", expired=False, digest="sha256:"+"a"*64,
                        workflow_run=dict(id=700, head_sha=sha), created_at="2026-11-29T22:00:10Z")
        job = dict(name="backlog / coordinate", status="in_progress", run_id=700, run_attempt=2,
                   started_at="2026-11-29T22:00:00Z")
        api = Mock()
        def get(path, **options):
            if options.get("pages"):
                return [dict(jobs=[job])]
            return parent if path.startswith("actions/runs/") else artifact
        api.json.side_effect = get
        self.assertEqual(coordinator.verify_worker(api, env), sha)
        replies = [subprocess.CompletedProcess([], 0, json.dumps(row).encode(), b"")
                   for row in (parent, artifact, [dict(jobs=[job])])]
        with (patch.object(coordinator.common, "dispatch_classifier", side_effect=AssertionError),
              patch.object(coordinator.subprocess, "run", side_effect=replies) as fetch):
            self.assertEqual(coordinator.verify_worker(coordinator.common.GitHubAPI(repo), env), sha)
            self.assertTrue(all("POST" not in call.args[0] for call in fetch.call_args_list))
        with patch.dict(env, TRURETURING_REPORT_WORKER_OWNER=os.environ["TRURETURING_REPORT_DISPATCH"]):
            api.json.reset_mock()
            self.assertEqual(coordinator.verify_worker(api, env), sha)
            self.assertEqual(api.json.call_count, 3)
            self.assertTrue(api.json.call_args.kwargs["pages"])
            for target, change, calls in [
                (parent, dict(run_attempt=3), 1),
                (parent, dict(status="completed"), 1),
                (artifact, dict(expired=True), 2),
                (artifact, dict(name="report-work-current-2-3"), 2),
                (job, dict(started_at="2026-11-29T22:00:11Z"), 3),
                (job, dict(status="completed"), 3),
            ]:
                api.json.reset_mock()
                with self.subTest(change=change), patch.dict(target, change), self.assertRaises(ValueError):
                    coordinator.verify_worker(api, env)
                self.assertEqual(api.json.call_count, calls)
            with patch.object(api, "json", side_effect=[parent, artifact, [dict(jobs=[job]), dict(jobs=[job])]]), \
                    self.assertRaisesRegex(ValueError, "active phase coordinator"):
                coordinator.verify_worker(api, env)
        with patch.dict(job, name="writer / backlog / coordinate"):
            self.assertEqual(coordinator.verify_worker(api, env), sha)
        with patch.dict(job, name="other / backlog / coordinate"), self.assertRaises(ValueError):
            coordinator.verify_worker(api, env)
        annotated = coordinator.with_stats("report-work-backlog-2-3",
                                           {"layout": {"source": sha}, "observation": [13, 8, 11, 3]})
        with patch.dict(artifact, name=annotated), patch.dict(env, SOURCE=sha):
            self.assertEqual(coordinator.verify_worker(api, env), sha)
            with patch.dict(env, SOURCE="7" * 40), self.assertRaises(ValueError):
                coordinator.verify_worker(api, env)
        with patch.dict(artifact, name="report-work-backlog-1-3"), self.assertRaises(ValueError):
            coordinator.verify_worker(api, env)
        with patch.dict(parent, status="completed"), self.assertRaises(ValueError):
            coordinator.verify_worker(api, env)
        with patch.dict(env, GITHUB_ACTOR="someone-else"), self.assertRaises(ValueError):
            coordinator.verify_worker(api, env)
        with patch.dict(job, status="completed"), self.assertRaises(ValueError):
            coordinator.verify_worker(api, env)


if __name__ == "__main__":
    unittest.main()
