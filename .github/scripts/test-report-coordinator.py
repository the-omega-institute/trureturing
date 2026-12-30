"""Check report dispatch identities and the number of occupied worker slots."""

import contextlib
from collections import deque
from functools import cache
from http.client import RemoteDisconnected
import io
import json
import unittest
from pathlib import Path
import os
import runpy
import subprocess
import sys
import sysconfig
import tempfile
from unittest.mock import ANY, Mock, call, patch

import report_backlog
import report_coordinator as coordinator
import report_progress as progress
import restore_report_progress as restore


READER = "/protected/report-reader"
START = "1970-01-01T00:00:00Z"
QUOTA = ["gh", "api", "rate_limit", "--jq", ".resources.core"]


def worker_reply(free, *, active=(), pending=None, occupied=(), confirmed=None, completed=(),
                 cooldown=None, done=False):
    return dict(active=active, pending=pending or {}, cooldown=cooldown or {}, occupied=occupied,
                confirmed=confirmed or {}, completed=completed, free=free, done=done)


def workers(limit, reply, *, published=False, active=(), pending=None, cooldown=None, rows=()):
    return "report-workers", [limit, published, 1000, list(active), pending or {}, cooldown or {}, list(rows)], reply


class CoordinatorTests(unittest.TestCase):
    def setUp(self):
        start = self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected process")))
        self.addCleanup(start.assert_not_called)
        self.enterContext(patch.dict(os.environ, TRURETURING_REPORT_DISPATCH=READER,
                                     TRURETURING_REPORT_SESSION=READER, TRURETURING_REPORT_ARCHIVE=READER))
        self.enterContext(patch.object(coordinator.time, "time", return_value=120))
        self.enterContext(patch.object(coordinator.time, "monotonic_ns", return_value=1000))

    def reader(self, operation, request):
        return restore._archive_checks(READER)(operation, request)

    @contextlib.contextmanager
    def exchanges(self, *cases):
        remaining = deque(cases)
        pipe = io.StringIO()
        child = Mock(stdin=Mock(wraps=pipe))
        commands = Mock(PIPE=subprocess.PIPE)
        commands.Popen.return_value = child

        def readline():
            child.stdin.flush.assert_called_once_with()
            self.assertEqual(child.stdin.method_calls[-1], call.flush())
            child.stdin.reset_mock()
            line = pipe.getvalue()
            pipe.seek(0)
            pipe.truncate()
            self.assertTrue(remaining, line)
            operation, request, reply = remaining.popleft()
            self.assertEqual(line, json.dumps([operation, request], separators=(",", ":")) + "\n")
            return json.dumps(reply) + "\n"

        child.stdout.readline.side_effect = readline
        checks = cache(report_backlog._archive_checks.__wrapped__)
        with (patch.object(report_backlog, "subprocess", commands),
              patch.object(report_backlog, "atexit", register=self.addCleanup),
              patch.object(restore, "_archive_checks", checks), patch.object(progress, "_archive_checks", checks)):
            yield
            self.assertFalse(remaining)
            self.assertFalse(child.stdin.method_calls)
            commands.Popen.assert_called_once_with([READER, "report-archive-checks"], stdin=subprocess.PIPE,
                                                   stdout=subprocess.PIPE, text=True, encoding="utf-8")

    @contextlib.contextmanager
    def dispatch_transport(self, phase, response, reply):
        directory = self.enterContext(tempfile.TemporaryDirectory())
        relative = Path("report-workflow/Meta/publisher-dispatch")
        profile = Path(directory).resolve() / relative
        profile.mkdir(parents=True)
        env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml", MISE_CEILING_PATHS=str(profile.parent),
                   MISE_TRUSTED_CONFIG_PATHS=str(profile / "mise.toml"))
        lookup = ["mise", "-q", "-C", str(profile), "exec", "http:chrono-ci-dispatch",
                  "--", "/usr/bin/which", "chrono-ci"]
        send = ["gh", "api", "--allow-escape-sequences", "--include", "--method", "POST", "--input", "-",
                "repos/the-omega-institute/trureturing/actions/workflows/report-release-publish.yml/dispatches"]
        inputs = dict(owner_run="700", owner_attempt="1", phase=phase, batch="3", lane="1", artifact="25",
                      source="a"*40, compiler_run="42", compiler_attempt="1")
        payload = dict(ref="dev", inputs=inputs, return_run_details=True)
        observation = dict(success=response.returncode == 0, attempt=1, now=120,
                           stdout=response.stdout.decode(), stderr=response.stderr.decode())
        commands = Mock()
        commands.run.return_value = response
        commands.check_output.side_effect = ["/protected/chrono-ci\n", reply]
        classifier = coordinator.common.dispatch_classifier.__wrapped__
        with (contextlib.chdir(directory), patch.object(coordinator.common, "dispatch_classifier", classifier),
              patch.object(subprocess, "run", commands.run),
              patch.object(subprocess, "check_output", commands.check_output)):
            yield commands.run
            self.assertEqual(commands.mock_calls, [
                call.check_output(lookup, text=True, env=env),
                call.run(send, input=json.dumps(payload).encode(), capture_output=True, timeout=120),
                call.check_output(["/protected/chrono-ci", "classify-workflow-dispatch"],
                                  input=json.dumps(observation).encode(), cwd=relative, timeout=30),
            ])

    def test_limited_observation_resumes_after_reset_without_losing_the_assignment(self):
        limited = RuntimeError("gh: API rate limit exceeded for installation. (HTTP 403)")
        download = subprocess.CalledProcessError(1, ["GitHub", "GET"], stderr=b"HTTP 618:")
        busy = subprocess.CalledProcessError(1, ["gh", "api"], stderr="HTTP 429")
        inventory = Mock(__name__="inventory", side_effect=[limited, download, busy, ["ready"]])
        with (patch.object(coordinator, "_observation", side_effect=[
                  "quota", [701, 120], ["transient", 5], "quota", [120, 240]]) as observe,
              patch.object(subprocess, "check_output", side_effect=[
                  b'{"remaining":0.0,"reset":"800"}', subprocess.TimeoutExpired(QUOTA, 30)]) as quota,
              patch.object(coordinator.time, "time", return_value=100.75),
              patch.object(coordinator.time, "sleep") as sleep, patch("builtins.print") as log):
            self.assertEqual(coordinator.retry_observation(inventory, 3, {"assigned"}), ["ready"])
        self.assertEqual(observe.call_args_list, [
            call(["read", str(limited), "", 0]), call(["quota", 60, 0, 800, 100]),
            call(["read", str(download), str(download.stderr), 0]),
            call(["read", str(busy), busy.stderr, 1]), call(["quota", 120, None, None, 100]),
        ])
        self.assertEqual(quota.call_args_list, [call(QUOTA, timeout=30)] * 2)
        self.assertEqual(inventory.call_args_list, [call(3, {"assigned"})] * 4)
        self.assertEqual(sleep.call_args_list, [call(701), call(5), call(120)])
        self.assertEqual(log.call_args_list, [
            call("GitHub rate limit during inventory. Resuming in 701s.", flush=True),
            call("GitHub read interrupted during inventory. Retrying in 5s.", flush=True),
            call("GitHub rate limit during inventory. Resuming in 120s.", flush=True),
        ])

    def test_worker_reads_consult_the_session_only_on_failure(self):
        with patch.dict(os.environ, GITHUB_RUN_ID="700", GITHUB_RUN_ATTEMPT="1", PHASE="current"):
            dispatch = coordinator.Dispatch()
        session = "/protected/report publisher"
        listing = RuntimeError("worker list\nHTTP 502")
        detail = RuntimeError("worker detail HTTP 503")
        with (patch.dict(os.environ, TRURETURING_REPORT_SESSION=session),
              patch.object(dispatch, "json", __name__="json", side_effect=[
                  [], listing, [], detail, {"status": "completed", "conclusion": "success"}]) as read,
              patch.object(subprocess, "run", return_value=Mock(stdout='["transient",5]')) as run,
              patch.object(coordinator.time, "sleep") as sleep):
            self.assertEqual(dispatch.children(status="queued"), [])
            run.assert_not_called()
            rows = coordinator.worker_observations(dispatch, {51: (["D5.A"], START)}, {})
        self.assertEqual(rows, [[51, "", "success"]])
        path = "actions/workflows/report-release-publish.yml/runs?event=workflow_dispatch&branch=dev&per_page=100"
        self.assertEqual(read.call_args_list, [call(path + "&status=queued", pages=True)] +
                         [call(path + "&created=%3E%3D" + START, pages=True)] * 2 + [call("actions/runs/51")] * 2)
        self.assertEqual(run.call_args_list, [
            call([session, "report-observation-retry"], input=json.dumps(["read", str(error), "", 0]),
                 text=True, capture_output=True, check=True) for error in (listing, detail)
        ])
        self.assertEqual(sleep.call_args_list, [call(5), call(5)])

    def test_failed_observation_transport_or_invalid_reply_preserves_the_read_error(self):
        failed = subprocess.CalledProcessError(1, [READER, "report-observation-retry"])
        limited = Mock(stdout='"quota"')
        cases = {
            "missing session": [],
            "missing tool": [FileNotFoundError()],
            "failed decision": [failed],
            "multiple decisions": [Mock(stdout='"quota"\n"quota"')],
            "invalid wait": [Mock(stdout='["transient",true]')],
            "failed quota": [limited, failed],
            "incomplete quota": [limited, Mock(stdout="[1]")],
        }
        for case, replies in cases.items():
            error = RuntimeError("HTTP 429")
            read = Mock(__name__="read", side_effect=[error, "unexpected replay"])
            with (self.subTest(case=case), patch.dict(os.environ),
                  patch.object(subprocess, "run", side_effect=replies) as run,
                  patch.object(subprocess, "check_output", return_value=b'{"remaining":0,"reset":150}') as quota,
                  patch.object(coordinator.time, "sleep") as sleep):
                if not replies:
                    del os.environ["TRURETURING_REPORT_SESSION"]
                with self.assertRaises(RuntimeError) as raised:
                    coordinator.retry_observation(read)
                self.assertIs(raised.exception, error)
                read.assert_called_once_with()
                self.assertEqual(run.call_count, len(replies))
                self.assertEqual(quota.call_count, int(len(replies) == 2))
                sleep.assert_not_called()

    def test_report_inventory_uses_only_the_coordinator_retry_budget(self):
        dispatch = Mock()
        dispatch.children.return_value = []
        key = "b" * 64
        targets = {"D5.A": dict(key=key, report_inputs=["D5.A"])}
        failure = RemoteDisconnected("Remote end closed connection without response")
        rows = [{"key": "", "created_at": "now"}] * 100
        first_page = json.dumps({"actions_caches": rows}).encode()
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

                page = "report-address-page", [units, None, rows], ["next", []]
                with (self.exchanges(workers(1, worker_reply(1)), *[page] * 6),
                      patch.object(remote.http.opener, "open", side_effect=open_page) as request,
                      patch.object(coordinator, "_observation", side_effect=[
                          ["transient", 5], ["transient", 10], ["transient", 20],
                          ["transient", 40], ["transient", 80], "propagate"]) as observe,
                      patch.object(coordinator.time, "monotonic", return_value=100),
                      patch.object(coordinator.time, "sleep") as sleep,
                      self.assertRaises(progress.host.GitHubCommandError) as raised):
                    coordinator.supervise(dispatch, "a" * 40, 1, discover, Mock(), lambda: False)
                self.assertIs(raised.exception.__cause__, failure)
                self.assertEqual(observe.call_args_list, [
                    call(["read", str(raised.exception), "GitHub connection interrupted", attempt]) for attempt in range(6)
                ])
                self.assertIs(getattr(remote, state), prior_state)
                self.assertEqual([c.args[0].full_url.rsplit("&page=", 1)[-1] for c in request.call_args_list],
                                 ["1", "2"] * 6)
                self.assertEqual([c.args[0] for c in sleep.call_args_list], [5, 10, 20, 40, 80])
        dispatch.dispatch.assert_not_called()

    def test_protected_entry_loads_the_source_tools_with_fresh_imports(self):
        scripts = Path(__file__).resolve().parent
        script = scripts / "report_coordinator.py"
        root = scripts.parents[1]
        paths = (Path(p).resolve() for p in os.environ.get("PYTHONPATH", "").split(os.pathsep) if p)
        host_tools = (root / "tools/scripts/worktree").resolve()
        readers = next((p for p in paths if p != host_tools and (p / "lean_module_cache.py").is_file()), None)
        self.assertIsNotNone(readers, "missing pinned readers on PYTHONPATH")
        if producer := os.environ.get("STRATALINT_LEAN_PRODUCER_DLL"):
            self.assertEqual(readers, (Path(producer).parent.parent / "tools/scripts/worktree").resolve())
        env = dict(GITHUB_WORKSPACE=str(root), GITHUB_REPOSITORY="test/local", PYTHONPATH=str(readers))
        stdlib = [sysconfig.get_path("stdlib"), sysconfig.get_path("platstdlib"),
                  sysconfig.get_config_var("DESTSHARED")]
        prefixes = ("lean_", "report_", "restore_report_", "compiler-release-coordinator")
        with (tempfile.TemporaryDirectory() as directory, contextlib.chdir(directory),
              patch.dict(os.environ, env, clear=True), patch.dict(sys.modules),
              patch.object(sys, "path", [str(scripts), str(readers), *stdlib]),
              patch.object(sys, "argv", [str(script), "coordinate"]), patch.object(sys, "dont_write_bytecode", True)):
            for name in list(sys.modules):
                if name.startswith(prefixes):
                    del sys.modules[name]
            with self.assertRaisesRegex(ValueError, "only the protected generation publisher"):
                runpy.run_path(str(script), run_name="__main__")
            loaded = {name: module for name, module in sys.modules.items() if name.startswith(prefixes)}
            required = {"report_progress", "restore_report_progress", "report_progress_units", "report_compiler_units",
                        "lean_module_cache", "lean_module_remote", "lean_generation_checkpoints"}
            self.assertFalse(required - loaded.keys())
            for name, module in loaded.items():
                origin = readers if name.startswith("lean_") else scripts
                self.assertEqual(Path(module.__file__).resolve(), origin / f"{name}.py")
            self.assertIs(loaded["restore_report_progress"].transport, loaded["lean_module_cache"])
            self.assertIs(loaded["report_progress_units"].lean_module_cache, loaded["lean_module_cache"])
            self.assertIs(loaded["report_progress"].publisher, loaded["lean_generation_checkpoints"].publisher)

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
                name = row["display_title"]
                pending = {name: [["D5.A"], START]}
                confirmed = worker_reply(0, active=[[91, pending[name]]], confirmed={name: 91}, occupied=["D5.A"])
                diagnostic = f"HTTP {status}, Retry-After: 12, X-GitHub-Request-Id: A:B" if status else ""
                reply = json.dumps(dict(action="unconfirmed", diagnostic=diagnostic)).encode()
                clock = Mock(wraps=coordinator.time, sleep=Mock())
                with (self.dispatch_transport("backlog", response, reply) as run,
                      self.exchanges(workers(1, confirmed, pending=pending, rows=[[91, name, None]])),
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
        pending = {"Report worker 700/1 current/3/1": [["D5.A"], START]}
        waiting = workers(1, worker_reply(0, pending=pending, occupied=["D5.A"]), pending=pending)
        with (self.dispatch_transport("current", response, b'{"action":"unconfirmed","diagnostic":"HTTP 500"}') as run,
              self.exchanges(*[waiting] * 5),
              patch.object(coordinator, "time", clock),
              patch.object(dispatch, "children", return_value=[]) as observe):
            self.assertEqual(dispatch.dispatch(3, 1, 25, "a"*40, (42, 1), ["D5.A"], self.reader),
                             "Report worker 700/1 current/3/1")
        run.assert_called_once()
        self.assertEqual(observe.call_count, 5)
        self.assertEqual([c.args[0] for c in clock.sleep.call_args_list], [1, 4, 10, 20, 40])

    def test_dispatch_acceptance_rejection_and_classifier_timeout(self):
        with patch.dict(os.environ, GITHUB_RUN_ID="700", GITHUB_RUN_ATTEMPT="1", PHASE="current"):
            dispatch = coordinator.Dispatch()
        args = (3, 1, 25, "a"*40, (42, 1), ["D5.A"])
        unexpected = Mock(side_effect=AssertionError("unexpected reconciliation"))
        accepted = subprocess.CompletedProcess([], 0, b'HTTP/2 200\r\n\r\n{"id":91}', b"")
        denied = subprocess.CompletedProcess([], 1, b"HTTP/2 422\r\n\r\n", b"invalid inputs")
        with (patch.object(dispatch, "children") as observe, patch.object(coordinator.time, "sleep") as sleep):
            with self.dispatch_transport("current", accepted, b'{"action":"run","id":91}'):
                self.assertEqual(dispatch.dispatch(*args, unexpected), 91)
            with (self.dispatch_transport("current", denied, b'{"action":"reject","diagnostic":"HTTP 422"}'),
                  self.assertRaisesRegex(coordinator.common.DispatchRejected, "HTTP 422: invalid inputs")):
                dispatch.dispatch(*args, unexpected)
            observe.assert_not_called()
            sleep.assert_not_called()
            name = "Report worker 700/1 current/3/1"
            observe.return_value = [dict(id=91, display_title=name, status="queued")]
            pending = {name: [["D5.A"], START]}
            confirmed = worker_reply(0, active=[[91, pending[name]]], confirmed={name: 91}, occupied=["D5.A"])
            with (self.dispatch_transport("current", accepted, subprocess.TimeoutExpired("chrono-ci", 30)),
                  self.exchanges(workers(1, confirmed, pending=pending, rows=[[91, name, None]]))):
                self.assertEqual(dispatch.dispatch(*args, self.reader), 91)
            observe.assert_called_once_with(since=START)
            sleep.assert_called_once_with(1)

    def test_late_report_confirmation_requires_one_run_for_the_reservation(self):
        with patch.dict(os.environ, GITHUB_RUN_ID="700", GITHUB_RUN_ATTEMPT="1", PHASE="current"):
            dispatch = coordinator.Dispatch()
        name = "Report worker 700/1 current/3/1"
        row = dict(id=91, display_title=name, status="completed", conclusion="success")
        other = dict(row, id=90, display_title="Report worker 700/1 current/3/0")
        pending = {name: [["D5.A"], START]}
        waiting = workers(1, worker_reply(0, pending=pending, occupied=["D5.A"]), pending=pending)
        confirmed = worker_reply(1, confirmed={name: 91}, completed=[[91, "success"]], occupied=["D5.A"])
        for matches, reply in [([row], confirmed), ([row, dict(row, id=92)], None),
                               ([row, row], None), ([dict(row, id=0)], None)]:
            reader = Mock(wraps=self.reader)
            rows = [[r["id"], name, "success"] for r in matches]
            with (self.subTest(matches=matches), patch.object(dispatch, "json", return_value={}) as send,
                  self.exchanges(waiting, workers(1, reply, pending=pending, rows=rows)),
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

                error = RuntimeError("GitHub connection interrupted")
                published = Mock(__name__="published", side_effect=[error, False, False, True])
                pending = {worker: [["D5.A"], START]}
                active = [[51, pending[worker]]]
                cooldown = {"D5.B": 5000}
                released = worker_reply(1, pending=pending, occupied=["D5.A", "D5.B"], cooldown=cooldown,
                                        completed=[[52, "success"]])
                if late:
                    confirmed = worker_reply(0, active=active, confirmed={worker: 51})
                    drain = [workers(2, confirmed, published=True, pending=pending, cooldown=cooldown,
                                     rows=[[51, worker, None]]),
                             workers(2, worker_reply(0, done=True, completed=[[51, "success"]]), published=True,
                                     active=active, rows=[[51, worker, "success"]])]
                else:
                    drain = [workers(2, worker_reply(0, pending=pending, done=True), published=True,
                                     pending=pending, cooldown=cooldown)]
                with (self.exchanges(workers(2, worker_reply(2)),
                                     ("report-dispatch", [2, [], [["D5.A"], ["D5.B"]]], "admit"),
                                     workers(2, released, active=[[52, [["D5.B"], START]]], pending=pending,
                                             rows=[[52, "sibling", "success"]]), *drain),
                      patch.object(coordinator, "_observation", return_value=["transient", 5]) as observe,
                      patch.object(coordinator.time, "sleep")):
                    coordinator.supervise(dispatch, "a"*40, 2, discover, Mock(return_value=25), published)

                observe.assert_called_once_with(["read", str(error), "", 0])
                self.assertEqual(discovery, [(2, set()), (1, {"D5.A", "D5.B"})])
                self.assertEqual(dispatch.dispatch.call_count, 2)
                self.assertEqual(listings, [])
                dispatch.json.assert_not_called()

    def test_report_plans_follow_the_saved_identity_until_wait_or_replacement(self):
        source = "a" * 40
        first = dict(run=72, attempt=1, artifact_id=5, digest="sha256:" + "1" * 64)
        next_run = dict(run=73, attempt=2, artifact_id=8, digest="sha256:" + "2" * 64)
        inputs, requests = [], []
        answers = iter([dict(state="reuse"), dict(state="replace", session=first, plan={"first": 1}),
                        dict(state="reuse"), dict(state="wait"),
                        dict(state="replace", session=next_run, plan={"next": 2})])

        def observe(args, *, input, text, capture_output):
            tool, command, selected = args
            self.assertEqual(tool, "/protected/compiler")
            self.assertIs(text, True)
            self.assertIs(capture_output, True)
            self.assertEqual(selected, source)
            if command == "compiler-published":
                self.assertEqual(input, "")
                return subprocess.CompletedProcess(args, 0, '"false"', "")
            self.assertEqual(command, "follow-compiler-plan")
            requests.append(json.loads(input))
            return subprocess.CompletedProcess(args, 0, json.dumps(next(answers)), "")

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

        with (patch.dict(os.environ, SOURCE=source, PARENT_RUN="71", LEAN_REPORT_WORKERS="2",
                         RUNNER_TEMP="/private", TRURETURING_REPORT_COMPILER="/protected/compiler"),
              patch.object(coordinator, "Dispatch"), patch.object(coordinator, "supervise", supervise),
              patch.object(subprocess, "run", side_effect=observe),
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
              patch.object(coordinator, "_observation", side_effect=["quota", [60, 120], "propagate"]) as observe,
              patch.object(subprocess, "check_output", return_value=b'{"remaining":1}') as quota,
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
            self.assertEqual([c.args[0] for c in observe.call_args_list], [
                ["read", f"follow-compiler-plan failed at {source} (exit 1): {limited.stderr}", "", 0],
                ["quota", 60, 1, None, 120],
                ["read", f"compiler-published failed at {source} (exit 1): {denied.stderr}", "", 0],
            ])
            self.assertEqual(call.call_count, 4)
            quota.assert_called_once_with(QUOTA, timeout=30)
            for invocation in call.call_args_list[2:]:
                self.assertEqual(invocation.args, ([command, "compiler-published", source],))
                self.assertEqual(invocation.kwargs, dict(text=True, capture_output=True, input=""))
            sleep.assert_called_once_with(60)

    def test_upload_uses_an_immutable_artifact_and_reads_the_action_output(self):
        def upload(args, *, env, check):
            self.assertEqual(args, ["node", "/workspace/report-workflow-uploader/dist/upload/index.js"])
            self.assertIs(check, True)
            self.assertEqual(env["INPUT_PATH"], "/batch")
            self.assertEqual(env["INPUT_IF-NO-FILES-FOUND"], "error")
            self.assertEqual(env["INPUT_RETENTION-DAYS"], "1")
            self.assertEqual(env["INPUT_COMPRESSION-LEVEL"], "3")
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
        a, b, c = [51, [["A"], START]], [52, [["B"], START]], [53, [["C"], START]]
        refill = worker_reply(1, active=[b], occupied=["A", "B"], completed=[[51, "success"]], cooldown={"A": 5000})
        drained = worker_reply(2, completed=[[52, "success"], [53, "success"]])
        with (self.exchanges(workers(2, worker_reply(2)), workers(2, worker_reply(2)),
                             ("report-dispatch", [2, [], [["A"], ["B"]]], "admit"),
                             workers(2, refill, active=[a, b], rows=[[51, "", "success"], [52, "", None]]),
                             ("report-dispatch", [1, ["A", "B"], [["C"]]], "admit"),
                             workers(2, drained, active=[b, c], cooldown={"A": 5000},
                                     rows=[[52, "", "success"], [53, "", "success"]]),
                             workers(2, worker_reply(0, done=True), published=True)),
              patch.object(coordinator.time, "sleep")):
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
        start = [workers(1, worker_reply(1)), ("report-dispatch", [1, [], [["D5.A"]]], "admit")]
        done = workers(1, worker_reply(0, done=True, completed=[[51, "success"]]), published=True,
                       active=[[51, [["D5.A"], START]]], rows=[[51, "", "success"]])
        with self.exchanges(*start, done), patch.object(coordinator.time, "sleep"):
            coordinator.supervise(dispatch, "source", 1, lambda *_: execution, stage,
                                  lambda: bool(dispatch.dispatch.call_count))
        self.assertEqual([call.args for call in stage.call_args_list],
                         [(execution, "report-work-backlog-1-1"), (execution, "report-work-backlog-1-2")])
        dispatch.dispatch.assert_called_once_with(2, 0, 123, "source", (21, 1), ["D5.A"], ANY)
        dispatch.reset_mock()
        stage.side_effect = failure
        with (self.exchanges(*start), patch.object(coordinator.time, "sleep"),
              self.assertRaises(subprocess.CalledProcessError)):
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
            with (self.exchanges(workers(2, worker_reply(2)), ("report-dispatch", [2, [], [["A"], names]], "conflict")),
                  self.assertRaisesRegex(ValueError, "empty or overlapping")):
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
            gh = ["gh", "api", "--allow-escape-sequences"]
            base = "repos/" + repo + "/actions/"
            commands = [gh + ["--include", base + "runs/700"], gh + ["--include", base + "artifacts/9"],
                        gh + ["--paginate", "--slurp", base + "runs/700/attempts/2/jobs?per_page=100"]]
            self.assertEqual(fetch.call_args_list, [
                call(args, input=None, capture_output=True, timeout=120) for args in commands])

        assignment = ["report-work-backlog-2-3", None, False, 700, sha, "sha256:" + "a"*64, 1795989610000000]
        running = ["backlog / coordinate", 700, 2, "in_progress", 1795989600000000]

        def owner(reply, batch=None, jobs=None, *, run=None):
            return "report-worker-owner", [700, 2, "backlog", 3, None, run or parent.copy(), batch, jobs], reply

        first = owner("parent")
        second = owner("artifact", assignment)
        with patch.dict(env, TRURETURING_REPORT_WORKER_OWNER=os.environ["TRURETURING_REPORT_DISPATCH"]):
            api.json.reset_mock()
            with self.exchanges(first, second, owner(sha, assignment, [running])):
                self.assertEqual(coordinator.verify_worker(api, env), sha)
            self.assertEqual(api.json.call_count, 3)
            self.assertTrue(api.json.call_args.kwargs["pages"])
            for target, change, calls, rejection in [
                (parent, dict(run_attempt=3), 1, owner(None, run=dict(parent, run_attempt=3))),
                (parent, dict(status="completed"), 1, owner(None, run=dict(parent, status="completed"))),
                (artifact, dict(expired=True), 2, owner(None, [*assignment[:2], True, *assignment[3:]])),
                (artifact, dict(name="report-work-current-2-3"), 2,
                 owner(None, ["report-work-current-2-3", *assignment[1:]])),
                (job, dict(started_at="2026-11-29T22:00:11Z"), 3,
                 owner(None, assignment, [[*running[:4], 1795989611000000]])),
                (job, dict(status="completed"), 3, owner(None, assignment, [[*running[:3], "completed", running[4]]])),
            ]:
                api.json.reset_mock()
                with (self.subTest(change=change), patch.dict(target, change),
                      self.exchanges(*(first, second)[:calls - 1], rejection), self.assertRaises(ValueError)):
                    coordinator.verify_worker(api, env)
                self.assertEqual(api.json.call_count, calls)
            with (patch.object(api, "json", side_effect=[parent, artifact, [dict(jobs=[job]), dict(jobs=[job])]]),
                  self.exchanges(first, second, owner(None, assignment, [running, running])),
                  self.assertRaisesRegex(ValueError, "active phase coordinator")):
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
