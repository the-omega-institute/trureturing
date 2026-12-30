"""Exercise early report scheduling and the pinned Release transport."""

from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from functools import cache, partial
from graphlib import CycleError
from importlib import import_module
import gzip
import hashlib
from http.client import BadStatusLine, RemoteDisconnected
import io
import json
from pathlib import Path
from ssl import SSLCertVerificationError
import sys
import tempfile
import unittest
from unittest.mock import ANY, MagicMock, Mock, patch
from urllib.error import HTTPError, URLError
from urllib.parse import parse_qs, urlsplit

import report_backlog
import report_progress as progress
import report_progress_reuse as reuse
import report_compiler_units as checkpoints

from lean_artifact_inventory import Module
from lean_module_cache import expanded, finish, make_plan, shard_fingerprint, shard_row, validate_report_pair
from lean_module_dag import receipt_cache_id, unit_key, unit_row
from lean_module_remote import assembly_manifest, assembly_row, compiler_assembly
from lean_module_shards import report_paths
from lean_release_test_service import Service


class ReportReleaseService(Service):
    def api(self, path, **kwargs):
        if path.startswith("git/ref/tags/"):
            tag = path.removeprefix("git/ref/tags/")
            return {"ref": "refs/tags/" + tag, "object": {"type": "commit", "sha": self.releases[tag]["target_commitish"]}}
        return super().api(path, **kwargs)


def archive_reader(test, client, *, pinned=None):
    if not pinned:
        test.enterContext(patch.dict(progress.os.environ, TRURETURING_REPORT_ARCHIVE="", TRURETURING_REPORT_SHARD=""))
    runtime = pinned or "/publisher/reader"
    profile = Path(__file__).resolve().parents[2] / "Meta/report-publisher-facts"
    tool = "trureturing-compiled-judge-runtime"

    def resolve(command, *, env, text):
        test.assertEqual(command[:-1], ["mise", "-q", "-C", profile, "exec", "http:" + tool, "--",
                                        "mise", "-q", "which", tool, "--tool"])
        test.assertRegex(command[-1], rf"^http:{tool}@.+$")
        test.assertEqual(env["MISE_TRUSTED_CONFIG_PATHS"], str(profile))
        test.assertTrue(text)
        return runtime + "\n"

    # A migration can use separate progress and restore readers in the same test.
    commands = Mock(PIPE=progress.subprocess.PIPE)

    def isolated(reader):
        @cache
        def call(*args):
            with (patch("report_backlog.subprocess", commands),
                  patch("report_backlog.atexit", register=test.addCleanup)):
                return reader.__wrapped__(*args)
        return call

    for reader in (report_backlog._standalone_facts_reader, report_backlog._archive_checks):
        test.enterContext(patch.object(client, reader.__name__, isolated(reader)))
    commands.check_output.side_effect = resolve
    child = commands.Popen.return_value
    child.wait.return_value = 0
    child.stdin = io.StringIO()
    reply = Mock()

    def readline():
        if pinned:
            commands.check_output.assert_not_called()
        else:
            commands.check_output.assert_called_once()
        commands.Popen.assert_called_once_with([runtime, "report-archive-checks"], stdin=progress.subprocess.PIPE,
                                                stdout=progress.subprocess.PIPE, text=True, encoding="utf-8")
        request = child.stdin.getvalue()
        child.stdin.seek(0)
        child.stdin.truncate()
        test.assertTrue(request.endswith("\n"))
        return json.dumps(reply(*json.loads(request))) + "\n"

    child.stdout.readline.side_effect = readline
    return reply


class ObservedReceiptTest(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.dict(progress.os.environ, TRURETURING_REPORT_TARGETS="/reader",
                                     TRURETURING_SHARD_READER_DLL="", INPUT_OPERATION=""))
        self.run_reader = self.enterContext(patch.object(progress.subprocess, "run"))

    def test_coordinator_uses_only_the_publisher_paired_with_its_readers(self):
        import lean_module_shards

        with tempfile.TemporaryDirectory() as directory:
            package = Path(directory).resolve()
            readers = package / "tools/scripts/worktree"
            readers.mkdir(parents=True)
            runtime = package / "trureturing-compiled-judge-runtime"
            runtime.touch()
            publisher = package / "trureturing-compiler-publication"
            env = dict(TRURETURING_REPORT_WORKER_RUNTIME=str(runtime),
                       INPUT_OPERATION="coordinate", PYTHONPATH=str(readers))
            with patch.object(lean_module_shards, "__file__", str(readers / "lean_module_shards.py")):
                resolve = progress._coordinator_publication
                self.assertIsNone(resolve(lean_module_shards, env))
                publisher.touch()
                self.assertEqual(resolve(lean_module_shards, env), publisher)
                for change in (dict(INPUT_OPERATION="reuse"), dict(PYTHONPATH=""),
                               dict(TRURETURING_REPORT_WORKER_RUNTIME="relative"),
                               dict(TRURETURING_REPORT_WORKER_RUNTIME=str(publisher))):
                    self.assertIsNone(resolve(lean_module_shards, env | change))
                with patch.dict(progress.os.environ, env):
                    self.run_reader.return_value = progress.subprocess.CompletedProcess([], 0, b"{}", b"")
                    self.assertEqual(progress.observed_receipts({"compiler_dag": {"units": {}}}, {}, []), {})
                    self.run_reader.assert_called_once_with(
                        [publisher, "report-observed-receipts"], input=b"[{}, {}, []]", capture_output=True)
                    self.run_reader.reset_mock()
                    with patch.dict(progress.os.environ, PYTHONPATH=str(package / "other")):
                        self.assertEqual(progress.observed_receipts({"compiler_dag": {"units": {}}}, {}, []), {})
                    self.run_reader.assert_not_called()
                alias = package / "alias"
                alias.symlink_to(package, target_is_directory=True)
                self.assertEqual(resolve(lean_module_shards, env | {
                    "TRURETURING_REPORT_WORKER_RUNTIME": str(alias / runtime.name)}), publisher)
                publisher.unlink()
                publisher.symlink_to(runtime)
                self.assertIsNone(resolve(lean_module_shards, env))
            self.assertIsNone(resolve(lean_module_shards, env))

    def test_invalid_snapshot_keeps_the_original_error_before_worker_lookup(self):
        import lean_module_shards

        plan = dict(compiler_dag=dict(units={}))
        with patch.object(lean_module_shards, "_worker_publication", create=True,
                          side_effect=TypeError("worker failed")) as lookup:
            with self.assertRaisesRegex(KeyError, "origins"):
                progress.observed_receipts(plan, {}, [{}])
            lookup.assert_not_called()
        self.run_reader.assert_not_called()

    def test_paired_worker_signatures_and_coordinator(self):
        import lean_module_shards

        plan = dict(compiler_dag=dict(units={}))
        calls = []

        def current(root):
            calls.append(root)
            return "/current"

        def broken(root):
            calls.append(root)
            raise TypeError("worker failed")

        self.run_reader.return_value = progress.subprocess.CompletedProcess([], 0, b"{}", b"")
        for lookup, path in ((current, "/current"), (lambda: "/old", "/old"),
                             (lambda root: None, "/reader"), (None, "/reader")):
            with patch.object(lean_module_shards, "_worker_publication", lookup, create=True):
                self.assertEqual(progress.observed_receipts(plan, {}, []), {})
                self.assertEqual(self.run_reader.call_args.args[0], [path, "report-observed-receipts"])
        with patch.object(lean_module_shards, "_worker_publication", broken, create=True):
            with self.assertRaisesRegex(TypeError, "worker failed"):
                progress.observed_receipts(plan, {}, [])
        self.assertEqual(calls, [progress.ROOT, progress.ROOT])
        self.assertEqual(self.run_reader.call_count, 4)

    def test_observed_owners_use_the_original_rows_and_graph_order(self):
        units = {"z": dict(members=["b", "a"], deps=[]), "k": dict(members=["c"], deps=[])}
        plan = dict(compiler_dag=dict(coherent=True, units=units))
        entries = {k: dict(version="actions-cache", sha256="cached", bytes=5, extra=k) for k in units}
        parts = [dict(asset=n, version="v", members=[n], origins={"z": ["z", "physical", 7]})
                 for n in ("b", "a")]
        expected = progress.select_receipts(plan, entries, parts)
        self.run_reader.return_value = progress.subprocess.CompletedProcess(
            [], 0, b'{"k":["k",[]],"z":["z",[1,0]]}', b"")
        with patch.object(progress, "select_receipts", side_effect=AssertionError):
            actual = progress.observed_receipts(plan, entries, parts)
        self.assertEqual(json.dumps(actual), json.dumps(expected))
        self.assertIs(actual["z"]["physical"][0], parts[1])
        self.assertEqual(self.run_reader.call_args.args[0], ["/reader", "report-observed-receipts"])
        addresses = {k: dict(sha256="cached", bytes=5) for k in entries}
        self.assertEqual(json.loads(self.run_reader.call_args.kwargs["input"]), [units, addresses, parts])

    def test_non_wire_observations_keep_original_keys_sizes_and_first_error(self):
        plan = dict(compiler_dag=dict(units={"1": dict(members=["a"], deps=[])}))
        entry = dict(sha256="cached", bytes=10**340, version="actions-cache")
        for entries in ({1: dict(entry, bytes=1)}, {"1": entry}):
            self.assertEqual(progress.observed_receipts(plan, entries, []),
                             progress.select_receipts(plan, entries, []))
        with self.assertRaisesRegex(KeyError, "origins"):
            progress.observed_receipts(plan, {"1": {}}, [{}])
        self.run_reader.assert_not_called()

    def test_malformed_unused_fields_do_not_mask_selection_or_a_cycle(self):
        nested = []
        for _ in range(135):
            nested = [nested]
        for bad in (10**340, nested):
            for field in ("sha256", "asset", "members", "origin"):
                with self.subTest(field=field, nested=isinstance(bad, list)):
                    entry = dict(sha256="cache", bytes=1)
                    part = dict(asset="a", version="v", members=["x"],
                                origins={"unused": ["id", "physical", 1]})
                    if field == "sha256":
                        entry[field] = bad
                    elif field == "origin":
                        part["origins"]["unused"][1] = bad
                    else:
                        part[field] = bad
                    unit = dict(members=["x"], deps=[])
                    args = (dict(compiler_dag=dict(units={"Mixed": unit})),
                            {"Mixed": dict(sha256="ok", bytes=1), "unused": entry}, [part])
                    # A list in an origin is already unhashable in the original reader.
                    if field == "origin" and isinstance(bad, list):
                        with self.assertRaisesRegex(TypeError, "unhashable"):
                            progress.observed_receipts(*args)
                        continue
                    self.assertEqual(progress.observed_receipts(*args), progress.select_receipts(*args))
                    unit["deps"] = ["Mixed"]
                    with self.assertRaises(CycleError):
                        progress.observed_receipts(*args)
        self.run_reader.assert_not_called()

    def test_reader_compatibility_does_not_swallow_failure_or_invalid_indices(self):
        plan = dict(compiler_dag=dict(coherent=True, units={"a": dict(members=["x"], deps=[])}))
        old = b"usage: trureturing-compiler-publication checkout|environment|recheck|release|compiler\n"
        self.run_reader.side_effect = [
            progress.subprocess.CompletedProcess([], code, out, err) for code, out, err in (
                (1, b"", old), (2, b"", b"report receipts require the rolling reader\n"),
                (1, b"", b"broken publisher"), (0, b'{"a":["a",[-1]]}', b""), (0, b"{}", b""),
            )]
        remote = Mock()
        remote.physical_checkpoints.return_value = []
        for failure in (None, None, progress.subprocess.CalledProcessError, ValueError, None):
            if failure:
                with self.assertRaises(failure):
                    progress.current_compilers(plan, remote)
            else:
                self.assertEqual(progress.current_compilers(plan, remote), {})
        self.assertEqual(remote.physical_checkpoints.call_count, 5)
        remote.poll.assert_not_called()


class ProgressTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.service = ReportReleaseService()
        self.source = "a" * 40
        self.mathlib = "b" * 40
        self.mathlib_version = "v1.2.3"
        self.targets = {
            "D5.A": dict(key="1" * 64, compiler_input="4" * 64, deps=[], report_inputs=["D5.A"]),
            "D5.B": dict(key="2" * 64, compiler_input="5" * 64, deps=["D5.A"], report_inputs=["D5.B", "Reg.Claim"]),
            "Reg.Claim": dict(key="6" * 64, deps=[]),
        }
        self.modules = {
            n: Module("trureturing", Path(n + ".lean"), Path("."), report="report_inputs" in row)
            for n, row in self.targets.items()
        }
        compiler = {n: dict(key=row.get("compiler_input", row["key"]), deps=row["deps"], shard=n)
                    for n, row in self.targets.items()}
        self.compiler = dict(schema=progress.SCHEMA, source=self.source, kind="compiler", inherited={},
                             version="lean-modules-" + self.source, mathlib=self.mathlib, source_only=True,
                             mathlib_version=self.mathlib_version, targets=compiler,
                             shards={n: shard_row(self.mathlib, self.mathlib_version, compiler, n, [n],
                                                  kind="compiler") for n in compiler})
        self.enterContext(patch.object(progress, "checkout_targets", return_value=(self.modules, self.targets)))
        fingerprint = partial(shard_fingerprint, kind="report")
        self.enterContext(patch.object(progress, "report_fingerprint", fingerprint))
        self.enterContext(patch("restore_report_progress.report_fingerprint", fingerprint))
        self.enterContext(patch.object(progress, "publisher"))
        self.enterContext(patch("lean_module_remote.publisher"))
        runtime = "/publisher/facts"
        self.enterContext(patch.dict(progress.os.environ, TRURETURING_REPORT_LANES=runtime,
                                     TRURETURING_REPORT_OWNER_LANES=runtime, TRURETURING_REPORT_WAVE=runtime,
                                     TRURETURING_REPORT_PUBLICATION=runtime, TRURETURING_REPORT_ROW=runtime))
        archive_reader(self, progress, pinned=runtime).side_effect = self.publisher_reply
        self.remote = self.make_remote(kind="report")

    def publisher_reply(self, operation, request):
        if operation == "report-row":
            mathlib, key, pairs = request
            self.assertEqual(mathlib, self.mathlib)
            first = "1938c382f3a515b91639dbd23416b53c24e130c37cc2c938dfa0402e1f29a034"
            second = "8640f9a212135e5a28f20fd2f34a8c7cb6049c385839827bf1c41ac3fca0c689"
            both = "4fa3d06a58892c5afa378053e0aa783cea333b9012e24e53dd25b1b0534b06a5"
            asset, members, fingerprint = {
                "v1.2.3-D5.A.tar.gz": ("v1.2.3-D5.A.tar.gz-report", ["D5.A"], first),
                "v1.2.3-D5.B.tar.gz": ("v1.2.3-D5.B.tar.gz-report", ["D5.B"], second),
                "v1.2.3-D5.A.part1.tar.gz": ("v1.2.3-D5.A.part1.tar.gz-report", ["D5.A"], first),
                "v1.2.3-D5.tar.gz": ("v1.2.3-D5.tar.gz-report", ["D5.A", "D5.B"], both),
                self.mathlib + "-D5.A.tar.gz": (self.mathlib + "-D5.A.tar.gz-report", ["D5.A"], first),
                self.mathlib + "-D5.A": (self.mathlib + "-D5.A-report", ["D5.A"], first),
            }[key]
            self.assertCountEqual(pairs, [[n, self.targets[n]["key"]] for n in members])
            return dict(members=members, asset=asset, key=asset, fingerprint=fingerprint, artifact_kind="report")
        publication = [str(self.root), self.source, self.mathlib, self.mathlib_version]
        weights = {"D5.A": 1, "D5.B": 1}
        a, b = "D5.A-early-1", "D5.B-early-1"
        for command, inputs, reply in (
            ("report-publication", [*publication, None], self.source),
            ("report-publication", [*publication, [0, 1]], self.source),
            ("report-wave", [True, ["D5.A", "D5.B"], [[["D5.A", "D5.B"], []]]], "admit"),
            ("report-owner-lanes", [1, weights], [["D5.A", "D5.B"]]),
            ("report-owner-lanes", [2, weights], [["D5.A"], ["D5.B"]]),
            ("report-owner-lanes", [1, {"combined": 2}], [["combined"]]),
            ("report-lanes", [list(weights), [["D5.A", "D5.B"]]], "admit"),
            ("report-lanes", [list(weights), [["D5.A"], ["D5.B"]]], "admit"),
            ("report-lanes", [[a, b], [[a, b]]], "admit"),
            ("report-lanes", [[a, b], [[a], [b]]], "admit"),
            ("report-lanes", [[a, b], [[a, a]]], "assignment"),
            ("report-lanes", [[a, b], [[a]]], "assignment"),
            ("report-lanes", [[a], [[a]]], "admit"),
        ):
            if (operation, request) == (command, inputs):
                return reply
        self.fail((operation, request))

    def test_inherited_compiler_receipt_retries_only_the_release_tag_get(self):
        tag = self.compiler["version"]
        path = "releases/tags/" + tag
        url = f"https://api.github.com/repos/{progress.host.REPO}/{path}"
        row = {"version": tag, "asset": "compiled.tar.gz", "bytes": 35, "sha256": "b"*64}
        release = dict(id=91, tag_name=tag, draft=False, assets=[
            dict(name=row["asset"], size=35, digest="sha256:" + row["sha256"], state="uploaded")])
        for failure in (HTTPError(url, 502, "Bad Gateway", {}, io.BytesIO(b'{"message":"Server Error"}')),
                        RemoteDisconnected("Remote end closed connection without response")):
            with self.subTest(failure=failure):
                remote = checkpoints.ReportCompilerInputs(self.root)
                remote.http.token = "test-token"
                response = io.BytesIO(json.dumps(release).encode())
                with (patch.object(remote.http.opener, "open", side_effect=[failure, response]) as open_request,
                      patch.object(checkpoints.time, "sleep") as sleep):
                    self.assertEqual(remote.confirmed({"group": row}), {"group": row})
                    self.assertEqual(remote.confirmed({"group": row}), {"group": row})
                self.assertEqual([(c.args[0].get_method(), c.args[0].full_url) for c in open_request.call_args_list],
                                 [("GET", url), ("GET", url)])
                sleep.assert_called_once_with(1)

    def test_inherited_compiler_receipt_shares_one_release_tag_retry_budget(self):
        tag = self.compiler["version"]
        url = f"https://api.github.com/repos/{progress.host.REPO}/releases/tags/{tag}"
        row = {"version": tag, "asset": "compiled.tar.gz", "bytes": 35, "sha256": "b"*64}
        remote = checkpoints.ReportCompilerInputs(self.root)
        remote.http.token = "test-token"
        # Supply enough failures to exercise a second retry loop if one is present.
        failures = []
        for _ in range(4):
            failures.extend(RemoteDisconnected() for _ in range(3))
            failures.append(HTTPError(url, 503, "Service Unavailable", {}, io.BytesIO(b"unavailable")))
        with (patch.object(remote.http.opener, "open", side_effect=failures) as open_request,
              patch.object(checkpoints.time, "sleep") as sleep,
              self.assertRaisesRegex(progress.host.GitHubCommandError, "HTTP 503: unavailable")):
            remote.confirmed({"group": row})
        self.assertEqual([(c.args[0].get_method(), c.args[0].full_url) for c in open_request.call_args_list],
                         [("GET", url)] * 4)
        self.assertEqual([c.args[0] for c in sleep.call_args_list], [1, 2, 4])

    def test_release_tag_metadata_retries_are_bounded_and_preserve_errors(self):
        tag = "releases/tags/lean-modules-" + "a"*40
        inventory = ("actions/caches?ref=refs%2Fheads%2Fdev&key=lean-report-unit-v1-"
                     "&sort=created_at&direction=desc&per_page=100&page=2")
        disconnect = RemoteDisconnected("Remote end closed connection without response")
        for path, method, status, cause, count in (
            (tag, "GET", 500, None, 4),
            (tag, "GET", 502, None, 4),
            (tag, "GET", 503, None, 4),
            (tag, "GET", 504, None, 4),
            (tag, "GET", 404, None, 1),
            (tag, "GET", 403, None, 1),
            (tag, "GET", 429, None, 1),
            (tag, "GET", 401, disconnect, 1),
            (tag, "GET", 403, disconnect, 1),
            (tag, "GET", 404, disconnect, 1),
            (tag, "GET", 429, disconnect, 1),
            (tag, "POST", 502, None, 1),
            ("releases", "POST", 502, None, 1),
            ("actions/caches", "GET", 502, None, 1),
            (inventory, "GET", None, disconnect, 1),
            (inventory, "POST", 502, None, 1),
            (inventory.replace("unit-v1-", "unit-v1-extra"), "GET", None, disconnect, 1),
            (checkpoints.ENDPOINT + "2", "GET", None, disconnect, 1),
            (tag, "GET", None, disconnect, 4),
            (tag, "POST", None, disconnect, 1),
            ("releases/assets/91", "GET", None, disconnect, 1),
            (tag, "GET", None, URLError(SSLCertVerificationError("certificate verify failed")), 1),
            (tag, "GET", None, BadStatusLine("invalid status"), 1),
            (tag, "GET", None, None, 1),
        ):
            with self.subTest(path=path, method=method, status=status, cause=cause):
                remote = checkpoints.ReportCompilerInputs(self.root)
                stderr = f"HTTP {status}: unavailable" if status else "GitHub connection interrupted"
                failures = [progress.host.GitHubCommandError(1, ["GitHub", method], stderr=stderr) for _ in range(count)]
                for failure in failures:
                    failure.__cause__ = cause
                with (patch.object(remote.http, "api", side_effect=failures) as api,
                      patch.object(checkpoints.time, "sleep") as sleep,
                      self.assertRaises(progress.host.GitHubCommandError) as raised):
                    remote.api(path, method)
                self.assertIs(raised.exception, failures[-1])
                self.assertEqual(api.call_count, count)
                self.assertEqual([c.args[0] for c in sleep.call_args_list], [1, 2, 4][:count-1])

    def test_release_tag_metadata_retries_respect_the_deadline(self):
        for stderr, cause in (("HTTP 504: unavailable", None), ("GitHub connection interrupted", RemoteDisconnected())):
            with self.subTest(stderr=stderr):
                remote = checkpoints.ReportRemote(self.root, deadline=101)
                failure = progress.host.GitHubCommandError(1, ["GitHub", "GET"], stderr=stderr)
                failure.__cause__ = cause
                with (patch.object(remote.http, "api", side_effect=failure) as api,
                      patch.object(checkpoints.time, "monotonic", return_value=100),
                      patch.object(checkpoints.time, "sleep") as sleep,
                      self.assertRaises(progress.host.GitHubCommandError) as raised):
                    remote.api("releases/tags/" + self.compiler["version"])
                self.assertIs(raised.exception, failure)
                api.assert_called_once()
                sleep.assert_not_called()

    def write_report(self, root, name):
        source = self.modules[name].source
        (root / source).write_text("def exampleValue := 0\n")
        import_module("test-restore-report-progress").write_module_report(root, name, source)

    def make_remote(self, *, kind, lane=None, lanes=1):
        remote = progress.Remote(self.root, kind=kind, lane=lane, lanes=lanes)
        remote.http = self.service
        remote.current = lambda: None
        return remote

    def prepare(self, workers):
        return progress.prepare(self.root, self.source, self.compiler, workers, self.remote, 123, 2)

    def legacy_snapshot(self, workers):
        def group(name):
            fingerprint = shard_fingerprint(self.mathlib, self.targets, [name], kind="report")
            return dict(members={name: self.targets[name]["key"]}, fingerprint=fingerprint,
                        asset=f"early-report-{fingerprint}.tar.gz")

        first, second = "D5.A-early-1", "D5.B-early-1"
        return dict(schema="report-progress-v1", source=self.source, mathlib=self.mathlib,
                    compiler_plan_digest=progress.digest(self.compiler),
                    groups={first: group("D5.A"), second: group("D5.B")},
                    lanes={1: [[first, second]], 2: [[first], [second]]}[workers])

    def test_rejected_signature_gets_a_fresh_redirect_and_preserves_the_range(self):
        http = checkpoints.ReportCompilerInputs(self.root).http
        expired = "https://release-assets.githubusercontent.com/expired"
        fresh = "https://release-assets.githubusercontent.com/fresh"
        def redirect(location):
            return MagicMock(status=302, headers={"Location": location})
        rejected = progress.host.GitHubCommandError(1, ["GitHub", "GET"], stderr="HTTP 618:")
        response = Mock()
        with (patch.object(checkpoints.time, "time_ns", side_effect=[1, 2]),
              patch.object(checkpoints.GitHubHTTP, "request",
                           side_effect=[redirect(expired), rejected, redirect(fresh), response]) as request):
            self.assertIs(http.open_asset({"id": 17, "name": "split.json"}, "source", {"Range": "bytes=2-5"}),
                          response)
        urls = [call.args[0] for call in request.call_args_list]
        self.assertEqual(urls[0].split("?")[0], urls[2].split("?")[0])
        origins = [parse_qs(urlsplit(url).query) for url in urls[::2]]
        self.assertEqual([query["report_refresh"] for query in origins], [["1"], ["2"]])
        self.assertEqual(urls[1::2], [expired, fresh])
        for call in request.call_args_list:
            self.assertEqual(call.kwargs["headers"]["Range"], "bytes=2-5")
            self.assertNotIn("Authorization", call.kwargs["headers"])
            self.assertFalse(call.kwargs["authenticate"])

    def test_formal_index_identifies_uploaded_archives_without_reading_the_header(self):
        group = "D5.A"
        row = dict(fingerprint="4" * 64, bytes=90, sha256="3" * 64, members=[group], asset="a", version="v")
        index = dict(kind="report", targets={group: dict(self.targets[group], shard=group)}, shards={group: row})
        layout = dict(source=self.source, mathlib=self.mathlib)
        with (patch.object(progress, "cached_report_addresses", return_value=set()),
              patch.object(progress, "published_report_index", return_value=(index, self.remote)) as previous,
              patch.object(self.remote, "confirmed", return_value={group: row}),
              patch.object(progress, "read_progress_layout", return_value=None),
              patch("restore_report_progress.report_candidates", autospec=True) as candidates,
              patch.object(self.remote, "catalog", return_value=(None, {"a": {}})),
              patch.object(self.remote, "matches_checkpoint", return_value=False) as read_header):
            def observe(candidate):
                candidates.return_value = {group: candidate}
                return progress.wave_evidence(layout, self.targets, {group: candidate}, self.remote, None)[3]
            self.assertEqual(observe(row), {group})
            read_header.assert_not_called()
            for change in [dict(sha256="5" * 64), dict(bytes=91), dict(fingerprint="6" * 64)]:
                self.assertEqual(observe(dict(row, **change)), set())
            self.assertEqual(read_header.call_count, 3)
            previous.assert_called_once()

    def test_worker_layout_uses_published_digest_and_reads_older_json_encodings(self):
        name = progress.OWNER_LAYOUT
        tag = self.remote.version(self.source)
        layout = {"members": ["D5.A"]}
        self.assertFalse(self.remote.matches_publication_layout(tag, name, layout))
        self.remote.save_publication_layout(tag, layout, name)
        self.service.reads.clear()
        self.assertTrue(self.remote.matches_publication_layout(tag, name, layout))
        self.assertEqual(self.service.reads, [])

        asset = self.remote.catalog(tag)[1][name]
        old = json.dumps(layout, indent=2).encode()
        asset.update(size=len(old), digest="sha256:" + hashlib.sha256(old).hexdigest())
        self.service.files[tag, name] = old
        self.assertTrue(self.remote.matches_publication_layout(tag, name, layout))
        self.assertFalse(self.remote.matches_publication_layout(tag, name, {"members": ["D5.B"]}))
        self.assertEqual([row[0] for row in self.service.reads], [name, name])
        asset["digest"] = "sha256:" + "0" * 64
        with self.assertRaisesRegex(ValueError, "differs from metadata"):
            self.remote.matches_publication_layout(tag, name, layout)

    def test_reuse_rejects_invalid_publication_before_reading_the_owner_layout(self):
        layout = self.prepare(1)
        parent = {"run": 123, "attempt": 2}
        batch = dict(parent=parent, layout=layout, lanes=[{}])
        args = (self.root, batch, self.compiler, self.source, parent, 0, self.remote)
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_PUBLICATION="/pinned/reader"),
              patch.object(reuse, "check_tag") as remote,
              patch.object(progress, "checkout", side_effect=AssertionError),
              patch.object(progress, "publication_mathlib", side_effect=AssertionError)):
            reader = archive_reader(self, progress, pinned="/pinned/reader")
            reader.return_value = None
            with self.assertRaisesRegex(ValueError, "protected assignment"):
                reuse.worker_inputs(*args)
            reader.assert_called_once_with("report-publication", [
                str(self.root), self.source, self.mathlib, self.mathlib_version, [0, 1]])
            reader.return_value = self.source
            batch["lanes"] *= 65
            with self.assertRaisesRegex(ValueError, "protected assignment"):
                reuse.worker_inputs(*args)
            reader.assert_called_once()
            remote.assert_not_called()

    def test_lightweight_worker_uses_checked_keys_and_preserves_utility(self):
        layout = self.prepare(1)
        name = "D5.A"
        row = shard_row(self.mathlib, self.mathlib_version, self.targets, name, [name], kind="report",
                        compiler_key=self.compiler["shards"][name]["key"])
        parent = {"run": 123, "attempt": 2}
        scope = dict(modules=[name], owners=[name], legacy=[], previous=[])
        metadata = [str(self.modules[name].source), ".", {"claimModule": "Reg.Claim"}]
        batch = dict(parent=parent, layout=layout, lanes=[scope],
                     reuse={"modules": {name: metadata}, "shards": {name: row}, "cached": [name]})
        self.service.reads.clear()
        _, modules, targets, plan, cached = reuse.worker_inputs(self.root, batch, self.compiler, self.source,
                                                       parent, 0, self.remote)
        self.assertEqual(cached, {name})
        self.assertNotIn(progress.OWNER_LAYOUT, [row[0] for row in self.service.reads])
        address = f"lean-report-facet-v1-{self.targets[name]['key']}-{'a' * 64}-100-{self.source}"
        batch["reuse"]["cached"] = {name: address, "D5.Unassigned": "other"}
        *_, selected = reuse.worker_inputs(self.root, batch, self.compiler, self.source, parent, 0, self.remote)
        self.assertEqual(selected, {name: address})
        self.assertEqual(targets[name]["key"], self.targets[name]["key"])
        self.assertEqual(modules[name].report_utility, metadata[2])
        self.assertEqual(plan["shards"][name], row)
        for key in (f"{self.mathlib}-{name}.tar.gz", f"{self.mathlib}-{name}"):
            row["asset"] = row["key"] = key + "-report"
            with self.subTest(key=key):
                reuse.worker_inputs(self.root, batch, self.compiler, self.source, parent, 0, self.remote)
        row["fingerprint"] = "f" * 64
        with self.assertRaisesRegex(ValueError, "physical owner"):
            reuse.worker_inputs(self.root, batch, self.compiler, self.source, parent, 0, self.remote)

    def test_lightweight_worker_cache_hits_partial_and_misses(self):
        names = {"D5.A", "D5.B"}
        scope = dict(modules=sorted(names), owners=[], previous=[], legacy=[])
        plan = dict(kind="report", mathlib=self.mathlib, version=self.remote.version(self.source), shards={})
        for found in (names, {"D5.A"}, set()):
            with (self.subTest(found=found), patch.object(reuse, "restore_actions", return_value=found),
                  patch.object(progress, "materialize", side_effect=AssertionError("unexpected extraction"))):
                complete = reuse.reuse_reports(self.root, scope, self.modules, self.targets,
                                               plan, self.remote, None, "bridge")
            self.assertEqual(complete, found == names)

    def test_partial_hits_survive_setup_and_only_missing_modules_reach_extraction(self):
        from contextlib import nullcontext
        layout = self.prepare(1)
        version = self.remote.version(self.source)
        scope = dict(modules=["D5.A", "D5.B"], owners=[], previous=[], legacy=[])
        plan = dict(kind="report", mathlib=self.mathlib, version=version, shards={})
        paths = [self.root / progress.PROJECT_BUILD / path for path in report_paths("D5.A")]
        for path in paths:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"verified report facet")
        with (patch.dict(progress.os.environ, RUNNER_TEMP=str(self.root), LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch.object(reuse, "restore_actions", return_value={"D5.A"}),
              patch.object(progress, "report_cache_batch", return_value=nullcontext(Mock()))):
            self.assertFalse(reuse.reuse_reports(self.root, scope, self.modules, self.targets, plan, self.remote,
                                                 None, "bridge", checkpoint=self.root / progress.REUSE_CHECKPOINT))
            compiler = Mock()
            compiler.confirmed.return_value = {}
            self.remote.latest = lambda: None
            compiler.latest.return_value = None
            with (patch.object(progress, "compiler_status", return_value=None),
                  patch.object(progress, "current_compilers", return_value={}),
                  patch("restore_report_progress.restore_actions", return_value=set()) as download,
                  patch.object(progress, "cache_ready_modules") as extract):
                status = progress.run_owner_lane(self.root, layout, self.compiler, scope, (123, 2), self.remote,
                                                 compiler, progress.ReportProgress(0, 2, unit="modules"),
                                                 self.modules, self.targets)
            self.assertEqual(status, "incomplete wave")
            self.assertEqual(download.call_args.args[4], {"D5.B"})
            self.assertEqual(set(extract.call_args.args[7]), {"D5.B"})
            owned = set(scope["modules"])
            empty = (set(), set())
            self.assertEqual(progress.resume_local_reports(self.root, version + "-other", self.targets, owned), empty)
            changed = {**self.targets, "D5.A": {"key": "f" * 64}}
            self.assertEqual(progress.resume_local_reports(self.root, version, changed, owned), empty)
            paths[0].write_bytes(b"replaced during setup")
            self.assertEqual(progress.resume_local_reports(self.root, version, self.targets, owned), empty)
            paths[0].unlink()
            self.assertEqual(progress.resume_local_reports(self.root, version, self.targets, owned), empty)

    def test_lightweight_worker_copies_full_previous_owner_with_confirmed_singletons(self):
        names = {"D5.A", "D5.B"}
        scope = dict(modules=sorted(names), owners=["D5"], previous=sorted(names), legacy=[])
        plan = dict(kind="report", mathlib=self.mathlib, version=self.remote.version(self.source),
                    shards={"D5": {"members": sorted(names)}})
        def copy(root, modules, targets, remote, plan, groups, inputs, base, *, cache_confirmed, reuse_only):
            self.assertTrue(reuse_only)
            self.assertEqual(cache_confirmed, names)
            return set(groups)
        with (patch.object(reuse, "restore_actions", return_value=names),
              patch.object(reuse, "verified_reports", return_value=set()),
              patch.object(progress, "published_report_index", return_value=({"kind": "report"}, self.remote)),
              patch.object(progress, "publish_groups", side_effect=copy) as publish):
            self.assertTrue(reuse.reuse_reports(self.root, scope, self.modules, self.targets, plan, self.remote,
                                              None, "bridge", cached=names))
        publish.assert_called_once()

    def test_lightweight_worker_recovers_partial_previous_and_requires_cache_ack(self):
        from contextlib import nullcontext
        scope = dict(modules=["D5.A", "D5.B"], owners=[], previous=["D5.B"], legacy=[])
        plan = dict(kind="report", mathlib=self.mathlib, version=self.remote.version(self.source), shards={})
        for ack in ({"D5.B"}, set()):
            def install(root, modules, targets, index, missing, remote, destination, kind, *, restored):
                self.assertEqual(missing, {"D5.B"})
                restored.update(missing)
            with (self.subTest(ack=ack), patch.object(reuse, "restore_actions", return_value={"D5.A"}),
                  patch.object(progress, "published_report_index", return_value=({"kind": "report"}, self.remote)),
                  patch.object(progress, "restore_artifacts", side_effect=install),
                  patch.object(progress, "report_cache_batch", return_value=nullcontext(Mock())),
                  patch.object(progress, "cache_local_reports", return_value=ack) as put,
                  patch.object(progress, "materialize", side_effect=AssertionError("unexpected extraction"))):
                complete = reuse.reuse_reports(self.root, scope, self.modules, self.targets, plan, self.remote, None, "bridge")
            self.assertEqual(set(put.call_args.args[3]), {"D5.B"})
            self.assertEqual(complete, bool(ack))

    def test_lightweight_worker_defers_missing_owner_snapshot_to_source_pinned_work(self):
        folder = self.root / "report-progress"
        folder.mkdir()
        progress.write(folder / "report-plan.json", {"lanes": [["legacy"]]})
        output = self.root / "output"
        with patch.dict(progress.os.environ, RUNNER_TEMP=str(self.root), GITHUB_OUTPUT=str(output)):
            reuse.main()
        self.assertEqual(output.read_text(), "complete=false\n")

    def test_primary_plan_and_partition_survive_retry(self):
        layout = self.prepare(2)
        self.assertEqual(layout["compiler_parent"], {"run": 123, "attempt": 2})
        self.assertEqual(layout["lanes"], [["D5.A"], ["D5.B"]])
        self.assertEqual(layout["groups"]["D5.B"]["members"], {"D5.B": "2" * 64})
        tag = self.remote.version(self.source)
        self.assertEqual(json.loads(self.service.files[tag, progress.OWNER_LAYOUT]), layout)
        self.assertEqual(self.prepare(1), layout)
        self.assertEqual(self.service.uploads, 1)
        self.targets["D5.B"]["key"] = "3" * 64
        with self.assertRaisesRegex(ValueError, "pinned inputs"):
            self.prepare(2)

    def test_new_compiler_attempt_with_changed_units_and_seeds_reuses_the_durable_groups(self):
        original = self.prepare(2)
        # A fresh owner layout would combine both reports in the recovered shard.
        self.compiler["shards"] = {"combined": {"members": list(self.targets)}}
        for row in self.compiler["targets"].values():
            row["shard"] = "combined"
        self.compiler["compiler_dag"] = dict(coherent=True, units={}, seeds={
            "owners": {n: "recovered" for n in self.targets}, "rows": {"recovered": {"asset": "completed.tar.gz"}}})
        self.assertEqual(progress.owner_layout(self.compiler, self.targets, 2)["groups"].keys(), {"combined"})
        resumed = progress.prepare(self.root, self.source, self.compiler, 2, self.remote, 123, 3)
        self.assertEqual(resumed, original)
        self.assertEqual(self.service.uploads, 1)
        self.compiler["targets"]["Reg.Claim"]["key"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "compiler target inputs"):
            self.prepare(2)

    def test_saved_layout_must_cover_all_exact_report_inputs_once(self):
        layout = self.legacy_snapshot(2)
        layout["compiler_parent"] = {"run": 123, "attempt": 2}
        progress.check_layout(layout, self.compiler, self.targets)
        first, second = layout["groups"]
        cases = [
            (dict(lanes=[[first, first]]), "every group exactly once"),
            (dict(lanes=[[first]]), "every group exactly once"),
            (dict(groups={"\ud800": layout["groups"][first]}, lanes=[["\ud800"]]),
             "invalid report progress group or membership"),
            (dict(groups={first: layout["groups"][first]}, lanes=[[first]]), "omit pinned inputs"),
            (dict(groups={first: layout["groups"][first], second: layout["groups"][first]}), "pinned inputs"),
            (dict(groups={**layout["groups"], first: dict(layout["groups"][first], asset="other")}), "fingerprint"),
            (dict(groups={**layout["groups"], first: dict(layout["groups"][first], fingerprint="f" * 64)}),
             "fingerprint"),
            (dict(source="f" * 40), "source"),
            (dict(mathlib="f" * 40), "mathlib"),
        ]
        for changes, diagnostic in cases:
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, diagnostic):
                progress.check_layout(dict(layout, **changes), self.compiler, self.targets)

    def test_publisher_checks_durable_lanes_separately_from_waves(self):
        groups = {"a": {}, "b": {}}
        with patch.dict(progress.os.environ, TRURETURING_REPORT_LANES="/pinned/reader"):
            check = archive_reader(self, progress, pinned="/pinned/reader")
            check.return_value = "admit"
            progress.check_lanes(groups, [["b", "a"]])
            check.assert_called_once_with("report-lanes", [["a", "b"], [["b", "a"]]])
            for reply, lanes, message in [
                ("layout", [[]], "invalid report progress groups"),
                ("assignment", [["a"], ["a"]], "every group exactly once"),
                (None, [["b", "a"]], "invalid report lane check response"),
            ]:
                check.return_value = reply
                with self.assertRaisesRegex(ValueError, message):
                    progress.check_lanes(groups, lanes)

    def test_malformed_lane_names_retain_python_failure_order(self):
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_LANES=""),
              patch.object(progress, "_standalone_facts_reader") as resolve,
              patch.object(progress, "_archive_checks") as reader):
            for groups, lanes in [(None, []), ({}, None), ({}, ["a"]), ({"a": {}}, [[{}], []]),
                                  ({"a": {}}, [[{}]] * 257)]:
                with self.assertRaisesRegex(ValueError, "invalid report progress groups"):
                    progress.check_lanes(groups, lanes)
            with self.assertRaisesRegex(ValueError, "every group exactly once"):
                progress.check_lanes({}, [[{}]])
            with self.assertRaisesRegex(ValueError, "every group exactly once"):
                progress.check_lanes({"a": {}}, [[1]])
            with self.assertRaisesRegex(TypeError, "unhashable"):
                progress.check_lanes({"a": {}}, [[{}]])
            progress.check_lanes({"\ud800": {}}, [["\ud800"]])
            resolve.assert_not_called()
            reader.assert_not_called()

    def test_initial_owner_assignment_uses_the_pinned_publisher(self):
        groups = {"B": {"members": [1, 2]}, "A": {"members": [1]}}
        with patch.dict(progress.os.environ, TRURETURING_REPORT_OWNER_LANES="/pinned/reader"):
            check = archive_reader(self, progress, pinned="/pinned/reader")
            check.return_value = [["B"], ["A"]]
            self.assertEqual(progress.assign_groups(groups, 64), [["B"], ["A"]])
            check.assert_called_once_with("report-owner-lanes", [2, {"B": 2, "A": 1}])
            for bad in (None, [["A", "B"]], ["A", "B"], [["B"], []], [["A"], ["A"]],
                        [["A"], ["C"]], [["A"], [[]]], [["B", "A"], []]):
                with self.subTest(response=bad), self.assertRaisesRegex(ValueError, "invalid report owner lane response"):
                    check.return_value = bad
                    progress.assign_groups(groups, 2)

    def test_owner_assignment_keeps_large_counts_and_zero_weights(self):
        groups = {str(i): {"members": []} for i in range(257)}
        expected = [sorted(groups)] + [[] for _ in range(256)]
        reader_commands(self, ("report-owner-lanes", [257, dict.fromkeys(groups, 0)], expected))
        self.assertEqual(progress.assign_groups(groups, 257), expected)

    def test_standalone_owner_and_saved_lanes_share_the_profile_reader(self):
        groups = {"B": {"members": [1, 2]}, "A": {"members": [1]}}
        reader_commands(self, ("report-owner-lanes", [1, {"B": 2, "A": 1}], [["B", "A"]]),
                        ("report-lanes", [["B", "A"], [["B", "A"]]], "admit"),
                        ("report-lanes", [[], []], "admit"),
                        ("report-lanes", [["B", "A"], [["A"]]], "assignment"))
        lanes = progress.assign_groups(groups, 1)
        self.assertEqual(lanes, [["B", "A"]])
        progress.check_lanes(groups, lanes)
        progress.check_lanes({}, [])
        with self.assertRaisesRegex(ValueError, "every group exactly once"):
            progress.check_lanes(groups, [["A"]])

    def test_empty_owners_and_invalid_assignment_inputs_do_not_open_a_reader(self):
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_OWNER_LANES=""),
              patch.object(progress, "_standalone_facts_reader") as resolve,
              patch.object(progress, "_archive_checks") as reader):
            self.assertEqual(progress.assign_groups({}, 0), [])
            with self.assertRaises(ValueError):
                progress.assign_groups({"A": {"members": [1]}}, 0)
            with self.assertRaises(ValueError):
                progress.assign_groups({"\ud800": {"members": [1]}}, 1)
            resolve.assert_not_called()
            reader.assert_not_called()

    def test_preparation_recovers_interrupted_layout_reservation(self):
        tag = self.remote.version(self.source)
        _, assets = self.remote.catalog(tag, create=True)
        starter = dict(name=progress.OWNER_LAYOUT, size=0, state="starter", id=991)
        self.service.releases[tag]["assets"].append(starter)
        assets[progress.OWNER_LAYOUT] = starter
        self.assertEqual(self.prepare(1)["schema"], "report-progress-v1")
        self.assertEqual([a["state"] for a in self.service.releases[tag]["assets"]], ["uploaded"])

    def test_prepare_groups_published_reads_before_binding_the_unit_inventory(self):
        units = {k: {"members": [f"{k}.M{i}" for i in range(32)], "id": k * 64} for k in "abcd"}
        shards = {g: {"members": units[x]["members"] + units[y]["members"]}
                  for g, x, y in [("left", "a", "c"), ("right", "b", "d")]}
        targets = {n: dict(key="a" * 64, deps=[], report_inputs=[n])
                   for u in units.values() for n in u["members"]}
        modules = dict.fromkeys(targets, self.modules["D5.A"])
        plan = dict(self.compiler, compiler_dag={"coherent": True})
        groups = {g: row["members"] for g, row in shards.items()}
        receipts = [[k, units[k]["members"]] for k in "abcd"]
        ready = [2, 4, {n: [n] for n in targets}, [], [], [], [], groups, ["left", "right"], receipts, {}]
        lanes = [{"units": [x, y], "owners": [], "modules": sorted(units[x]["members"] + units[y]["members"])}
                 for x, y in ("ab", "cd")]
        reads = [[[k, [[n, g] for n in units[k]["members"]]] for k, g in zip(keys, ("left", "right"))]
                 for keys in ("ab", "cd")]
        grouped = [[["a", "c"], sorted(groups["left"])], [["b", "d"], sorted(groups["right"])]]
        reader_commands(self, ("report-ready-wave", ready, lanes), ("report-group-reads", reads, grouped))
        with (patch.dict(progress.os.environ, LEAN_REPORT_CACHE_BRIDGE=""),
              patch.object(progress, "check_inputs", return_value=(modules, targets)),
              patch.object(progress, "ensure_owner_layout", return_value={}),
              patch.object(progress, "warm_compilers", return_value={}),
              patch.object(progress, "current_compilers", return_value={}),
              patch.object(progress.report_units, "producer_fact_graph", return_value=({}, {})),
              patch.object(progress, "compiler_report_units", return_value=units),
              patch.object(progress, "paired_rows", return_value=shards),
              patch.object(progress, "wave_evidence", return_value=({}, set(), set(), set(shards)))):
            execution = progress.prepare(self.root, self.source, plan, 2, self.remote, 123, 2, compiler_remote=Mock())
        self.assertEqual(len(execution["lanes"]), 2)
        for lane, keys, shard in zip(execution["lanes"], ["ac", "bd"], ["left", "right"]):
            self.assertEqual(lane["source_shards"], [shard])
            self.assertEqual(lane["modules"], sorted(shards[shard]["members"]))
            self.assertEqual(lane["unit_ids"], {k: units[k]["id"] for k in keys})

    def test_ready_microbatches_leave_incomplete_siblings_and_busy_modules_unassigned(self):
        self.assertEqual(progress.REPORTS_PER_BUILD, 64)
        names = sorted(f"D5.M{i}" for i in range(4300))
        layout = {"groups": {"D5": {"members": dict.fromkeys(names, "key")}}}
        targets = {n: {"report_inputs": [n]} for n in names}
        inputs = {n: [n] for n in names}
        full = [names[i:i + 64] for i in range(0, 4096, 64)]
        tail = [names[4096:4160], names[4160:4224], names[4224:4288], names[4288:]]
        for ready, cached, busy, slots, batches in [
            ([], [], [], 64, []),
            (names[:3], names[:1], names[1:2], 64, [names[2:3]]),
            (names, [], [], 64, full),
            (names[:65], [], [], 64, [names[:64], names[64:65]]),
            (names, names[:4096], [], 64, tail),
            (names, [], [], 2, full[:2]),
        ]:
            request = [slots, 4, inputs, ready, cached, [], busy, {}, [], None, {"D5": names}]
            reply = [{"modules": batch, "owners": []} for batch in batches]
            reader_commands(self, ("report-ready-wave", request, reply))
            self.assertEqual(progress.assign_ready_wave(layout, targets, set(ready), set(cached), {}, set(),
                                                        slots, set(busy)), reply)

    def test_report_units_follow_the_selected_compiler_receipt_and_report_inputs(self):
        unit, empty = "c" * 64, "e" * 64
        plan = dict(self.compiler, compiler_dag={"units": {
            unit: {"members": ["D5.B", "D5.A", "Reg.Claim"]}, empty: {"members": ["Reg.Other"]}}})
        targets = dict(self.targets, **{"Reg.Other": {"key": "f" * 64}})
        receipt = dict(cache_id="8" * 64, sha256="3" * 64, bytes=30)
        changed = dict(targets, **{"D5.A": dict(targets["D5.A"], key="7" * 64)})
        reader = archive_reader(self, import_module("restore_report_progress"))
        self.enterContext(patch.dict(progress.os.environ, TRURETURING_REPORT_UNIT_ROW="",
                                     TRURETURING_REPORT_ARCHIVE="/source/archive",
                                     TRURETURING_REPORT_SHARD="/source/shard"))
        select = self.enterContext(patch.object(progress.subprocess, "check_output",
                                                return_value=json.dumps([[unit, ["D5.B", "D5.A"], None]]).encode()))
        for inputs, selected, member_key, sha, identity in (
            (targets, receipt, "1", "3", "0ea0ea1cb7fdc49cf7db547e3d4018adfc473a8168b32fec5a48f484be25908f"),
            (changed, receipt, "7", "3", "46a709471ba9309ec4b64ed268c19471854c69ac58575e7329818c3b062a7f66"),
            (targets, dict(receipt, sha256="9" * 64), "1", "9",
             "27d11d38faa1c8513b0031e9a472cc92a365da4f234fcc0b8d2848383e79cf80"),
        ):
            reader.reset_mock()
            reader.return_value = dict(id=identity, members=["D5.A", "D5.B"])
            units = progress.compiler_report_units(plan, inputs, {unit: selected, empty: {}})
            request = [False, self.mathlib, [
                [unit, [["D5.B", True, "2" * 64, None], ["D5.A", True, member_key * 64, None],
                        ["Reg.Claim", False, "6" * 64, None]], None],
                [empty, [["Reg.Other", False, "f" * 64, None]], None],
            ]]
            select.assert_called_once_with(["/publisher/reader", "report-select-units"],
                                           input=json.dumps(request, separators=(",", ":")).encode())
            select.reset_mock()
            reader.assert_called_once_with("report-unit-row", [
                unit, ["8" * 64, sha * 64, 30], self.mathlib, [["D5.B", "2" * 64], ["D5.A", member_key * 64]], None])
            self.assertEqual(units, {unit: reader.return_value})
        reader.reset_mock()
        self.assertEqual(progress.compiler_report_units(plan, targets, {}), {})
        select.assert_not_called()
        reader.assert_not_called()

    def test_bound_unit_selection_projects_only_planned_inputs_in_receipt_order(self):
        a, b, skip, fact = (c * 64 for c in "abcd")
        plan = dict(self.compiler, compiler_dag={"units": {
            a: {"members": ["D5.A"]}, b: {"members": ["D5.B"]}, skip: {"members": ["Reg.Claim"]}}})
        targets = {**self.targets, "D5.B": dict(key="2" * 64, report_inputs=[]), "Reg.Claim": {"key": False}}
        receipt = dict(sha256="3" * 64, bytes=17)
        receipts = {b: dict(receipt, physical=object()), skip: {"bytes": object()}, a: dict(receipt, cache_id="4" * 64)}
        facts = {"D5.B": fact, "Reg.Claim": None, "Outside": object()}
        rows = [[b, [["D5.B", True, "2" * 64, fact]], receipt],
                [skip, [["Reg.Claim", False, None, ""]], {"bytes": None}],
                [a, [["D5.A", True, "1" * 64, None]], receipts[a]]]
        reply = [[b, {"members": ["D5.B"], "facts": {"D5.B": fact}}], [a, {"members": ["D5.A"]}]]
        command = ["/protected/publisher", "report-select-units"]
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_UNIT_ROW=command[0]),
              patch("restore_report_progress._standalone_facts_reader", side_effect=AssertionError),
              patch("restore_report_progress._archive_checks", side_effect=AssertionError),
              patch.object(progress.subprocess, "check_output", return_value=json.dumps(reply).encode()) as select):
            self.assertEqual(list(progress.compiler_report_units(plan, targets, receipts, fact_keys=facts).items()),
                             [(b, reply[0][1]), (a, reply[1][1])])
            select.assert_called_once_with(command, input=ANY)
            self.assertEqual(json.loads(select.call_args.kwargs["input"]), [True, self.mathlib, rows])
            select.reset_mock()
            facts["D5.A"] = None
            rows[2][1][0][3] = ""
            select.side_effect = progress.subprocess.CalledProcessError(1, command)
            with self.assertRaises(progress.subprocess.CalledProcessError):
                progress.compiler_report_units(plan, targets, receipts, fact_keys=facts)
            select.assert_called_once_with(command, input=ANY)
            self.assertEqual(json.loads(select.call_args.kwargs["input"]), [True, self.mathlib, rows])

    def test_standalone_selection_preserves_wide_receipts_and_the_first_failure(self):
        key, later = "c" * 64, "d" * 64
        plan = dict(self.compiler, compiler_dag={"units": {
            key: {"members": ["D5.A"]}, later: {"members": ["Missing"]}}})
        receipt = dict(sha256="3" * 64, bytes=2**64 + 7)
        fact = {"D5.A": "5" * 64}
        reader = archive_reader(self, import_module("restore_report_progress"))
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_UNIT_ROW=""),
              patch.object(progress.subprocess, "check_output",
                           return_value=json.dumps([[key, ["D5.A"], fact]]).encode()) as select):
            row = progress.compiler_report_units(plan, self.targets, {key: receipt}, fact_keys=fact)[key]
            self.assertEqual(row["compiler_receipt"], [key, receipt["sha256"], receipt["bytes"]])
            self.assertEqual(row["facts"], fact)
            request = [False, self.mathlib, [[key, [["D5.A", True, "1" * 64, fact["D5.A"]]], None]]]
            select.assert_called_once_with(["/publisher/reader", "report-select-units"],
                                           input=json.dumps(request, separators=(",", ":")).encode())
            with self.assertRaisesRegex(KeyError, "sha256"):
                progress.compiler_report_units(plan, self.targets, {key: {}, later: {}}, fact_keys=fact)
            with self.assertRaisesRegex(KeyError, "Missing"):
                progress.compiler_report_units(plan, self.targets, {key: receipt, later: {}}, fact_keys=fact)
            select.return_value = json.dumps([[key, ["D5.A"], {"D5.A": ""}]]).encode()
            with self.assertRaisesRegex(ValueError, "Report fact inputs"):
                progress.compiler_report_units(plan, self.targets, {key: receipt}, fact_keys={"D5.A": None})
            self.assertEqual(json.loads(select.call_args.kwargs["input"])[2][0][1], [["D5.A", True, "1" * 64, ""]])
            reader.assert_not_called()

    def test_unit_facts_resolve_protected_parents_and_compose_cold_ancestors_once(self):
        helpers = progress.report_units
        parents = {"Root": {"Warm", "Cold"}, "Other": {"Cold"}, "Warm": {"UnderWarm"},
                   "UnderWarm": set(), "Cold": {"Leaf"}, "Leaf": set()}
        keys = {n: progress.digest(n) for n in parents}
        roots = {"Root", "Other"}
        unit = {"members": sorted(roots), "facts": {n: keys[n] for n in roots}}
        for leaf_available in (True, False):
            present, composed = set(), []
            raw = set(roots)
            def restore(names):
                self.assertNotIn("UnderWarm", names)
                if "Warm" in names:
                    present.add("Warm")
                    return {"Warm"}
                return set()
            recover = Mock(side_effect=lambda names: names if leaf_available else names - {"Leaf"})
            def compose(build, name, address, deps):
                self.assertEqual(deps, {p: keys[p] for p in parents[name]})
                self.assertTrue(parents[name] <= present)
                present.add(name)
                composed.append(name)
                return True
            implementation = Mock(available=lambda build, n, address: n in present, compose=compose)
            with (patch.dict(progress.os.environ, TRURETURING_REPORT_COMPOSER=""),
                  patch.object(helpers, "inspector_publication", return_value=implementation)):
                prepared = helpers.compose_unit_facts(self.root, {"unit": unit}, (keys, parents), raw, restore, recover)
            recover.assert_called_once_with({"Leaf", "Cold"})
            if leaf_available:
                self.assertEqual(prepared, roots | {"Warm", "Cold", "Leaf"})
                self.assertEqual(Counter(composed), Counter(["Leaf", "Cold", "Other", "Root"]))
                self.assertLess(composed.index("Leaf"), composed.index("Cold"))
            else:
                self.assertEqual(prepared, {"Warm"})
                self.assertEqual(composed, [])

    def test_parent_facts_materialize_in_a_fresh_consumer_from_one_root_archive(self):
        from inspect import signature
        helpers = progress.report_units
        if "report_facts" not in signature(helpers.pack_shard).parameters:
            self.skipTest("the pinned Report transport predates transitive facts")
        fixture = import_module("test-restore-report-progress").ReportProgressTests()
        self.addCleanup(fixture.doCleanups)
        fixture.setUp()
        root, dep, leaf = "Demo.Root", "Demo.Dependency", "Demo.Local"
        parents = {root: {dep}, dep: {leaf}, leaf: set()}
        keys = {n: progress.digest(n) for n in parents}
        for n in parents:
            fixture.write_report(fixture.producer, n)
        key = "e" * 64
        receipt = ["a" * 64, "b" * 64, 11]
        fixture.unit_rows = {key: dict(id="f" * 64, members=[root], fingerprint="1" * 64,
                                       compiler_receipt=receipt, facts={root: keys[root]})}
        fixture.unit_writes = Mock(return_value=[[0]])
        row = helpers.unit_row(key, receipt, fixture.mathlib, fixture.targets, [root], facts={root: keys[root]})
        plan = {key: row}
        raw = {root}
        facts = helpers.compose_unit_facts(fixture.producer, plan, (keys, parents), raw,
                                          lambda _: set(), lambda names: names)
        self.assertEqual(facts, set(keys))
        packed = {}
        def save(_, bridge, operation, rows, directory):
            self.assertEqual(operation, "put-unit")
            for entry in rows:
                packed[entry["id"]] = Path(entry["path"]).read_bytes()
            return set(packed)
        with patch.object(helpers, "write_entries", side_effect=save):
            self.assertEqual(helpers.save_units(fixture.producer, "bridge", fixture.source, fixture.modules,
                                               plan, raw, prepared_facts=facts), {key})
        fixture.unit_writes.assert_called_once_with([[[[root], [root]]], list(raw), list(facts)])
        def fetch(_, bridge, operation, inputs, directory):
            self.assertEqual(list(inputs), [row["id"]])
            data = packed[row["id"]]
            (directory / (row["id"] + ".tar.gz")).write_bytes(data)
            return {row["id"]: {"sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data), "source": fixture.source}}
        with patch.object(helpers, "read_entries", side_effect=fetch):
            self.assertEqual(helpers.restore_units(fixture.root, "bridge", plan, fixture.modules,
                                                   {root}, trusted_report_cache=True), {root})
        inspector = helpers.inspector_publication("cached_roots")
        restored = inspector.read(fixture.destination, root, keys[root])
        self.assertEqual(set(restored["facts"]), set(keys))
        for n in (dep, leaf):
            self.assertIsNone(inspector.module_zip(fixture.destination, n))

    def unit_rows(self):
        raw = dict(id="b8f678f102b5b12ae943aa490526cb628a5c42d4a6e3525ef160197dff3479f7",
                   fingerprint="4fa3d06a58892c5afa378053e0aa783cea333b9012e24e53dd25b1b0534b06a5",
                   compiler_receipt=["c" * 64, "d" * 64, 11], members=["D5.A", "D5.B"])
        return raw, dict(raw, facts={"D5.A": "a" * 64},
                         id="a60878df65531323c1612c68ef7bebb9ddd9bb4f8956c9862664c70a7520135c")

    def test_unit_row_delegates_members_and_optional_facts_and_honors_rejection(self):
        helpers = progress.report_units
        names = ["D5.B", "D5.A"]
        key, origin = "e" * 64, ["c" * 64, "d" * 64, 11]
        members = [[n, self.targets[n]["key"]] for n in names]
        args = (key, origin, self.mathlib, self.targets, names)
        for runtime in ("", "/pinned/reader"):
            reader = archive_reader(self, import_module("restore_report_progress"), pinned=runtime)
            for row in self.unit_rows():
                facts = row.get("facts")
                reader.reset_mock()
                reader.side_effect = [row, None]
                with self.subTest(runtime=runtime, facts=facts), patch.dict(
                        helpers.os.environ, TRURETURING_REPORT_UNIT_ROW=runtime,
                        TRURETURING_REPORT_SHARD="/source/shard", TRURETURING_REPORT_ARCHIVE="/source/archive"):
                    self.assertEqual(helpers.unit_row(*args, facts=facts), row)
                    reader.assert_called_once_with("report-unit-row", [key, origin, self.mathlib, members, facts])
                    with self.assertRaisesRegex(ValueError, "invalid report unit"):
                        helpers.unit_row(*args, facts=facts)

    def test_unit_writes_use_publisher_order_and_only_confirm_saved_entries(self):
        helpers = progress.report_units
        units = {"z": dict(id="one", fingerprint="a", members=["A"], facts={"A": "key"}),
                 "x": dict(members=["B"], facts=None),
                 "a": dict(id="two", fingerprint="b", members=["A"])}
        args = (self.root, "bridge", self.source, {}, units, {"A"})
        with (patch.dict(helpers.os.environ, TRURETURING_REPORT_UNIT_WRITES="/pinned/reader"),
              patch("restore_report_progress._archive_checks") as reader,
              patch.object(helpers, "pack_shard", return_value=dict(sha256="a" * 64, bytes=11)) as pack,
              patch.object(helpers, "write_entries", return_value={"two"}) as upload):
            reader.return_value.side_effect = [[[0, 2]], [], None]
            self.assertEqual(helpers.save_units(*args, prepared_facts={"A"}), {"a"})
            reader.assert_called_once_with("/pinned/reader")
            reader.return_value.assert_called_once_with("report-unit-writes", [
                [[["A"], ["A"]], [["B"], None], [["A"], []]], ["A"], ["A"]])
            self.assertEqual([row["id"] for row in upload.call_args.args[3]], ["one", "two"])
            self.assertEqual(helpers.save_units(*args), set())
            with self.assertRaisesRegex(ValueError, "invalid report unit write plan"):
                helpers.save_units(*args)
            upload.assert_called_once()
            self.assertEqual(pack.call_count, 2)

    def test_unit_writes_deliver_full_batches_before_raising_a_late_row_error(self):
        helpers = progress.report_units
        for count in (15, 16, 17):
            units = {i: dict(id=str(i), fingerprint="a", members=["A"]) for i in range(count)}
            units["bad"] = {}
            full = [list(range(16))] if count >= 16 else []
            with (self.subTest(count=count),
                  patch.dict(helpers.os.environ, TRURETURING_REPORT_UNIT_WRITES="/pinned/reader"),
                  patch("restore_report_progress._archive_checks") as reader,
                  patch.object(helpers, "pack_shard", return_value=dict(sha256="a" * 64, bytes=11)) as pack,
                  patch.object(helpers, "write_entries", return_value=set()) as upload):
                reader.return_value.return_value = dict(batches=full, error_at=count)
                with self.assertRaisesRegex(KeyError, "members"):
                    helpers.save_units(self.root, "bridge", self.source, {}, units, {"A"})
                self.assertEqual(upload.call_count, len(full))
                self.assertEqual(pack.call_count, len(full) * 16)

    def test_unit_writes_keep_the_pending_tail_when_python_can_skip_a_non_string(self):
        helpers = progress.report_units
        units = {i: {"members": ["A"]} for i in range(31)}
        units[31] = {"members": [1]}
        units[32] = {"members": ["A"]}
        for runtime in ("", "/pinned/reader"):
            reader = archive_reader(self, import_module("restore_report_progress"), pinned=runtime)
            reader.return_value = dict(batches=[list(range(16))], error_at=31)
            with self.subTest(runtime=runtime), patch.dict(helpers.os.environ, TRURETURING_REPORT_UNIT_WRITES=runtime):
                self.assertEqual(list(helpers._write_batches(units, {"A"}, set())),
                                 [tuple(range(16)), (*range(16, 31), 32)])
                reader.assert_called_once_with("report-unit-writes", [
                    [[["A"], []]] * 31 + [[[1], []], [["A"], []]], ["A"], []])

    def test_unit_archive_requires_every_advertised_fact_and_retains_all_reports(self):
        helpers = progress.report_units
        names = ["D5.A", "D5.B"]
        reader = archive_reader(self, import_module("restore_report_progress"))
        reader.side_effect = [*self.unit_rows(), [], [[0]]]
        with (patch.dict(helpers.os.environ, TRURETURING_REPORT_UNIT_ROW="", TRURETURING_REPORT_UNIT_WRITES="",
                         TRURETURING_REPORT_ARCHIVE="/source/archive", TRURETURING_REPORT_SHARD="/source/shard"),
              patch.object(helpers, "pack_shard", return_value={"sha256": "d" * 64, "bytes": 11}) as pack,
              patch.object(helpers, "write_entries") as upload):
            key, origin = "e" * 64, ["c" * 64, "d" * 64, 11]
            original = helpers.unit_row(key, origin, self.mathlib, self.targets, names)
            row = helpers.unit_row(key, origin, self.mathlib, self.targets, names, facts={"D5.A": "a" * 64})
            self.assertNotEqual(original["id"], row["id"])
            self.assertEqual(row["fingerprint"], original["fingerprint"])
            upload.return_value = {row["id"]}
            args = (self.root, "bridge", self.source, self.modules, {"unit": row}, set(names))
            self.assertEqual(helpers.save_units(*args), set())
            reader.assert_called_with("report-unit-writes", [[[names, ["D5.A"]]], list(args[-1]), []])
            pack.assert_not_called()
            upload.assert_not_called()
            self.assertEqual(helpers.save_units(*args, prepared_facts={"D5.A"}), {"unit"})
            reader.assert_called_with("report-unit-writes", [[[names, ["D5.A"]]], list(args[-1]), ["D5.A"]])
            self.assertEqual(pack.call_args.args[2], names)
            self.assertEqual(pack.call_args.kwargs, {"kind": "report", "report_facts": {"D5.A"}})

    def test_coherent_wave_never_splits_a_compiler_unit_even_across_physical_owners(self):
        names = [f"D5.M{i}" for i in range(progress.REPORTS_PER_BUILD + 2)]
        targets = {n: {"report_inputs": [n]} for n in names}
        units = {"A": {"members": names[:-1]}, "B": {"members": names[-1:]}}
        receipts = [["A", names[:-1]], ["B", names[-1:]]]
        a = {"modules": sorted(names[:-1]), "owners": [], "units": ["A"]}
        b = {"modules": names[-1:], "owners": [], "units": ["B"]}
        split = {"modules": names[:1], "owners": ["split-1"]}
        for ready, busy, groups, reply in [
            (names[1:], [], {}, [b]), (names, names[:1], {}, [b]),
            (names, [], {}, [a, b]), (names, [], {"split-1": names[:1]}, [split, b]),
        ]:
            request = [4, 4, {n: [n] for n in names}, sorted(ready), [], [], busy, groups, [], receipts, {}]
            reader_commands(self, ("report-ready-wave", request, reply))
            physical = {g: {"members": members} for g, members in groups.items()}
            self.assertEqual(progress.assign_ready_wave({}, targets, set(ready), set(), physical, set(),
                                                        4, set(busy), units=units), reply)

    def test_reuse_worker_reassembles_a_unit_from_current_physical_shards(self):
        names = {"D5.A", "D5.B"}
        unit = "c" * 64
        row = dict(id="d" * 64, members=sorted(names))
        shards = {"left": {"members": ["D5.A", "other"]}, "right": {"members": ["D5.B"]}}
        scope = dict(modules=sorted(names), unit_ids={unit: row["id"]}, addresses={}, read_units=[], previous=[], legacy=[])
        plan = dict(version=self.remote.version(self.source), mathlib=self.mathlib, shards={},
                    report_units={unit: row}, source_shards=shards)
        with (patch("restore_report_progress.verified_reports", return_value=names) as restore,
              patch.object(progress.report_units, "save_units", return_value={unit}) as save,
              patch.object(progress, "materialize", side_effect=AssertionError)):
            self.assertTrue(reuse.reuse_reports(self.root, scope, self.modules, self.targets, plan,
                                                self.remote, None, "bridge"))
        self.assertEqual(restore.call_args.args[4], {"left": {"D5.A"}, "right": {"D5.B"}})
        self.assertEqual(save.call_args.args[4:], ({unit: row}, names))

    def test_lightweight_unit_write_composes_local_parents_and_checks_assigned_fact_inputs(self):
        root, local, other = "D5.A", "D5.B", "D5.External"
        producer = reuse.producer_pin(self.root)
        local_key = reuse.fact_key(producer, local, self.targets[local]["key"], {})
        edges = {local: {}, root: {local: local_key, other: "a" * 64}}
        root_key = reuse.fact_key(producer, root, self.targets[root]["key"], edges[root])
        row = dict(id="d" * 64, members=[local, root], facts={local: local_key, root: root_key})
        graph = reuse.assigned_fact_graph(self.root, [row], self.targets, edges)
        with self.assertRaisesRegex(ValueError, "protected input"):
            reuse.assigned_fact_graph(self.root, [row], self.targets, {**edges, root: {}})
        plan = dict(version=self.remote.version(self.source), mathlib=self.mathlib, shards={},
                    report_units={"unit": row}, source_shards={}, fact_graph=graph)
        scope = dict(modules=[local, root], unit_ids={"unit": row["id"]}, addresses={}, read_units=[],
                     previous=[], legacy=[])
        for warm in (False, True):
            prepared = []
            implementation = Mock(available=lambda _, n, key: warm and n == other,
                                  compose=lambda _, n, key, parents: prepared.append(n) is None)
            def save(*args, prepared_facts):
                return {"unit"} if row["facts"].keys() <= prepared_facts else set()
            with (self.subTest(warm=warm),
                  patch.dict(progress.os.environ, TRURETURING_REPORT_COMPOSER=""),
                  patch.object(progress.report_units, "restore_source_shards", return_value={root, local}),
                  patch.object(progress.report_units, "inspector_publication", return_value=implementation),
                  patch.object(progress.report_units, "save_units", side_effect=save)):
                self.assertEqual(reuse.reuse_reports(self.root, scope, self.modules, self.targets,
                                                    plan, self.remote, None, "bridge"), warm)
                self.assertEqual(prepared, [local, root] if warm else [local])

    def test_worker_checkpoints_independent_units_and_physical_shards_on_input_miss(self):
        names = ["D5.A", "D5.B"]
        units = {n: dict(id=progress.digest(n), members=[n]) for n in names}
        scope = dict(modules=names, unit_ids={n: u["id"] for n, u in units.items()},
                     owners=names, read_units=[], previous=[])
        physical = {n: dict(members=[n]) for n in names}
        layout = dict(source=self.source, mathlib=self.mathlib)
        for miss in ("inventory", "receipt", "evicted", "prebuilt"):
            with self.subTest(miss=miss):
                available = {n: dict(cache_id=n) for n in self.targets}
                if miss in ("inventory", "receipt"):
                    del available["Reg.Claim"]
                current_units = {"D5.A": units["D5.A"]} if miss == "receipt" else units
                def install(root, modules, targets, compiler, rows, dependencies, installed):
                    if miss == "evicted" and "Reg.Claim" in dependencies:
                        raise progress.CompilerCacheMiss("Reg.Claim")
                def build(root, batch, inputs):
                    if miss == "prebuilt" and "D5.B" in batch:
                        raise progress.PrebuiltMiss("Reg.Claim")
                tracker = progress.ReportProgress(0, len(names), unit="modules")
                with (patch.dict(progress.os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
                      patch.object(progress, "compiler_report_units", return_value=current_units),
                      patch.object(progress, "paired_rows", return_value=physical),
                      patch.object(progress, "resume_local_reports", return_value=(set(), set())),
                      patch("restore_report_progress.verified_reports", return_value=set()),
                      patch.object(progress, "seed_published_reports", return_value=None),
                      patch.object(progress, "prepare_mathlib_archives"),
                      patch.object(progress, "install_compilers", side_effect=install),
                      patch.object(progress, "materialize", side_effect=build),
                      patch.object(progress.report_units, "save_units", return_value={"D5.A"}) as save,
                      patch.object(progress, "publish_groups", return_value={"D5.A"}) as publish):
                    self.assertEqual(progress.work_compiler_lane(
                        self.root, layout, self.compiler, scope, self.remote, Mock(), tracker,
                        self.modules, self.targets, available, physical, {}), "incomplete wave")
                self.assertEqual((tracker.published, tracker.ready, tracker.cached_modules), (1, 0, 1))
                save.assert_called_once()
                self.assertEqual(save.call_args.args[-2:], (current_units, {"D5.A"}))
                publish.assert_called_once()
                self.assertEqual(publish.call_args.args[5], ["D5.A"])

    def test_worker_counts_only_newly_published_members_of_a_recovered_shard(self):
        names = {"D5.A", "D5.B"}
        physical = {"D5": dict(members=sorted(names))}
        layout = dict(source=self.source, mathlib=self.mathlib)
        scope = dict(modules=sorted(names), owners=["D5"], unit_ids={}, read_units=[], previous=[])
        for published in (set(), {"D5"}):
            tracker = progress.ReportProgress(0, len(names), unit="modules")
            with (self.subTest(published=published),
                  patch.dict(progress.os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge", TRURETURING_REPORT_UNIT_WRITES=""),
                  patch.object(progress, "paired_rows", return_value=physical),
                  patch.object(progress, "resume_local_reports", return_value=(names.copy(), set())),
                  patch("restore_report_progress.verified_reports", return_value={"D5.A"}),
                  patch.object(progress, "publish_groups", return_value=published)):
                phase = progress.work_compiler_lane(self.root, layout, self.compiler, scope, self.remote,
                                                    Mock(), tracker, self.modules, self.targets, {}, physical, {})
                self.assertEqual(phase, "complete" if published else "incomplete wave")
                self.assertEqual(tracker.recovered, 1)
                self.assertEqual((tracker.published, tracker.ready), (2, 0) if published else (1, 1))

    def test_physical_migration_combines_exact_report_sources_and_only_complete_groups(self):
        targets = {n: {"report_inputs": [n]} for n in ("D5.A", "D5.B", "D5.C")}
        layout = {"groups": {"a": {"members": dict.fromkeys(targets, "key")}}}
        physical = {"full": {"members": ["D5.A", "D5.B"]}, "blocked": {"members": ["D5.C"]}}
        groups = {"full": ["D5.A", "D5.B"], "blocked": ["D5.C"]}
        for cached, done, busy, reply in [
            (["D5.B"], [], [], [{"modules": ["D5.A", "D5.B"], "owners": ["full"]}]),
            (["D5.B"], [], ["D5.A"], []),
            (["D5.A", "D5.B"], ["full"], [], []),
        ]:
            request = [64, 4, {n: [n] for n in targets}, ["D5.A"], cached, [], busy,
                       groups, done, None, {"a": list(targets)}]
            reader_commands(self, ("report-ready-wave", request, reply))
            self.assertEqual(progress.assign_ready_wave(layout, targets, {"D5.A"}, set(cached), physical,
                                                        set(done), 64, set(busy)), reply)

    def test_uploaded_large_owner_is_one_backfill_and_reserves_its_complete_membership(self):
        names = [f"D5.M{i}" for i in range(75)]
        targets = {n: {"report_inputs": [n]} for n in names}
        owners = {"D5": {"members": dict.fromkeys(names, "key")}}
        groups = {"D5": names}
        for cached, busy, reply in [
            (names[:-1], [], [{"modules": sorted(names), "owners": ["D5"]}]),
            (names[:-1], names[:1], []), (names, [], []),
        ]:
            request = [64, 4, {n: [n] for n in names}, [], sorted(cached), [], busy, groups, ["D5"], None, groups]
            reader_commands(self, ("report-ready-wave", request, reply))
            self.assertEqual(progress.assign_ready_wave({"groups": owners}, targets, set(), set(cached), owners,
                                                        {"D5"}, 64, set(busy)), reply)

    def test_source_layout_payloads_are_read_once_per_digest_even_after_catalog_expiry(self):
        start = progress.time.monotonic()
        version = self.remote.version(self.source)
        legacy = self.legacy_snapshot(2)
        with patch.object(progress.time, "monotonic", return_value=start):
            self.prepare(2)
        self.remote.save_publication_layout(version, legacy, progress.LAYOUT)
        self.service.reads.clear()
        with patch.object(progress.time, "monotonic", return_value=start + 500):
            for _ in range(2):
                self.prepare(1)
                self.assertEqual(progress.read_progress_layout(self.remote, version, progress.LAYOUT), legacy)
        with patch.object(progress.time, "monotonic", return_value=start + 1000):
            self.prepare(1)
            self.assertEqual(progress.read_progress_layout(self.remote, version, progress.LAYOUT), legacy)
        self.assertEqual(self.service.reads, [(progress.LAYOUT, 0, None)])
        # A replaced asset (even at an unchanged tag and length) must be read and verified.
        path = self.service.files[version, progress.LAYOUT].replace(self.source.encode(), b"f" * 40)
        asset = next(a for a in self.service.releases[version]["assets"] if a["name"] == progress.LAYOUT)
        asset["digest"] = "sha256:" + hashlib.sha256(path).hexdigest()
        self.service.files[version, progress.LAYOUT] = path
        with patch.object(progress.time, "monotonic", return_value=start + 1400):
            self.assertEqual(progress.read_progress_layout(self.remote, version, progress.LAYOUT)["source"], "f" * 40)
        self.assertEqual(len(self.service.reads), 2)

    def expect_pages(self, units, pages):
        reader_commands(self, *(("report-address-page", [units, cursor, rows], reply)
                                for cursor, rows, reply in pages))

    def test_cache_evidence_requires_exact_input_address_version_size_and_protected_ref(self):
        keys = {f"D5.M{i}": str(i)*64 for i in range(1, 5)}
        version = hashlib.sha256(b"lean-report-facet-v1/raw-singleton-tar.gz").hexdigest()
        def row(n, **changes):
            return dict(dict(key=f"lean-report-facet-v1-{keys[n]}-{'a'*64}-123-{'b'*40}",
                             version=version, ref="refs/heads/dev", size_in_bytes=123, created_at="2026-01-01T00:00:00Z"), **changes)
        remote = Mock(spec=["api"])
        remote.api.return_value = {"actions_caches": [row("D5.M1"), row("D5.M2", size_in_bytes=122),
                                   row("D5.M3", ref="refs/pull/4/merge"), row("D5.M4", version="old")]}
        sent = [dict(r, size_in_bytes=size) for r, size in
                zip(remote.api.return_value["actions_caches"], ("123", "122", "123", "123"), strict=True)]
        self.expect_pages(False, [(None, sent, ["replace", [[keys["D5.M1"], row("D5.M1")["key"]]]])])
        self.assertEqual(progress.cached_report_addresses(remote, keys), {"D5.M1": row("D5.M1")["key"]})

    def test_cache_listing_uses_rows_even_when_count_changes_and_precision_varies(self):
        for units in (True, False):
            with self.subTest(units=units):
                kind, wire = ("unit", "raw-unit-tar.gz") if units else ("facet", "raw-singleton-tar.gz")
                stem = f"lean-report-{kind}-v1"
                version = hashlib.sha256(f"{stem}/{wire}".encode()).hexdigest()
                key = "1" * 64
                first = dict(key=f"{stem}-{key}-{'a'*64}-123-{'b'*40}", version=version,
                             ref="refs/heads/dev", size_in_bytes=123, created_at="2026-12-14T04:03:48.752304Z")
                other = dict(first, key=first["key"][:-40] + "c"*40, created_at="2026-12-14T04:03:48Z")
                remote = Mock(spec=["api"])
                remote.api.side_effect = [
                    dict(total_count=33516, actions_caches=[first, other] * 50),
                    dict(total_count=33347, actions_caches=[other]),
                ]
                one, two = (dict(r, size_in_bytes="123") for r in (first, other))
                self.expect_pages(units, [
                    (None, [one, two] * 50, ["next", [[key, first["key"]], [key, other["key"]]] * 50]),
                    (None, [two], ["replace", [[key, other["key"]]]]),
                ])
                found = progress.cached_report_addresses(remote, {"wanted": key}, units=units)
                self.assertEqual(found, {"wanted": first["key"]})
                self.assertEqual([call.args[0].rsplit("=", 1)[1] for call in remote.api.call_args_list], ["1", "2"])

    def test_cache_listing_compares_numeric_sizes_without_rounding(self):
        stem = "lean-report-unit-v1"
        version = hashlib.sha256(f"{stem}/raw-unit-tar.gz".encode()).hexdigest()
        for size, expected in [(2**64 + 7, True), (123.0, True), ("123", False), (True, True)]:
            with self.subTest(size=size):
                key = "a" * 64
                row = dict(key=f"{stem}-{key}-{'c'*64}-{int(size)}-{'b'*40}", version=version,
                           ref="refs/heads/dev", size_in_bytes=size, created_at="now")
                remote = Mock(spec=["api"])
                remote.api.return_value = dict(actions_caches=[row])
                sent = dict(row, size_in_bytes=str(int(size)) if expected else None)
                matches = [[key, row["key"]]] if expected else []
                self.expect_pages(True, [(None, [sent], ["replace", matches])])
                found = progress.cached_report_addresses(remote, {"target": key}, units=True)
                self.assertEqual(found, {"target": row["key"]} if expected else {})

    def test_cache_listing_retries_only_the_failed_page_and_preserves_previous_state_on_failure(self):
        keys = dict(first="1" * 64, second="2" * 64, previous="3" * 64)
        for kind, format_name, state in (
            ("unit", "raw-unit-tar.gz", "_report_unit_listing"),
            ("facet", "raw-singleton-tar.gz", "_report_cache_listing"),
        ):
            stem = f"lean-report-{kind}-v1"
            version = hashlib.sha256(f"{stem}/{format_name}".encode()).hexdigest()
            first, second, previous = [
                dict(key=f"{stem}-{key}-{'a' * 64}-123-{'b' * 40}", version=version,
                     ref="refs/heads/dev", size_in_bytes=123, created_at=str(created))
                for key, created in zip(keys.values(), (300, 200, 100), strict=True)
            ]
            url = (f"https://api.github.com/repos/{progress.host.REPO}/actions/caches?"
                   f"ref=refs%2Fheads%2Fdev&key={stem}-&sort=created_at&direction=desc&per_page=100&page=")
            for refresh_at, disconnects in ((0, 1), (0, 4), (200, 4)):
                with self.subTest(kind=kind, refresh_at=refresh_at, disconnects=disconnects):
                    remote = progress.Remote(self.root, kind="report", deadline=120)
                    remote.http.token = "test-token"
                    prior_entries = {keys["previous"]: previous["key"]}
                    prior_state = (refresh_at, previous["created_at"], prior_entries.copy())
                    setattr(remote, state, prior_state)

                    failures = [RemoteDisconnected("Remote end closed connection without response")
                                for _ in range(disconnects)]
                    first_response = io.BytesIO(json.dumps({"actions_caches": [first] * 100}).encode())
                    second_response = io.BytesIO(json.dumps({"actions_caches": [second]}).encode())
                    pages = [("100" if refresh_at else None, [dict(first, size_in_bytes="123")] * 100,
                              ["next", [[keys["first"], first["key"]]] * 100])]
                    if disconnects == 1:
                        pages.append((None, [dict(second, size_in_bytes="123")],
                                      ["replace", [[keys["second"], second["key"]]]]))
                    self.expect_pages(kind == "unit", pages)

                    def listing():
                        return progress.cached_report_addresses(remote, keys, units=kind == "unit",
                                                                read_page=remote.retry_metadata_get)
                    with (patch.object(remote.http.opener, "open",
                                       side_effect=[first_response, *failures, second_response]) as request,
                          patch.object(checkpoints.time, "monotonic", return_value=100),
                          patch.object(checkpoints.time, "sleep") as sleep):
                        if disconnects == 1:
                            self.assertEqual(listing(),
                                             {"first": first["key"], "second": second["key"]})
                        else:
                            with self.assertRaises(progress.host.GitHubCommandError) as raised:
                                listing()
                            self.assertIs(raised.exception.__cause__, failures[-1])
                            self.assertIs(getattr(remote, state), prior_state)
                            self.assertEqual(prior_state[2], prior_entries)
                    attempts = [url + "1"] + [url + "2"] * min(4, disconnects + 1)
                    self.assertEqual([(c.args[0].get_method(), c.args[0].full_url) for c in request.call_args_list],
                                     [("GET", address) for address in attempts])
                    self.assertEqual([c.args[0] for c in sleep.call_args_list], [1] if disconnects == 1 else [1, 2, 4])

    def test_slow_catalog_refresh_reuses_complete_snapshot_and_reconciles_evictions(self):
        keys = {str(i): f"{i:064x}" for i in range(702)}
        version = hashlib.sha256(b"lean-report-facet-v1/raw-singleton-tar.gz").hexdigest()
        def row(i):
            return dict(key=f"lean-report-facet-v1-{keys[str(i)]}-{'a'*64}-123-{'b'*40}",
                        ref="refs/heads/dev", version=version, size_in_bytes=123, created_at=f"{i:06d}")
        rows = [row(i) for i in reversed(range(700))]
        clock = [0]
        pages = []
        fail_page = None
        def read(path):
            page = int(path.rsplit("=", 1)[1])
            pages.append(page)
            clock[0] += 60
            if page == fail_page:
                raise RuntimeError("temporary inventory failure")
            return {"actions_caches": rows[(page - 1) * 100:page * 100]}
        self.remote.api = read
        def listing():
            pages.clear()
            return progress.cached_report_addresses(self.remote, keys)
        def page(action, indices, cursor=None, alternate=None):
            items = [(keys[str(i)], (alternate or {}).get(i, row(i))) for i in indices]
            return (cursor, [dict(r, size_in_bytes="123") for _, r in items],
                    [action, [[identity, r["key"]] for identity, r in items]])

        def scan(start):
            return [page("next", range(i, i - 100, -1)) for i in range(start, start - 700, -100)]

        with patch.object(progress.time, "monotonic", side_effect=lambda: clock[0]):
            self.expect_pages(False, [*scan(699), page("replace", [])])
            self.assertEqual(len(listing()), 700)
            self.assertEqual(pages, list(range(1, 9)))
            clock[0] += 301
            self.expect_pages(False, [page("merge", range(699, 599, -1), "000699")])
            self.assertEqual(len(listing()), 700)
            self.assertEqual(pages, [1])  # The last full scan took 480 seconds.
            rows.pop()
            rows.insert(0, row(700))
            clock[0] += 180
            fail_page = 5
            self.expect_pages(False, scan(700)[:4])
            with self.assertRaisesRegex(RuntimeError, "temporary inventory"):
                listing()
            self.assertEqual(pages, list(range(1, 6)))
            self.assertIn(keys["0"], self.remote._report_cache_listing[2])
            self.assertNotIn(keys["700"], self.remote._report_cache_listing[2])
            fail_page = None
            self.expect_pages(False, [*scan(700), page("replace", [])])
            self.assertEqual(set(listing()), set(keys) - {"0", "701"})
            self.assertEqual(pages, list(range(1, 9)))
            # All entries sharing the high-water timestamp must be seen, even
            # when they span a page and represent an evicted input reappearing.
            original = rows[0]
            replacement = dict(original, key=original["key"][:-40] + "c" * 40)
            restored = dict(row(0), created_at=original["created_at"])
            rows[:0] = [replacement] * 100 + [restored]
            self.expect_pages(False, [
                page("next", [700] * 100, "000700", {700: replacement}),
                page("merge", [0, *range(700, 601, -1)], "000700", {0: restored}),
            ])
            seen = listing()
            self.assertEqual(seen["700"], replacement["key"])
            self.assertEqual(seen["0"], restored["key"])
            self.assertEqual(pages, [1, 2])

    def test_assigned_address_is_scoped_to_the_input_and_eviction_repeats_discovery(self):
        import restore_report_progress as reader
        name, key = "D5.A", self.targets["D5.A"]["key"]
        address = f"lean-report-facet-v1-{key}-{'a' * 64}-100-{'b' * 40}"
        scope = {"modules": [name], "owners": [], "legacy": [], "previous": []}
        plan = dict(kind="report", mathlib=self.mathlib, version=self.remote.version(self.source), shards={})
        calls = []
        def run(command, **options):
            _, _, operation, request, output = command
            calls.append((operation, json.loads(Path(request).read_text())))
            (Path(output) / "hits.json").write_text("{}")
        with patch.object(reader.subprocess, "run", side_effect=run), patch.object(progress, "published_report_index"):
            complete = reuse.reuse_reports(self.root, scope, self.modules, self.targets, plan, self.remote,
                                          None, "bridge", cached={name: address})
        self.assertFalse(complete)
        self.assertEqual(calls, [("get-assigned", {key: address}), ("get", [key])])

    def test_large_worker_reads_assigned_cache_addresses_in_bounded_batches(self):
        names = [f"D5.M{i}" for i in range(130)]
        cached = {n: "address-" + n for n in names}
        scope = dict(modules=names, owners=[], previous=[], legacy=[])
        plan = dict(kind="report", mathlib=self.mathlib, version=self.remote.version(self.source), shards={})
        batches = []
        def hits(root, mathlib, modules, targets, wanted, bridge, *, addresses):
            self.assertEqual(addresses, {n: cached[n] for n in wanted})
            batches.append(list(wanted))
            return set(wanted)
        with patch.object(reuse, "restore_actions", side_effect=hits):
            self.assertTrue(reuse.reuse_reports(self.root, scope, {}, {}, plan, self.remote, None, "bridge", cached=cached))
        self.assertEqual(list(map(len, batches)), [64, 64, 2])
        self.assertEqual([n for batch in batches for n in batch], sorted(names))

    def test_stale_compiler_input_prevents_release_creation(self):
        self.compiler["targets"]["D5.B"]["key"] = "7" * 64
        with self.assertRaisesRegex(ValueError, "compiler target inputs differ"):
            self.prepare(1)
        self.assertEqual(self.service.releases, {})

    @patch.dict(progress.os.environ, TRURETURING_REPORT_TARGETS="")
    def test_protected_unit_supplies_report_inputs_before_a_physical_release_owner(self):
        name = "D5.A"
        inputs = {name: self.compiler["targets"][name]["key"]}
        context = "a" * 64
        key = unit_key(self.mathlib, inputs, context)
        unit = dict(unit_row(key, [name]), context=context, deps=[])
        plan = dict(self.compiler, compiler_dag={"coherent": True, "units": {key: unit}, "seeds": {}})
        cache_id = receipt_cache_id(key, unit, {})
        entry = dict(sha256="9" * 64, bytes=13, version="actions-cache")
        reader = checkpoints.ReportCompilerInputs(self.root, {"entries": {cache_id: entry}, "after": "now"})
        owners = {}
        origin_error = progress.host.GitHubCommandError(1, ["GitHub", "GET"], stderr="HTTP 500: server error")
        for fetch in (Mock(return_value=[]), Mock(side_effect=origin_error)):
            with self.subTest(fetch=fetch), patch.object(reader, "physical_checkpoints", fetch):
                available = progress.current_compilers(plan, reader, physical_rows=owners)
                self.assertEqual(set(available), {name})
                self.assertEqual(available[name]["cache_id"], cache_id)
                self.assertEqual(progress.paired_rows(plan, self.targets, owners, {name}, available), {})
                self.assertEqual(reader.unit_count, 1)
        with patch.object(reader, "physical_checkpoints", side_effect=ValueError("invalid compiler manifest")):
            with self.assertRaisesRegex(ValueError, "invalid compiler manifest"):
                progress.current_compilers(plan, reader, physical_rows=owners)

    @patch.dict(progress.os.environ, TRURETURING_REPORT_TARGETS="")
    def test_mixed_shard_keeps_an_exact_unit_cache_readable(self):
        units, receipts = {}, {}
        for members in (["D5.A"], ["D5.B", "Reg.Claim"]):
            inputs = {n: self.compiler["targets"][n]["key"] for n in members}
            key = unit_key(self.mathlib, inputs, "fixture")
            unit = dict(unit_row(key, members), context="fixture", deps=[])
            units[key] = unit
            receipts[key] = dict(cache_id=receipt_cache_id(key, unit, {}),
                                 sha256=progress.digest(members), bytes=10)
        plan = dict(self.compiler, compiler_dag=dict(coherent=True, units=units, seeds={"rows": {}, "owners": {}}))
        members = ["D5.A", "D5.B"]
        shard = shard_row(self.mathlib, self.mathlib_version, plan["targets"], "Mixed", members, kind="compiler")
        manifest = assembly_manifest(plan, "Mixed", members, receipts)
        outputs = [(name, receipts[key]["sha256"]) for key, unit in units.items()
                   for name in unit["members"] if name in members]
        physical = dict(assembly_row(shard, compiler_assembly(shard, outputs)), **manifest,
                        version=plan["version"], bytes=100, sha256="b" * 64)
        complete = receipts[next(k for k, unit in units.items() if unit["members"] == ["D5.A"])]
        address = dict(version="actions-cache", sha256=complete["sha256"], bytes=complete["bytes"])
        reader = checkpoints.ReportCompilerInputs(self.root)
        with (patch.object(reader, "physical_checkpoints", return_value=[physical]),
              patch.object(reader, "splits", return_value={})):
            for entry in (None, dict(address, sha256="c" * 64), dict(address, bytes=11), address):
                with self.subTest(entry=entry):
                    reader.entries = {complete["cache_id"]: entry} if entry else {}
                    owners = {}
                    available = progress.current_compilers(plan, reader, physical_rows=owners)
                    self.assertEqual(owners, {})
                    self.assertEqual(set(available), {"D5.A"} if entry == address else set())
                    if available:
                        self.assertNotIn("physical", available["D5.A"])
                        self.assertEqual(available["D5.A"]["cache_id"], complete["cache_id"])

    def test_paired_shards_include_non_report_receipts_and_keep_all_report_members(self):
        row = dict(members=["D5.B", "Reg.Claim", "D5.A"], key="4" * 64, sha256="a" * 64)
        available = {n: row for n in row["members"]}
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_PAIRED_SHARD="/pinned/reader"),
              patch.object(progress, "_archive_checks") as reader, patch.object(progress, "shard_row") as build):
            check = reader.return_value
            check.return_value = True
            def select():
                return progress.paired_rows(self.compiler, self.targets, {"A": row}, {"D5.A"}, available)
            self.assertEqual(select(), {"A": build.return_value})
            check.assert_called_once_with("report-paired-shard", [[False, True], [False, True], [True, True]])
            self.assertEqual(build.call_args.args[4], {"D5.A", "D5.B"})
            del available["Reg.Claim"]
            check.return_value = False
            self.assertEqual(select(), {})
            check.assert_called_with("report-paired-shard", [[False, True], [False, False], [True, True]])
            available["Reg.Claim"] = row
            check.return_value = 1
            with self.assertRaisesRegex(ValueError, "invalid report paired shard response"):
                select()
            build.assert_called_once()

    def test_paired_shards_ignore_unneeded_reader_failures_only(self):
        row = dict(members=["D5.A", "Reg.Claim"], key="4" * 64, sha256="a" * 64)
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_PAIRED_SHARD="/pinned/reader"),
              patch.object(progress, "_archive_checks") as reader):
            for error in (BrokenPipeError(), json.JSONDecodeError("EOF", "", 0)):
                reader.reset_mock()
                reader.return_value.side_effect = error
                def select(physical, available):
                    return progress.paired_rows(self.compiler, self.targets, physical, {"D5.A"}, available)
                self.assertEqual(select({"A": {"members": []}, "B": dict(row, members=["D5.B"])}, {}), {})
                reader.assert_not_called()
                self.assertEqual(select({"A": row}, {"D5.A": row}), {})
                with self.assertRaises(KeyError):
                    select({"A": row, "B": {"members": ["missing"]}}, {})
                with self.assertRaises(type(error)):
                    select({"A": row}, {n: row for n in row["members"]})

    def test_paired_shards_preserve_short_circuit_and_error_order(self):
        row = dict(members=["D5.A", "Reg.Claim"], key="4" * 64, sha256="a" * 64)
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_PAIRED_SHARD="/pinned/reader"),
              patch.object(progress, "_archive_checks") as reader, patch.object(progress, "shard_row") as build):
            def select(owned, available):
                return progress.paired_rows(self.compiler, self.targets, {"A": row}, owned, available)
            self.assertEqual(select({"Reg.Claim"}, {"D5.A": None}), {})
            self.assertEqual(select({"D5.A"}, {"Reg.Claim": None}), {})
            with self.assertRaises(AttributeError):
                select({"D5.A"}, {"D5.A": row, "Reg.Claim": None})
            reader.return_value.return_value = True
            with self.assertRaises(KeyError):
                progress.paired_rows(self.compiler, self.targets, {"A": row, "B": {"members": ["unknown"]}},
                                     {"D5.A"}, {n: row for n in row["members"]})
            build.assert_called_once()

    def test_compiler_reader_retries_only_a_crash_and_discards_the_interrupted_stage(self):
        key, payload = "a" * 64, b"verified"
        row = dict(sha256=hashlib.sha256(payload).hexdigest(), bytes=len(payload))
        destination = self.root / "verified-unit"
        for codes in ([0], [1, 0], [1, 1], [4], [2], [65]):
            with self.subTest(codes=codes):
                reader = checkpoints.ReportCompilerInputs(self.root, {"entries": {key: row}})
                stages = []
                def run(command, *, timeout, check):
                    self.assertEqual(command[:-1], ["node", "bridge", "compiler-unit", key, row["sha256"], str(len(payload))])
                    self.assertTrue(all(not stage.exists() for stage in stages))
                    path = Path(command[-1])
                    code = codes[len(stages)]
                    stages.append(path.parent)
                    path.write_bytes(payload if code == 0 else b"partial")
                    (path.parent / "leftover").mkdir()
                    return Mock(returncode=code)
                destination.write_bytes(b"previous")
                with (patch.dict(checkpoints.os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
                      patch.object(checkpoints.subprocess, "run", side_effect=run)):
                    if codes[-1] == 65:
                        with self.assertRaisesRegex(ValueError, "protected address"):
                            reader.get_compiler_cache("unit", key, row, destination)
                    elif codes[-1] == 0:
                        reader.get_compiler_cache("unit", key, row, destination)
                    else:
                        with self.assertRaises(progress.CompilerCacheMiss):
                            reader.get_compiler_cache("unit", key, row, destination)
                self.assertEqual(len(stages), len(codes))
                self.assertTrue(all(not stage.exists() for stage in stages))
                self.assertEqual(destination.read_bytes(), payload if codes[-1] == 0 else b"previous")
                self.assertEqual(key in reader.recheck, codes[-1] in {1, 2, 4})

    def test_inventory_reads_a_shared_snapshot_then_only_new_protected_addresses(self):
        reader = checkpoints.ReportCompilerInputs(self.root)
        def item(date, key, **changes):
            return dict({"created_at": date, "ref": "refs/heads/dev", "version": checkpoints.UNIT_VERSION,
                         "key": f"{checkpoints.UNIT_PREFIX}{key}-{'c' * 64}-70", "size_in_bytes": 83}, **changes)
        allow, late = "a" * 64, "d" * 64
        with (patch.object(checkpoints, "publisher"),
              patch.object(reader, "api", return_value={"actions_caches": [
                  item("b", allow), item("b", "1" * 64, ref="refs/pull/2/merge"),
                  item("a", "2" * 64, version="wrong")]})):
            snap = reader.snapshot()
            with patch.object(reader, "api", side_effect=AssertionError("full inventory was repeated")):
                self.assertEqual(reader.snapshot(), snap)
        self.assertEqual(set(snap["entries"]), {allow})
        lane = checkpoints.ReportCompilerInputs(self.root, snap)
        with (patch.object(checkpoints.time, "monotonic", return_value=lane.next_poll + 1),
              patch.object(lane, "api", return_value={"actions_caches": [
                  {**item("c", late), "key": item("c", late)["key"] + "-retry-0123456789abcdef"},
                  item("b", allow), item("a", "e" * 64)]}) as api):
            lane.poll()
            lane.poll()
        api.assert_called_once_with(checkpoints.ENDPOINT + "1")
        self.assertEqual(set(lane.entries), {allow, late})
        self.assertEqual(lane.after, "c")

    def test_snapshot_retries_one_page_and_preserves_reads_through_persistent_gaps(self):
        def page(key, stamp, length):
            return {"actions_caches": [{"key": f"{checkpoints.UNIT_PREFIX}{key}-{'c' * 64}-70",
                                        "ref": "refs/heads/dev", "version": checkpoints.UNIT_VERSION,
                                        "created_at": stamp}] * length}
        first, second = "a" * 64, "b" * 64
        for failures in (1, 4):
            reader = checkpoints.ReportCompilerInputs(self.root)
            responses = [page(first, "b", 100), *([OSError("interrupted")] * failures)]
            responses.append(page(second, "a", 1) if failures == 1 else {"actions_caches": []})
            with (patch.object(checkpoints, "publisher"), patch.object(checkpoints.time, "sleep"),
                  patch.object(reader, "api", side_effect=responses) as api):
                snap = reader.snapshot()
            self.assertEqual([call.args[0].rsplit("=", 1)[1] for call in api.call_args_list],
                             ["1", *(["2"] * (failures + (failures == 1))), *([] if failures == 1 else ["3"])])
            self.assertIn(first, snap["entries"])
            if failures == 1:
                self.assertIn(second, snap["entries"])
                self.assertEqual((snap["after"], snap["gaps"]), ("b", []))
                continue
            self.assertEqual((snap["after"], snap["gaps"]), (None, [2]))
            lane = checkpoints.ReportCompilerInputs(self.root, snap)
            with (patch.object(checkpoints.time, "monotonic", return_value=lane.next_poll + 1),
                  patch.object(lane, "api", return_value=page(second, "a", 1)) as repaired):
                lane.poll()
            repaired.assert_called_once_with(checkpoints.ENDPOINT + "2")
            self.assertEqual((set(lane.entries), lane.after), ({first, second}, "b"))

    def test_coordinator_resumes_an_interrupted_initial_scan(self):
        reader = checkpoints.ReportCompilerInputs(self.root)
        entry = {"key": f"{checkpoints.UNIT_PREFIX}{'1'*64}-{'2'*64}-70", "ref": "refs/heads/dev",
                 "version": checkpoints.UNIT_VERSION, "created_at": "a"}
        with (patch.object(checkpoints, "publisher"), patch.object(checkpoints.time, "sleep"),
              patch.object(reader, "api", side_effect=[*([OSError("offline")] * 4),
                           {"actions_caches": [entry] * 100}, {"actions_caches": []}]) as api):
            self.assertEqual(reader.snapshot()["gaps"], [1])
            with patch.object(checkpoints.time, "monotonic", return_value=reader.next_poll + 1):
                self.assertIn("1"*64, reader.snapshot()["entries"])
            self.assertEqual(api.call_args_list[-1].args[0], checkpoints.ENDPOINT + "2")

    def test_evicted_cache_input_does_not_hide_independent_ready_modules(self):
        names = ["D5.A", "D5.B"]
        available = {n: {"sha256": progress.digest(n), "cache_id": n} for n in names}
        saved, previous = set(), {}
        calls = []
        def install(root, modules, targets, remote, available, needed, installed):
            calls.append(set(needed))
            if "D5.A" in needed:
                raise progress.CompilerCacheMiss("D5.A")
        with (patch.object(progress, "install_compilers", side_effect=install),
              patch.object(progress, "materialize"),
              patch.object(progress, "cache_local_reports", return_value={"D5.B"})):
            progress.cache_ready_modules(self.root, self.modules, self.targets, Mock(), self.compiler, available, {},
                                         {n: {n} for n in names}, previous, {}, Mock(), saved, {})
        self.assertEqual(calls, [set(names), {"D5.B"}])
        self.assertEqual(saved, {"D5.B"})
        self.assertEqual(set(previous), {"D5.B"})

    def test_cache_receives_a_ready_member_before_its_sibling_then_only_new_inputs(self):
        available = {"D5.A": {"sha256": "a" * 64}}
        scopes = {"D5.A": {"D5.A"}, "D5.B": {"D5.B", "Reg.Claim"}}
        plan = {"mathlib": self.mathlib}
        previous, unavailable, confirmed, retry_after = {}, {}, set(), {}
        captured = []
        def cache(_, path, descriptor, names):
            self.assertTrue(path.is_file())
            self.assertEqual(descriptor["artifact_kind"], "report")
            captured.extend(names)
            return set(names)
        def pack(_, modules, names, path, fingerprint, *, kind):
            self.assertEqual(fingerprint, shard_fingerprint(self.mathlib, self.targets, names, "report"))
            path.write_bytes(b"verified")
            return {"members": list(names), "artifact_kind": kind}
        with (patch.object(progress, "install_compilers"), patch.object(progress, "materialize") as extract,
              patch.object(progress, "pack_shard", side_effect=pack)):
            for newly_ready in ({}, {}, {"D5.B": {"sha256": "b" * 64}, "Reg.Claim": {"sha256": "c" * 64}}):
                available.update(newly_ready)
                progress.cache_ready_modules(self.root, self.modules, self.targets, Mock(), plan, available, {},
                                             scopes, previous, unavailable, cache, confirmed, retry_after)
                if "D5.B" not in available:
                    self.assertEqual(captured, ["D5.A"])
            self.assertEqual(extract.call_count, 2)
            self.assertEqual(captured, ["D5.A", "D5.B"])

    def test_partial_upload_retries_only_unconfirmed_materialized_members(self):
        plan = {"mathlib": self.mathlib}
        available = {name: {"sha256": progress.digest(name)} for name in self.targets}
        scopes = {n: {n} for n in ("D5.A", "D5.B")}
        previous, unavailable, confirmed, retry_after = {}, {}, set(), {}
        clock = [0]
        def send(root, modules, targets, names, plan, cache):
            calls.append(list(names))
            return set(names) if clock[0] else {"D5.A"}
        calls = []
        with (patch.object(progress, "install_compilers"), patch.object(progress, "materialize") as extract,
              patch.object(progress.time, "monotonic", side_effect=lambda: clock[0]),
              patch.object(progress, "cache_local_reports", side_effect=send)):
            for now in (0, 1, progress.POLL_SECONDS):
                clock[0] = now
                progress.cache_ready_modules(self.root, self.modules, self.targets, Mock(), plan, available, {},
                                             scopes, previous, unavailable, Mock(), confirmed, retry_after)
                self.assertEqual(confirmed, {"D5.A", "D5.B"} if now == progress.POLL_SECONDS else {"D5.A"})
        self.assertEqual(calls, [["D5.A", "D5.B"], ["D5.B"]])
        extract.assert_called_once()

    def test_restart_uses_protected_singletons_before_the_last_physical_compiler_arrives(self):
        layout = self.prepare(1)
        compiler = Mock()
        compiler.latest.return_value = None
        compiler.confirmed.return_value = {}
        counter = progress.ReportProgress(0, 2, unit="modules")
        self.remote.latest = lambda *_: None
        with (patch.dict(progress.os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch("restore_report_progress.restore_actions", return_value={"D5.A"}) as restore,
              patch.object(progress, "compiler_status", return_value="failure"),
              patch.object(progress, "parent_state", return_value="failure"),
              patch.object(progress, "current_compilers", return_value={}),
              patch.object(progress, "materialize") as extract):
            self.assertEqual(progress.run_owner_lane(self.root, layout, self.compiler, layout["lanes"][0], (123, 2),
                                                     self.remote, compiler, counter, self.modules, self.targets),
                             "compiler failure")
        restore.assert_called_once_with(self.root, self.mathlib, self.modules, self.targets, {"D5.A", "D5.B"}, "bridge", on_verified=ANY)
        extract.assert_not_called()
        self.assertEqual((counter.cached_modules, counter.published), (1, 0))

    def test_bounded_worker_handles_terminal_compiler_and_reports_its_own_missing_inputs(self):
        layout = self.prepare(1)
        compiler = Mock()
        compiler.confirmed.return_value = {}
        compiler.latest.return_value = None
        self.remote.latest = lambda *_: None
        owned = {"modules": ["D5.A", "D5.B"], "owners": []}
        captured = io.StringIO()
        with (redirect_stdout(captured), patch.dict(progress.os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch("restore_report_progress.restore_actions", return_value={"D5.A"}),
              patch.object(progress, "compiler_status", return_value="cancelled"),
              patch.object(progress, "parent_state", return_value="cancelled"),
              patch.object(progress, "current_compilers", return_value={}) as inventory,
              patch.object(progress.time, "sleep") as sleep,
              self.assertRaisesRegex(RuntimeError, "unconfirmed assignments")):
            progress.work(self.root, layout, self.compiler, 0, 123, 2, self.remote, compiler, lanes=[owned])
        self.assertIn("independently ready modules (2 reports including D5.A, D5.B)", captured.getvalue())
        self.assertIn("incomplete wave", captured.getvalue())
        self.assertIn("D5.B needs 3 missing inputs including D5.A, D5.B, Reg.Claim", captured.getvalue())
        self.assertIn("confirmed Actions Cache modules 1/2", captured.getvalue())
        inventory.assert_called_once()
        sleep.assert_not_called()

    def test_legacy_report_recovery_preserves_the_requested_physical_owner(self):
        layout = self.prepare(1)
        compiler = Mock()
        compiler.confirmed.return_value = {}
        compiler.latest.return_value = None
        self.remote.latest = lambda *_: None
        self.remote.publication_layout = lambda version, name: {"old": True}
        scope = {"modules": ["D5.A"], "owners": ["D5"]}
        with (patch.dict(progress.os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch("restore_report_progress.restore_actions", return_value={"D5.A"}),
              patch("restore_report_progress.matching_groups", return_value=({}, {})),
              patch.object(progress, "compiler_status", return_value=None),
              patch.object(progress, "current_compilers", return_value={})):
            counter = progress.ReportProgress(0, 1, unit="modules")
            status = progress.run_owner_lane(self.root, layout, self.compiler, scope, (123, 2), self.remote,
                                             compiler, counter, self.modules, self.targets)
        self.assertEqual(status, "incomplete wave")
        self.assertEqual(counter.stage, "wait for physical compiler owner")

    def test_previous_reports_wait_for_a_compiler_unit_or_physical_owner(self):
        inputs = {"D5.A": ["D5.A"], "D5.B": ["D5.B", "Reg.Claim"]}
        reader_commands(self, ("report-publication", [str(self.root), self.source, self.mathlib,
                                                       self.mathlib_version, None], self.source),
                        ("report-owner-lanes", [2, {"D5.A": 1, "D5.B": 1}], [["D5.A"], ["D5.B"]]),
                        ("report-ready-wave", [64, 4, inputs, [], [], [], [], {}, [], [], {}], []))
        compiler = self.make_remote(kind="compiler")
        old = dict(self.compiler, kind="report", compiler_version=self.compiler["version"])
        with (patch.object(self.remote, "latest", return_value=old),
              patch.object(compiler, "published", return_value=self.compiler),
              patch.object(progress, "validate_report_pair"),
              patch.object(progress, "cached_report_addresses", return_value={}),
              patch.object(progress, "current_compilers", return_value={})):
            execution = progress.prepare(self.root, self.source, self.compiler, 64, self.remote, 123, 2,
                                         compiler_remote=compiler)
        tag = self.remote.version(self.source)
        self.assertEqual(execution["layout"], json.loads(self.service.files[tag, progress.OWNER_LAYOUT]))
        self.assertEqual(execution["parent"], {"run": 123, "attempt": 2})
        self.assertEqual(execution["lanes"], [])
        wrong_parent = dict(self.compiler, source="1" * 40)
        with (patch.object(self.remote, "latest", return_value=old),
              patch.object(compiler, "published", return_value=wrong_parent),
              patch.object(progress, "restore_artifacts") as restore):
            progress.seed_published_reports(self.root, self.mathlib, self.modules, self.targets, {"D5.A"},
                                            self.remote, compiler, set())
        restore.assert_not_called()

    def test_singleton_worker_never_waits_for_overlapping_unassigned_physical_group(self):
        layout = self.prepare(2)
        combined = dict(members=["D5.A", "D5.B"], sha256="a" * 64, key="v1.2.3-D5.tar.gz")
        def observe(plan, remote, *, physical_rows):
            physical_rows["D5"] = combined
            return dict.fromkeys(combined["members"], combined)
        compiler = Mock()
        compiler.latest.return_value = None
        compiler.confirmed.return_value = {}
        compiler.deadline = None
        counter = progress.ReportProgress(1, 1, unit="modules")
        self.remote.latest = lambda *_: None
        with (patch.object(progress, "compiler_status", return_value=None),
              patch.object(progress, "current_compilers", side_effect=observe),
              patch("restore_report_progress.verified_reports", side_effect=[set(), {"D5.A", "D5.B"}]) as verify,
              patch.object(progress, "publish_groups") as publish, patch.object(progress.time, "sleep") as sleep,
              patch.object(progress.host, "remaining", return_value=60)):
            result = progress.run_owner_lane(self.root, layout, self.compiler, ["D5.B"], (123, 2), self.remote,
                                             compiler, counter, self.modules, self.targets)
        self.assertEqual(result, "complete")
        verify.assert_not_called()
        sleep.assert_not_called()
        self.assertEqual(counter.recovered, 0)
        publish.assert_not_called()

    def test_verified_physical_report_is_adopted_unchanged_by_the_pinned_finalizer(self):
        owner = "D5.A"
        members = [owner, "Reg.Claim"]
        self.compiler["targets"]["Reg.Claim"]["shard"] = owner
        del self.compiler["shards"]["Reg.Claim"]
        self.compiler["shards"][owner] = shard_row(self.mathlib, self.mathlib_version, self.compiler["targets"],
                                                  owner, members, kind="compiler")
        layout = self.prepare(2)
        version = self.remote.version(self.source)
        rows = {g: dict(row, sha256=progress.digest(g), version=self.compiler["version"], bytes=32)
                for g, row in self.compiler["shards"].items()}
        compiler = Mock()
        compiler.latest.return_value = None
        compiler.confirmed.return_value = {}
        compiler.splits.return_value = {}
        compiler.partials.return_value = rows
        self.remote.latest = lambda *_: None
        def extract(root, names, _):
            for name in names:
                self.write_report(root, name)
        with (patch.object(progress, "compiler_status", return_value=None),
              patch.object(progress, "install_compilers"), patch.object(progress, "materialize", side_effect=extract),
              patch("lean_module_shards.verify_backend_hashes"),
              patch.object(self.remote, "download", wraps=self.remote.download) as download):
            for groups in layout["lanes"]:
                counter = progress.ReportProgress(0, len(groups), unit="modules")
                self.assertEqual(progress.run_owner_lane(self.root, layout, self.compiler, groups, (123, 2),
                                                         self.remote, compiler, counter, self.modules, self.targets),
                                 "complete")
                self.assertEqual(counter.published, len(groups))
        download.assert_not_called()
        assets = {name for (tag, name) in self.service.files if tag == version}
        self.assertEqual(assets, {progress.OWNER_LAYOUT, "v1.2.3-D5.A.tar.gz-report", "v1.2.3-D5.B.tar.gz-report"})
        final_targets = {n: row for n, row in self.targets.items() if "report_inputs" in row}
        index = dict(self.compiler, shards=rows)
        with patch.object(self.remote, "tags", return_value=[version]):
            plan = make_plan(self.source, self.mathlib, final_targets, None, self.remote, 1 << 20, 2,
                             mathlib_version=self.mathlib_version, kind="report", compiler_index=index)
        available = {n: row for row in rows.values() for n in row["members"]}
        early = progress.paired_rows(self.compiler, self.targets, rows, {owner}, available)[owner]
        self.assertEqual(rows[owner]["members"], members)
        self.assertEqual(early["members"], [owner])
        self.assertEqual(early["key"], rows[owner]["key"] + "-report")
        self.assertEqual(plan["shards"][owner], early)
        self.assertEqual(plan["lanes"], [])
        before = self.service.uploads
        with patch.object(self.remote, "stage_index") as stage:
            published = finish(plan, self.remote, stage_only=True)
        validate_report_pair(published, index)
        self.assertEqual(published["shards"][owner]["members"], [owner])
        self.assertEqual(published["shards"][owner]["key"], early["key"])
        self.assertNotIn("Reg.Claim", published["targets"])
        stage.assert_called_once_with(published)
        self.assertEqual(self.service.uploads, before)
        for row in published["shards"].values():
            self.assertEqual(row["sha256"], hashlib.sha256(self.service.files[version, row["asset"]]).hexdigest())

    def legacy_layout(self, workers):
        layout = self.legacy_snapshot(workers)
        layout["compiler_parent"] = {"run": 123, "attempt": 2}
        version = self.remote.version(self.source)
        self.remote.catalog(version, create=True)
        self.remote.save_publication_layout(version, layout, progress.LAYOUT)
        return layout

    def expect_uploaded_reports(self, layout):
        version = self.remote.version(self.source)
        def reply(operation, request):
            if operation == "fingerprint":
                archive, expected = request
                self.assertTrue(Path(archive).is_file())
                self.assertIn(expected, {r["fingerprint"] for r in layout["groups"].values()})
                return True
            self.assertEqual(operation, "report-mirrors")
            rows = {}
            for group, tag, state, size, digest in request:
                self.assertEqual((version, "uploaded"), (tag, state))
                content = self.service.files[tag, layout["groups"][group]["asset"]]
                self.assertEqual(size, len(content))
                self.assertEqual(digest, "sha256:" + hashlib.sha256(content).hexdigest())
                rows[group] = [tag, size, digest.removeprefix("sha256:")]
            return [rows, []]
        archive_reader(self, import_module("restore_report_progress")).side_effect = reply

    def test_scope_drains_newly_ready_groups_and_reuses_uploaded_assets(self):
        layout = self.legacy_layout(2)
        self.expect_uploaded_reports(layout)
        phases = iter(["in_progress"] * 4)
        parent_remote = Mock()
        parent_remote.deadline = None
        parent_remote.published.return_value = None
        parent_remote.confirmed.side_effect = dict
        parent_remote.splits.return_value = {}
        def parent_lookup(endpoint):
            self.assertEqual(endpoint, "actions/runs/123")
            state = next(phases)
            return dict(id=123, run_attempt=2, head_branch="dev", path=progress.PARENT, status=state,
                        event="push", conclusion="failure" if state == "completed" else None,
                        repository={"full_name": progress.host.REPO}, head_repository={"full_name": progress.host.REPO})
        parent_remote.api.side_effect = parent_lookup
        rows = {g: dict(row, sha256=progress.digest(g), bytes=1, version=self.compiler["version"])
                for g, row in self.compiler["shards"].items()}
        parent_remote.partials.side_effect = (
            {"D5.A": rows["D5.A"]}, {n: rows[n] for n in ("D5.A", "D5.B")}, rows,
        )
        built = {}

        def extract(root, names, inputs):
            built.update({name: set(inputs) for name in names})
            for name in names:
                self.write_report(root, name)

        def restore(root, modules, targets, index, names, remote, destination, kind, **_):
            return set(names) if kind == "compiler" else set()

        lane_a = self.make_remote(kind="report", lane=0, lanes=2)
        lane_b = self.make_remote(kind="report", lane=1, lanes=2)
        with (patch.object(progress, "materialize", side_effect=extract),
              patch.object(progress, "restore_artifacts", side_effect=restore) as install,
              patch("restore_report_progress._report_traces", return_value=[]),
              patch("lean_module_shards.verify_backend_hashes"),
              patch.object(progress.time, "sleep")):
            progress.work(self.root, layout, self.compiler, 0, 123, 2, lane_a, parent_remote)
            self.assertEqual(built, {"D5.A": {"D5.A"}})
            self.assertEqual(parent_remote.api.call_count, 1)
            progress.work(self.root, layout, self.compiler, 1, 123, 2, lane_b, parent_remote)
            self.assertEqual(built["D5.B"], {"D5.B", "Reg.Claim"})
            compiler_calls = [call.args[4] for call in install.call_args_list if call.args[-1] == "compiler"]
            self.assertEqual(set.union(*compiler_calls[1:]), {"D5.A", "D5.B", "Reg.Claim"})
            installed_calls = install.call_count
            progress.work(self.root, layout, self.compiler, 0, 123, 2, lane_a, parent_remote)
            self.assertEqual(parent_remote.api.call_count, 4)
            self.assertEqual(install.call_count, installed_calls)

        tag = self.remote.version(self.source)
        plan = progress.partial_plan(layout, tag, layout["groups"])
        hits = self.remote.partials(plan)
        self.assertEqual(hits.keys(), layout["groups"].keys())
        self.assertEqual(self.service.uploads, 3)
        for row in hits.values():
            fixture = self.root / "verified.tar.gz"
            self.remote.download(row, fixture)
            self.assertEqual(progress.host.archive_sha(fixture, None), row["sha256"])
        self.assertNotIn((tag, "index.json"), self.service.files)
        self.assertNotIn((tag, "published.json"), self.service.files)

    def test_failed_parent_drains_ready_groups_and_logs_remaining_prerequisites(self):
        layout = self.legacy_layout(1)
        compiler = Mock()
        compiler.confirmed.return_value = {}
        compiler.splits.return_value = {}
        compiler.partials.return_value = {"D5.A": self.compiler["shards"]["D5.A"]}
        output = io.StringIO()
        with (redirect_stdout(output), patch.object(progress, "parent_state", return_value="failure"),
              patch.object(progress, "install_compilers") as install, patch.object(progress, "publish_groups") as publish,
              patch.object(progress.time, "sleep") as pause):
            progress.work(self.root, layout, self.compiler, 0, 123, 2, self.make_remote(kind="report", lane=0), compiler)
        self.assertEqual(install.call_args.args[5], {"D5.A"})
        self.assertEqual([tuple(c.args[5]) for c in publish.call_args_list], [("D5.A-early-1",)])
        pause.assert_not_called()
        compiler.partials.assert_called_once()
        compiler.published.assert_not_called()
        self.assertIn("D5.B-early-1: 2 missing compiler prerequisites including D5.B, Reg.Claim",
                      output.getvalue())

    def test_retry_rechecks_archives_before_skipping_already_uploaded_groups(self):
        layout = self.legacy_layout(2)
        self.expect_uploaded_reports(layout)
        group = layout["groups"][layout["lanes"][0][0]]
        version = self.remote.version(self.source)
        payload = io.BytesIO()
        with gzip.GzipFile(fileobj=payload, mode="wb", filename=group["fingerprint"], mtime=0) as stream:
            stream.write(b"missing module manifest")
        data = payload.getvalue()
        asset = dict(name=group["asset"], id=20, size=len(data), state="uploaded",
                     label=group["fingerprint"], digest="sha256:" + hashlib.sha256(data).hexdigest())
        self.service.releases[version]["assets"].append(asset)
        self.service.files[version, group["asset"]] = data
        with patch.object(progress, "compiler_status", return_value=None), \
                patch.object(progress, "warm_compilers", side_effect=RuntimeError("group still pending")), \
                redirect_stderr(io.StringIO()) as warning, self.assertRaisesRegex(RuntimeError, "still pending"):
            progress.work(self.root, layout, self.compiler, 0, 123, 2, self.remote, Mock())
        self.assertIn(group["asset"], warning.getvalue())

    @patch.dict(progress.os.environ, TRURETURING_REPORT_TARGETS="")
    def test_compiler_physical_splits_require_a_coherent_dependency_chain(self):
        remote = self.make_remote(kind="compiler")
        plan = self.compiler
        members = [("D5.A", "Reg.Claim"), ("D5.B",)]
        plan["targets"]["Reg.Claim"]["shard"] = "D5.A"
        del plan["shards"]["Reg.Claim"]
        plan["shards"]["D5.A"] = shard_row(self.mathlib, self.mathlib_version, plan["targets"],
                                          "D5.A", members[0], kind="compiler")
        plan["compiler_dag"] = dict(coherent=True, seeds={"rows": {}, "owners": {}}, units={})
        receipts = {}
        deps = []
        for names in members:
            inputs = {n: plan["targets"][n]["key"] for n in names}
            key = unit_key(self.mathlib, inputs, "fixture")
            unit = dict(unit_row(key, names), deps=deps, context="fixture", rank=2 - len(deps))
            plan["compiler_dag"]["units"][key] = unit
            receipts[key] = dict(cache_id=receipt_cache_id(key, unit, receipts),
                                 sha256=progress.digest(names), bytes=10)
            deps = [key]
        split = expanded(plan, {"D5.A": {"D5.A.part1": ["D5.A"], "D5.A.part2": ["Reg.Claim"]}})

        def upload(group):
            shard = split["shards"][group]
            names = shard["members"]
            key = next(k for k, u in plan["compiler_dag"]["units"].items() if names[0] in u["members"])
            sha = receipts[key]["sha256"]
            row = assembly_row(shard, compiler_assembly(shard, [(n, sha) for n in names]))
            path = self.root / row["asset"]
            assembly = assembly_manifest(plan, group, names, receipts)
            fixture = self.root / progress.PROJECT_BUILD / "out"
            fixture.parent.mkdir(parents=True, exist_ok=True)
            fixture.write_bytes(b"compiler output")
            with patch("lean_module_shards.checked_shard_files", return_value=({names[0]: {Path("out")}}, {})):
                archive = progress.pack_shard(self.root, self.modules, names, path, row["fingerprint"],
                                              kind="compiler", assembly=assembly)
            remote.save(dict(split, shards={**split["shards"], group: row}), group, path,
                        dict(row, **archive, version=plan["version"]))

        upload("D5.B")
        upload("D5.A.part1")
        self.assertEqual(progress.current_compilers(plan, remote), {})
        upload("D5.A.part2")
        self.assertEqual(progress.current_compilers(plan, remote).keys(), self.targets.keys())
        headers = Counter(name for name, _, _ in self.service.reads)
        self.assertEqual(list(headers.values()), [1, 1, 1])
        physical = {}
        progress.current_compilers(plan, remote, physical_rows=physical)
        self.assertEqual(set(physical), {"D5.B"})
        ready = progress.assembly_plan(plan, receipts)
        remote.save_split(ready, "D5.A", {"D5.A.part1": ["D5.A"], "D5.A.part2": ["Reg.Claim"]})
        physical = {}
        available = progress.current_compilers(plan, remote, physical_rows=physical)
        reports = progress.paired_rows(plan, self.targets, physical, self.targets.keys(), available)
        self.assertEqual(set(reports), {"D5.A.part1", "D5.B"})
        self.assertEqual(reports["D5.A.part1"]["asset"], ready["mathlib_version"] + "-D5.A.part1.tar.gz-report")


    def test_install_rejects_incomplete_compiler_restore(self):
        row = dict(self.compiler["shards"]["D5.A"], version=self.compiler["version"], sha256="e" * 64)
        with (patch.object(progress, "restore_artifacts", return_value=set()),
              self.assertRaisesRegex(ValueError, "incomplete report compiler prerequisites")):
            progress.install_compilers(self.root, self.modules, self.targets, Mock(), {"D5.A": row}, {"D5.A"}, {})

    def test_standalone_publisher_uses_controller_facts_for_historical_inputs(self):
        names = ["D5.B", "D5.A"]
        layout = {"groups": {"g": {"members": names}}}
        lanes = [dict(modules=["D5.A"], owners=["g"]), dict(modules=["D5.B"], owners=[])]
        key = self.mathlib + "-D5"
        request = [self.mathlib, key, [["D5.B", "2" * 64], ["D5.A", "1" * 64]]]
        row = dict(members=["D5.A", "D5.B"], artifact_kind="report", key=key + "-report", asset=key + "-report",
                   fingerprint="4fa3d06a58892c5afa378053e0aa783cea333b9012e24e53dd25b1b0534b06a5")
        reader_commands(self, ("report-wave", [True, names, [[["D5.A"], ["g"]], [["D5.B"], []]]], "admit"),
                        ("report-row", request, row), ("report-row", request, None),
                        ("report-row", request, {"artifact_kind": "compiler"}),
                        ("report-publication", [str(self.root), self.source, self.mathlib,
                                                self.mathlib_version, [1, 2]], "f" * 40))
        with patch.dict(progress.os.environ, TRURETURING_REPORT_ARCHIVE="/source/reader",
                        TRURETURING_REPORT_WORKER_RUNTIME="/source/worker"):
            progress.check_wave(layout, lanes, True)
            args = self.mathlib, self.mathlib_version, self.targets, "D5", names
            self.assertEqual(progress.shard_row(*args, kind="report", compiler_key=key), row)
            for reason in ("null", "wrong kind"):
                with (self.subTest(reason=reason),
                      self.assertRaisesRegex(ValueError, "invalid report group or Actions key")):
                    progress.shard_row(*args, kind="report", compiler_key=key)
            plan = dict(self.compiler, lanes=lanes)
            self.assertFalse(progress.publication_matches(self.root, self.source, plan, lane=1))

    def test_report_row_uses_its_own_binding_and_propagates_reader_failure(self):
        with patch.dict(progress.os.environ, TRURETURING_REPORT_ROW="/pinned/row"):
            reader = archive_reader(self, progress, pinned="/pinned/row")
            reader.side_effect = BrokenPipeError()
            args = self.mathlib, self.mathlib_version, self.targets, "D5.A", ["D5.A"]
            with self.assertRaisesRegex(ValueError, "expected a report shard"):
                progress.shard_row(*args, kind="compiler")
            with self.assertRaises(BrokenPipeError):
                progress.shard_row(*args, kind="report", compiler_key="v1.2.3-D5.A.tar.gz")
            reader.assert_called_once_with("report-row", [self.mathlib, "v1.2.3-D5.A.tar.gz", [["D5.A", "1" * 64]]])

    def test_worker_requires_admission_for_the_entire_wave_before_lane_work(self):
        layout = dict(layout_kind="compiler-owners", groups={"x": dict(members={"A": 1, "B": 2})})
        lanes = [dict(modules=["A"], owners=["x"]), dict(modules=["B"], owners=[])]
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_WAVE="/pinned/reader"),
              patch.object(progress, "run_lane", return_value="complete") as run):
            reader = archive_reader(self, progress, pinned="/pinned/reader")
            for result in ("layout", "conflict", None, True):
                reader.return_value = result
                error = "invalid report wave layout" if result == "layout" else "overlapping report wave assignment"
                with self.subTest(result=result), self.assertRaisesRegex(ValueError, error):
                    progress.work(self.root, layout, self.compiler, 1, 123, 2, self.remote, Mock(), lanes=lanes)
            run.assert_not_called()
            reader.return_value = "admit"
            progress.work(self.root, layout, self.compiler, 1, 123, 2, self.remote, Mock(), lanes=lanes)
            reader.assert_called_with("report-wave", [True, ["A", "B"], [[["A"], ["x"]], [["B"], []]]])
            run.assert_called_once()

    def test_publication_reader_checks_compiler_and_final_lane_before_work(self):
        plan = dict(self.compiler, kind="report", version=self.compiler["version"] + "-report", lanes=[[]])
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_PUBLICATION="/pinned/reader"),
              patch.object(progress, "publish_final_lane", return_value={}) as publish):
            reader = archive_reader(self, progress, pinned="/pinned/reader")
            reader.side_effect = [self.source, self.source, None, None]
            progress.check_inputs(self.root, self.source, self.compiler)
            common = [str(self.root), self.source, self.mathlib, self.mathlib_version]
            reader.assert_called_once_with("report-publication", [*common, None])
            progress.cache_final_lane(self.root, plan, 0)
            reader.assert_called_with("report-publication", [*common, [0, 1]])
            with self.assertRaises(ValueError):
                progress.check_inputs(self.root, self.source, self.compiler)
            with self.assertRaises(ValueError):
                progress.cache_final_lane(self.root, plan, 0)
            publish.assert_called_once()

    def test_final_repair_diagnostic_is_exact_before_index_lookup(self):
        prefix = "published compiler prerequisite unavailable: "
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_REPAIR="/pinned/reader", RUNNER_TEMP=str(self.root)),
              patch.object(progress, "_archive_checks") as reader, patch.object(progress, "Remote") as remote,
              patch.object(progress, "publication_work") as work):
            reader.return_value.return_value = False
            for suffix in ("", "D5.A.", "D5.A\n", "D5..A", "D5.A: reason"):
                error = ValueError(prefix + suffix)
                work.side_effect = error
                with self.assertRaises(ValueError) as raised:
                    progress.publish_final_lane(self.root, {}, 0, self.remote, set())
                self.assertIs(raised.exception, error)
                reader.return_value.assert_called_with("report-repair-missing", str(error))
            reader.return_value.return_value = "D5..A"
            error = ValueError(prefix + "D5..A")
            work.side_effect = error
            with self.assertRaises(ValueError) as raised:
                progress.publish_final_lane(self.root, {}, 0, self.remote, set())
            self.assertIs(raised.exception, error)
            remote.return_value.published.assert_not_called()

    def test_final_repair_preserves_diagnostics_and_scope_on_reader_failure(self):
        reason = "published compiler prerequisite unavailable"
        targets = {"A": {"shard": "S"}, "B": {"shard": "T"}}
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_REPAIR="/pinned/reader"),
              patch.object(progress, "_archive_checks") as reader):
            for fault in (BrokenPipeError(), json.JSONDecodeError("EOF", "", 0), None):
                with self.subTest(fault=fault):
                    reader.return_value.side_effect = fault
                    reader.return_value.return_value = None
                    self.assertIsNone(progress._repair_missing(reason))
                    self.assertIsNone(progress._repair_missing(reason + ": A\n"))
                    self.assertEqual(progress._repair_missing(reason + ": A"), "A")
                    self.assertEqual(progress._repair_members("A", {"A", "B"}, ["B"], targets, "S"), set())
                    self.assertEqual(progress._repair_members("A", {"A", "B"}, ["A", "B"], targets, "S"), {"A"})

    def test_final_repair_rejects_members_outside_the_required_shard(self):
        targets = {"A": {"shard": "S"}, "B": {"shard": "T"}, "C": None}
        with (patch.dict(progress.os.environ, TRURETURING_REPORT_REPAIR="/pinned/reader"),
              patch.object(progress, "_archive_checks") as reader):
            for response in (["A"], False, ["A", "B"], ["A", "C"], ["unknown"], ["A", "A"], None):
                reader.return_value.return_value = response
                with self.subTest(response=response):
                    names = progress._repair_members("A", {"A", "B"}, ["A", "B", "C", "A"], targets, "S")
                    reader.return_value.assert_called_with("report-repair-members", [
                        "A", [["A", True, True], ["B", True, False], ["C", False, False]]])
                    self.assertEqual(names, set() if response is False else {"A"})

    def test_final_lane_repairs_once_using_original_compiler_index_and_lane_dependencies(self):
        plan = dict(self.compiler, kind="report", compiler_version=self.compiler["version"],
                    version=self.compiler["version"] + "-report", lanes=[["D5.B"]], targets=self.targets)
        index = dict(self.compiler, targets={n: dict(row, shard="pair") for n, row in self.compiler["targets"].items()},
                     shards={"pair": {"members": ["D5.A", "D5.B", "Reg.Claim"]}})
        # D5.B needs D5.A transitively. Reg.Claim shares the archive but this report does not consume it.
        plan["targets"] = {**self.targets, "D5.B": dict(self.targets["D5.B"], report_inputs=["D5.B"])}
        compiler = Mock()
        compiler.published.return_value = index
        error = ValueError("published compiler prerequisite unavailable: D5.A")
        for outcome in ({"saved_shards": 1}, error):
            with (self.subTest(outcome=outcome), patch.dict(progress.os.environ, RUNNER_TEMP=str(self.root)),
                  patch.object(progress, "prepare_mathlib_archives"), patch.object(progress, "Remote",
                      side_effect=[self.remote, compiler]),
                  patch.object(progress, "publication_work", side_effect=[error, outcome]) as work,
                  patch.object(progress, "restore_artifacts", return_value={"D5.B"}) as restore,
                  patch.object(progress, "replace_compiler_inputs") as replace):
                if outcome is error:
                    with self.assertRaisesRegex(ValueError, "unavailable: D5.A"):
                        progress.cache_final_lane(self.root, plan, 0)
                else:
                    progress.cache_final_lane(self.root, plan, 0)
                self.assertEqual(work.call_count, 2)
                self.assertEqual(restore.call_args.args[4], {"D5.A", "D5.B"})
                self.assertIs(restore.call_args.args[3]["targets"], index["targets"])
                self.assertEqual(replace.call_args.args[5], {"D5.A"})

    def test_final_lane_preserves_rejected_keys_and_out_of_scope_errors(self):
        plan = dict(self.compiler, targets=self.targets, compiler_version=self.compiler["version"])
        index = dict(self.compiler, targets={**self.compiler["targets"],
                     "D5.A": dict(self.compiler["targets"]["D5.A"], key="0" * 64)})
        compiler = Mock()
        compiler.published.return_value = index
        for message, expected in (("published compiler prerequisite unavailable: D5.A", "incomplete report compiler"),
                                  ("published compiler prerequisite unavailable: D5.B", "unavailable: D5.B"),
                                  ("worker compiler inputs differ from its plan", "inputs differ")):
            with (self.subTest(message=message), patch.dict(progress.os.environ, RUNNER_TEMP=str(self.root)),
                  patch.object(progress, "Remote", return_value=compiler),
                  patch.object(progress, "publication_work", side_effect=ValueError(message)) as work,
                  self.assertRaisesRegex(ValueError, expected)):
                progress.publish_final_lane(self.root, plan, 0, self.remote, {"D5.A"})
            work.assert_called_once()
            compiler.download.assert_not_called()

    def test_local_conflict_recovers_only_rejected_members_from_checked_archive(self):
        from lean_module_shards import pack_shard
        import shutil
        names = {"D5.A", "D5.B"}
        compiler = self.root / "producer"
        destination = self.root / progress.PROJECT_BUILD
        path = Path("lib/lean/D5/A.olean")
        for name in names:
            file = compiler / progress.PROJECT_BUILD / ("lib/lean/D5/" + name[-1] + ".olean")
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(name.encode())
        archive = self.root / "compiler.tar.gz"
        remote = Mock()
        remote.download.side_effect = lambda _, path: shutil.copyfile(archive, path)
        # This fixture has one compiler facet per member. Production readback still uses
        # both the pinned hash verifier and the complete compiler inventory.
        with (patch("lean_module_shards.check_outputs"), patch("lean_module_shards.verify_backend_hashes", return_value=set())):
            fingerprint = progress.digest("both")
            packed = pack_shard(compiler, self.modules, names, archive, fingerprint, kind="compiler")
            row = dict(packed, key="pair", asset="pair", version=self.compiler["version"], fingerprint=fingerprint)
            live = destination / path
            live.parent.mkdir(parents=True)
            live.write_bytes(b"generated earlier on runner")
            stale_bc = destination / "ir/D5/A.bc"
            stale_bc.parent.mkdir(parents=True)
            stale_bc.write_bytes(b"obsolete optional compiler output")
            with patch.object(progress, "restore_artifacts", wraps=progress.restore_artifacts) as restore:
                installed = {}
                progress.install_compilers(self.root, self.modules, self.targets, remote, dict.fromkeys(names, row), names, installed)
            self.assertEqual([set(c.args[4]) for c in restore.call_args_list], [names, {"D5.A"}])
            self.assertEqual(live.read_bytes(), b"D5.A")
            self.assertFalse(stale_bc.exists())
            self.assertEqual((destination / "lib/lean/D5/B.olean").read_bytes(), b"D5.B")
            self.assertEqual(installed, dict.fromkeys(names, row["sha256"]))
            # A damaged replacement is rejected before the current runner's files change.
            damaged = dict(row, sha256="0" * 64)
            with self.assertRaisesRegex(ValueError, "checksum mismatch"):
                progress.install_compilers(self.root, self.modules, self.targets, remote, {"D5.A": damaged}, {"D5.A"}, installed)
            self.assertEqual(live.read_bytes(), b"D5.A")
            self.assertEqual(installed, dict.fromkeys(names, row["sha256"]))

    def test_changed_compiler_digest_replaces_only_the_selected_local_outputs(self):
        row = dict(self.compiler["shards"]["D5.A"], version=self.compiler["version"], sha256="e" * 64)
        installed = {"D5.A": "0" * 64}
        destination = self.root / progress.PROJECT_BUILD
        previous = destination / "lib/lean/D5/A.olean"
        sibling = destination / "lib/lean/D5/B.olean"
        previous.parent.mkdir(parents=True)
        previous.write_bytes(b"previous")
        sibling.write_bytes(b"sibling")

        def restore(root, modules, targets, index, names, remote, clean, kind):
            self.assertEqual(previous.read_bytes(), b"previous")
            file = clean / previous.relative_to(destination)
            file.parent.mkdir(parents=True)
            file.write_bytes(b"replacement")
            return {"D5.A"}

        with patch.object(progress, "restore_artifacts", side_effect=restore):
            progress.install_compilers(self.root, self.modules, self.targets, Mock(), {"D5.A": row}, {"D5.A"}, installed)
        self.assertEqual(installed, {"D5.A": row["sha256"]})
        self.assertEqual(previous.read_bytes(), b"replacement")
        self.assertEqual(sibling.read_bytes(), b"sibling")

    def test_canonical_publication_takes_over_between_ready_batches(self):
        layout = self.legacy_layout(1)
        for terminal, index in (("success", None), (None, self.compiler)):
            with self.subTest(terminal=terminal):
                compiler = Mock()
                compiler.confirmed.return_value = {}
                compiler.published.side_effect = [None, index]
                clock = [0]

                def published_batch(*args):
                    clock[0] += progress.POLL_SECONDS

                with (patch.object(progress.time, "monotonic", side_effect=lambda: clock[0]),
                      patch.object(progress, "parent_state", side_effect=[None, terminal]),
                      patch.object(progress, "current_compilers", return_value=dict.fromkeys(self.targets)),
                      patch.object(progress, "install_compilers"),
                      patch.object(progress, "publish_groups", side_effect=published_batch) as publish):
                    progress.work(self.root, layout, self.compiler, 0, 123, 2,
                                  self.make_remote(kind="report", lane=0), compiler)
                self.assertEqual(publish.call_count, 1)
                self.assertEqual(compiler.published.call_args.args, (self.compiler["version"],))

    def test_ready_batches_publish_the_first_group_then_fill_by_member_count(self):
        members = {name: range(size) for name, size in zip("abcdefg", [4, 16, 16, 15, 15, 3, 16], strict=True)}
        self.assertEqual(list(progress.build_batches(list(members), members, first=True)),
                         [["a"], ["b", "c", "d", "e"], ["f", "g"]])

    def test_only_confirmed_warm_seeds_are_eligible(self):
        warm = dict(self.compiler["shards"]["D5.A"], version=self.compiler["version"], sha256="a" * 64)
        cold = dict(self.compiler["shards"]["D5.B"], version=self.compiler["version"], sha256="b" * 64)
        self.compiler["compiler_dag"] = dict(
            coherent=True, units={"cold": {"members": ["D5.B"]}},
            seeds={"owners": {"D5.A": "warm", "D5.B": "cold"}, "rows": {"warm": warm, "cold": cold}},
        )
        remote = Mock()
        remote.confirmed.side_effect = dict
        self.assertEqual(progress.warm_compilers(self.compiler, remote), {"D5.A": warm})
        self.assertEqual(remote.confirmed.call_args.args, ({"warm": warm},))

    def test_repacking_exact_previous_reports_skips_extraction(self):
        layout = self.legacy_layout(1)
        tag = self.remote.version(self.source)
        plan = progress.partial_plan(layout, tag, layout["groups"])
        group = "D5.A-early-1"
        base = {"kind": None}
        self.write_report(self.root, "D5.A")

        def restore(root, modules, targets, index, names, remote, destination, kind, *, restored):
            self.assertIs(index, base)
            self.assertEqual(kind, "report")
            restored.update(names)
            return restored

        with (patch.object(progress, "restore_artifacts", side_effect=restore),
              patch("lean_module_shards.verify_backend_hashes"),
              patch.object(progress, "materialize") as extract):
            progress.publish_groups(self.root, self.modules, self.targets, self.remote, plan, [group],
                                    {"D5.A": ["D5.A"]}, base)
        extract.assert_not_called()
        self.assertEqual(self.remote.partials(plan).keys(), {group})

    def published_group_fixture(self, *, gzip_fingerprint=None):
        names = ["D5.A", "D5.B"]
        old_source = "e" * 40
        old_version = self.remote.version(old_source)
        physical = self.remote.version("f" * 40) + "-part-3"
        def row(group):
            return shard_row(self.mathlib, self.mathlib_version, self.targets, group, names, kind="report",
                             compiler_key=f"v1.2.3-{group}.tar.gz")
        old, current = row("Before"), row("After")
        path = self.root / "published.tar.gz"
        files = {n: set(report_paths(n)) for n in names}
        for name in names:
            self.write_report(self.root, name)
        with patch("lean_module_shards.checked_shard_files", return_value=(files, {})):
            archive = progress.pack_shard(self.root, self.modules, names, path,
                                          gzip_fingerprint or old["fingerprint"], kind="report")
        self.remote.catalog(old_version, create=True)
        self.remote.stage(physical, old["asset"], path, archive["sha256"])
        base = dict(schema=progress.SCHEMA, kind="report", version=old_version, source=old_source,
                    compiler_version="lean-modules-" + old_source, mathlib=self.mathlib,
                    targets={n: dict(self.targets[n], shard="Before") for n in names},
                    shards={"Before": dict(old, **archive, version=physical)})
        plan = dict(kind="report", mathlib=self.mathlib, version=self.remote.version(self.source),
                    shards={"After": current}, source_only=True)
        return plan, base, path

    def test_whole_promoted_shard_copies_exact_bytes_without_module_cache_writes(self):
        plan, base, path = self.published_group_fixture()
        with (patch.dict(progress.os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch.object(progress.report_units, "write_entry") as put,
              patch.object(progress, "materialize") as extract, patch.object(progress, "pack_shard") as pack,
              patch.object(progress, "restore_artifacts") as restore):
            for reuse_only in (True, False):
                saved = progress.publish_groups(self.root, self.modules, self.targets, self.remote, plan,
                                                ["After"], {}, base, reuse_only=reuse_only)
                self.assertEqual(saved, {"After"})
        put.assert_not_called()
        self.assertEqual(self.service.uploads, 2)
        self.assertEqual(self.service.files[plan["version"], plan["shards"]["After"]["asset"]], path.read_bytes())
        extract.assert_not_called()
        pack.assert_not_called()
        restore.assert_not_called()

    def test_one_changed_key_skips_whole_shard_reuse_without_extraction(self):
        plan, base, _ = self.published_group_fixture()
        self.targets["D5.B"]["key"] = "9" * 64
        with (patch.object(progress, "restore_artifacts") as restore, patch.object(progress, "materialize") as extract,
              patch.object(progress, "pack_shard") as pack):
            self.assertEqual(progress.publish_groups(self.root, self.modules, self.targets, self.remote,
                                                     plan, ["After"], {}, base, reuse_only=True), set())
        self.assertEqual(self.service.uploads, 1)
        restore.assert_not_called()
        extract.assert_not_called()
        pack.assert_not_called()

    def test_old_shard_source_header_and_digest_are_checked_before_copy(self):
        plan, base, _ = self.published_group_fixture(gzip_fingerprint="9" * 64)
        old = base["shards"]["Before"]
        def copy():
            return progress.publish_groups(self.root, self.modules, self.targets, self.remote,
                                           plan, ["After"], {}, base, reuse_only=True)
        with self.assertRaisesRegex(ValueError, "embedded report fingerprint"):
            copy()
        with patch.dict(self.service.releases[old["version"]], target_commitish=self.source):
            with self.assertRaisesRegex(ValueError, "tag differs"):
                copy()
        self.service.files[old["version"], old["asset"]] += b"corrupt"
        with self.assertRaisesRegex(ValueError, "readback differs"):
            copy()
        self.assertEqual(self.service.uploads, 1)

    def test_mathlib_archive_report_prerequisites_are_scoped_and_package_qualified(self):
        (self.root / ".lake/packages/mathlib/Archive").mkdir(parents=True)
        reads = []
        def headers(root, modules, *, sources, external):
            reads.append(sources)
            external.update({n: {"Mathlib.Init", "OmegaBuild.Commands"} for n in sources})
            if "D5.B" in sources:
                external["D5.B"].add("Archive.Sensitivity")
        with (patch.object(progress, "project_imports", side_effect=headers),
              patch.object(progress.subprocess, "run") as build):
            progress.prepare_mathlib_archives(self.root, self.modules, set())
            progress.prepare_mathlib_archives(self.root, self.modules, {"D5.A"})
            build.assert_not_called()
            progress.prepare_mathlib_archives(self.root, self.modules, {"D5.B", "D5.A"})
        self.assertEqual(reads, [["D5.A"], ["D5.A", "D5.B"]])
        build.assert_called_once_with(["lake", "-d", "tools/lean-inspector-reg", "--no-cache", "build",
                                       "@mathlib/+Archive.Sensitivity:leanArts"], cwd=self.root, check=True)

    def test_only_module_no_build_misses_can_be_deferred(self):
        header = "✖ [2/298] Building OmegaBuild.Commands\nerror: target is out-of-date and needs to be rebuilt\n"
        summary = "Some required targets logged failures:\n- OmegaBuild.Commands\nerror: build failed\n"

        def fixture(command, *, cwd, stdin, stdout, stderr):
            self.assertEqual(cwd, self.root)
            self.assertEqual(command, [sys.executable, "-u", "-B", str(Path(progress.__file__).resolve()), "extract"])
            self.assertEqual((stdout, stderr), (progress.subprocess.PIPE, progress.subprocess.STDOUT))
            self.assertEqual(json.load(stdin), dict(reports=["D5.A"], inputs=["Reg.Claim"]))
            child = MagicMock()
            child.__enter__.return_value = child
            child.stdout = io.BytesIO(output.encode())
            child.wait.return_value = 1
            return child

        for output, error in [(header + summary, progress.PrebuiltMiss),
                              (header + "error: invalid provenance\n" + summary, progress.subprocess.CalledProcessError),
                              (header + summary.replace("OmegaBuild.Commands", "D5.A"), progress.subprocess.CalledProcessError),
                              ("build error\n", progress.subprocess.CalledProcessError)]:
            captured = io.StringIO()
            with (self.subTest(output=output), patch.object(progress.subprocess, "Popen", side_effect=fixture),
                  redirect_stdout(captured), self.assertRaises(error)):
                progress.materialize(self.root, ["D5.A"], {"Reg.Claim"})
            self.assertEqual(captured.getvalue(), output)

    def test_inspector_stream_is_visible_before_exit_and_preserves_large_diagnostics(self):
        captured = io.StringIO()

        def reads():
            yield b"Inspector started\n"
            self.assertEqual(captured.getvalue(), "Inspector started\n")
            for _ in range(32):
                yield b"x" * (64 * 1024)
            yield b"xcomplete incident diagnostics\n"
            yield b""

        def check_complete():
            self.assertTrue(captured.getvalue().endswith("complete incident diagnostics\n"))
            return 12

        def fixture(command, *, cwd, stdin, stdout, stderr):
            self.assertEqual((command, cwd, stdin.read()), (["inspector"], self.root, b"{}"))
            self.assertEqual((stdout, stderr), (progress.subprocess.PIPE, progress.subprocess.STDOUT))
            child = MagicMock()
            child.__enter__.return_value = child
            child.stdout.read1.side_effect = reads()
            child.wait.side_effect = check_complete
            return child

        with (patch.object(progress.subprocess, "Popen", side_effect=fixture), redirect_stdout(captured),
              self.assertRaises(progress.subprocess.CalledProcessError) as error):
            progress.run_inspector(self.root, ["inspector"], "{}")
        self.assertEqual(error.exception.returncode, 12)
        self.assertEqual(captured.getvalue(), "Inspector started\n" + "x" * (2 * 1024**2 + 1)
                         + "complete incident diagnostics\n")

    def test_worker_observes_only_changed_zips_verified_cache_and_installed_modules(self):
        names = ["D5.A", "D5.B"]
        tracker = progress.ReportProgress(2, 2, unit="modules", owned=set(names))
        tracker.assign("ready batch", names)
        old, new = [self.root / progress.PROJECT_BUILD / report_paths(n)[0] for n in names]
        old.parent.mkdir(parents=True)
        old.touch()
        active = progress.ACTIVE_PROGRESS.set(tracker)
        self.addCleanup(progress.ACTIVE_PROGRESS.reset, active)
        row = dict(version="test", asset="fixture.tgz", sha256="f" * 64)
        installed = {names[0]: row["sha256"]}
        def restore(*args):
            tracker.emit("sampling a running download", force=True)
            return {names[1]}
        def inspect(*args):
            new.write_bytes(b"new report")
            tracker.emit("heartbeat", force=True)

        log = io.StringIO()
        with (redirect_stdout(log), patch.object(progress, "restore_artifacts", side_effect=restore),
              patch.object(progress, "run_inspector", side_effect=inspect)):
            tracker.observe("restored", {names[0]})
            progress.install_compilers(self.root, self.modules, self.targets, None, dict.fromkeys(names, row),
                                       set(names), installed)
            tracker.emit("after verification", force=True)
            progress.materialize(self.root, names, set(names))
            tracker.observe("cache", {names[1], "D5.OtherLane"})
            tracker.observe("cache", {names[1]})
            tracker.waiting(set(names), {n: {"Reg.Claim"} for n in names}, {}, {}, set())
            tracker.emit("final", final=True)
        output = log.getvalue()
        self.assertIn("batch ready batch (2 reports including D5.A, D5.B)", output)
        self.assertIn("installed 1/2 required modules, reading fixture.tgz for D5.B", output)
        self.assertIn("installed 2/2 required modules", output)
        self.assertIn("D5.A needs 1 missing inputs including Reg.Claim", output)
        self.assertIn("ZIPs written in active batch 1/2 (awaiting Inspector exit)", output)
        self.assertIn("restored module cache hits 1 | Inspector-generated ZIPs 1 | upload-confirmed modules 1", output)
        self.assertEqual(tracker.observed["generated"], {names[1]})

    def test_isolated_repeated_no_build_miss_leaves_its_sibling_ready(self):
        tracker = progress.ReportProgress(0, 2)
        tracker.inventory(ready=2)
        calls = []
        def publish(*args):
            groups = list(args[5])
            calls.append(groups)
            if "blocked" in groups:
                raise progress.PrebuiltMiss("D5.Parent")
            tracker.settled(conflict=False)

        with patch.object(progress, "publish_groups", side_effect=publish):
            progress.publish_ready(self.root, {}, {}, self.remote, {}, ["blocked", "ready"], {}, None, tracker)
        self.assertEqual(calls, [["blocked", "ready"], ["blocked"], ["ready"]])
        self.assertEqual((tracker.published, tracker.input_misses, tracker.ready), (1, 1, 0))

    def test_wait_for_new_archive_before_retrying_prebuilt_input(self):
        layout = self.legacy_layout(1)
        old = {n: {"sha256": "a" * 64} for n in self.targets}
        new = dict(old, **{"D5.A": {"sha256": "b" * 64}})
        compiler = Mock()
        compiler.deadline = None
        compiler.confirmed.return_value = {}
        calls = []
        def publish(*args):
            group, = args[5]
            calls.append(group)
            if group == "D5.A-early-1" and len(calls) <= 2:
                raise progress.PrebuiltMiss("D5.A")
            args[-1].settled(conflict=False)
        with (patch.object(progress, "compiler_status", return_value=None),
              patch.object(progress, "current_compilers", side_effect=[old, old, new]) as inventory,
              patch.object(progress, "install_compilers"), patch.object(progress, "publish_groups", side_effect=publish),
              patch.object(progress.time, "sleep") as pause):
            progress.work(self.root, layout, self.compiler, 0, 123, 2, self.remote, compiler)
        self.assertEqual(calls, ["D5.A-early-1", "D5.A-early-1", "D5.B-early-1", "D5.A-early-1"])
        self.assertEqual(inventory.call_count, 3)
        pause.assert_called_once()

    def test_conflicting_early_asset_leaves_other_ready_groups_publishable(self):
        layout = self.legacy_layout(1)
        version = self.remote.version(self.source)
        groups = layout["lanes"][0]
        plan = progress.partial_plan(layout, version, groups)
        rejected = plan["shards"][groups[0]]["asset"]
        bad = self.root / rejected
        bad.write_bytes(b"interrupted report transport")
        self.remote.stage(version, rejected, bad, progress.host.archive_sha(bad, None))
        for target in ("D5.A", "D5.B"):
            self.write_report(self.root, target)
        tracker = progress.ReportProgress(0, len(groups))
        tracker.inventory(ready=len(groups))
        with (patch.object(progress, "restore_artifacts"), patch.object(progress, "materialize"),
              patch("lean_module_shards.verify_backend_hashes")):
            published = progress.publish_groups(self.root, self.modules, self.targets, self.remote, plan, groups,
                                                {n: [n] for n in ("D5.A", "D5.B")}, None, tracker)
        self.assertEqual(published, set(groups[1:]))
        self.assertEqual((tracker.published, tracker.conflicts, tracker.ready), (1, 1, 0))
        self.assertEqual(self.service.files[version, rejected], bad.read_bytes())
        self.assertEqual(self.remote.partials(plan).keys(), set(groups[1:]))

    def test_corrupt_upload_receipt_cannot_complete_group(self):
        layout = self.legacy_layout(1)
        plan = progress.partial_plan(layout, self.remote.version(self.source), layout["lanes"][0])
        fake = Mock()
        fake.save.return_value = {"sha256": "e" * 64, "bytes": 3}
        tracker = progress.ReportProgress(0, 2)
        tracker.inventory(ready=1)
        with (patch.object(progress, "restore_artifacts"), patch.object(progress, "materialize"),
              patch.object(progress, "pack_shard", return_value={"sha256": "f" * 64, "bytes": 3}),
              self.assertRaisesRegex(ValueError, "saved early report payload differs")):
            progress.publish_groups(self.root, self.modules, self.targets, fake, plan, ["D5.A-early-1"],
                                    {"D5.A": ["D5.A"]}, None, tracker)
        self.assertEqual((tracker.published, tracker.conflicts, tracker.ready), (0, 0, 1))

    def test_progress_logs_verified_counts_rate_limited_and_writes_final_summary(self):
        summary = self.root / "summary"
        output = io.StringIO()
        tracker = progress.ReportProgress(3, 10)
        with (patch.dict(progress.os.environ, GITHUB_STEP_SUMMARY=str(summary)), redirect_stdout(output),
              patch.object(progress.time, "monotonic", side_effect=[0, 15, 20, 80, 81])):
            tracker.emit("starting")
            tracker.inventory(recovered=3)
            tracker.inventory(ready=5)
            tracker.emit()
            tracker.settled(conflict=False)
            tracker.emit("first batch", force=True)
            tracker.settled(conflict=True)
            tracker.emit()
            tracker.emit("handoff to final publication", final=True)
        lines = output.getvalue().splitlines()
        self.assertEqual(len(lines), 4)
        self.assertIn("readiness unchecked 10", lines[0])
        self.assertIn("first batch", lines[1])
        self.assertIn("[########------------] 4/10 (40.0%) | recovered 3 | ready 3 | "
                      "waiting for inputs 2 | deferred conflicts 1", lines[-1])
        self.assertIn(lines[-1], summary.read_text())


    def test_physical_archive_can_only_mirror_an_identical_complete_compiler_unit(self):
        plan, base, path = self.published_group_fixture()
        row = base["shards"]["Before"]
        names = set(row["members"])
        identity = progress.digest("unit")
        plan["report_units"] = {identity: dict(id=identity, members=sorted(names), fingerprint=row["fingerprint"])}
        with (patch.dict(progress.os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch.object(progress.report_units, "write_entry", return_value=True) as put,
              progress.report_cache_batch(plan, self.targets) as cache):
            self.assertEqual(cache("After", path, row, {"D5.A"}), set())
            self.assertEqual(cache("After", path, dict(row, fingerprint="f" * 64), names), set())
            put.assert_not_called()
            self.assertEqual(cache("After", path, row, names), names)
            self.assertEqual(put.call_args.args[2:5], ("put-unit", identity, self.source))


def reader_commands(test, *exchanges):
    test.enterContext(patch.dict(progress.os.environ, TRURETURING_REPORT_READY_WAVE="", TRURETURING_REPORT_WAVE="",
                                 TRURETURING_REPORT_PUBLICATION="", TRURETURING_REPORT_ROW="",
                                 TRURETURING_REPORT_OWNER_LANES="", TRURETURING_REPORT_LANES="",
                                 TRURETURING_REPORT_ARCHIVE="", LEAN_REPORT_SHARDS_PER_BATCH="4"))
    pending = iter(exchanges)

    def read(operation, request):
        expected, inputs, reply = next(pending)
        test.assertEqual((operation, request), (expected, inputs))
        return json.loads(json.dumps(reply))

    archive_reader(test, progress).side_effect = read
    test.addCleanup(lambda: test.assertIsNone(next(pending, None)))


class PhysicalWaveBatchTest(unittest.TestCase):
    def assign(self, members, reply, *, workers=64, busy=(), missing=(), cached=(), published=(), shards_per_batch=4):
        names = {n for group in members.values() for n in group}
        groups = {g: sorted(group) for g, group in members.items()}
        physical = {g: {"members": group} for g, group in groups.items()}
        layout = {"groups": {"D5": {"members": dict.fromkeys(sorted(names))}}}
        targets = {n: {"report_inputs": [n]} for n in names}
        ready = names - set(missing)
        request = [workers, shards_per_batch, {n: [n] for n in names}, sorted(ready), sorted(cached), [],
                   sorted(busy), groups, sorted(published), None, {"D5": sorted(names)}]
        reader_commands(self, ("report-ready-wave", request, reply))
        self.assertEqual(progress.assign_ready_wave(layout, targets, ready, set(cached), physical, set(published),
                                                    workers, set(busy), shards_per_batch=shards_per_batch), reply)

    def test_small_owners_share_one_worker_and_oversized_owners_run_independently(self):
        members = {group: {f"{group}.M{i}" for i in range(size)}
                   for group, size in [("A", 1), ("B", 63), ("C", 65), ("D", 40), ("E", 25)]}
        lanes = [{"owners": list(keys), "modules": sorted(n for g in keys for n in members[g])}
                 for keys in ("AB", "C", "D", "E")]
        self.assign(members, lanes)
        self.assign(members, lanes[:1], workers=1)
        self.assign(members, lanes[1:3], workers=2, busy=lanes[0]["modules"])

    def test_warm_physical_groups_batch_by_shard_and_cold_work_budget(self):
        groups = {g: {f"{g}.M{i}" for i in range(100)} for g in "ABCDE"}
        warm = set.union(*groups.values())
        four = [{"owners": list("ABCD"), "modules": sorted(warm - groups["E"])},
                {"owners": ["E"], "modules": sorted(groups["E"])}]
        pairs = [{"owners": list(keys), "modules": sorted(n for g in keys for n in groups[g])}
                 for keys in ("AB", "CD", "E")]
        self.assign(groups, four, cached=warm)
        self.assign(groups, pairs, cached=warm, shards_per_batch=2)
        partial = {n for n in warm if int(n.split(".M")[1]) >= 25}
        self.assign(groups, pairs, cached=partial)
        small = {str(i): {f"M{i}"} for i in range(7)}
        self.assign(small, [{"owners": list(small), "modules": [f"M{i}" for i in range(7)]}])

    def test_published_unit_reads_share_shards_and_keep_cold_work_on_its_lane(self):
        units = {key: {"members": [key]} for key in ("a1", "b1", "a2", "b2", "cold1", "cold2")}
        units.update({"mixed": {"members": ["known", "missing"]}, "cross": {"members": ["left", "right"]}})
        published = {"a1": "A", "a2": "A", "b1": "B", "b2": "B",
                     "known": "C", "left": "X", "right": "Y"}
        physical = {"modules": ["P"], "owners": ["P"]}
        lanes = [physical, {"units": ["a1", "cold1", "b1", "mixed"], "owners": []},
                 {"units": ["a2", "cold2", "b2", "cross"], "owners": []}]
        request = [
            [["a1", [["a1", "A"]]], ["cold1", [["cold1", None]]], ["b1", [["b1", "B"]]],
             ["mixed", [["known", "C"], ["missing", None]]]],
            [["a2", [["a2", "A"]]], ["cold2", [["cold2", None]]], ["b2", [["b2", "B"]]],
             ["cross", [["left", "X"], ["right", "Y"]]]],
        ]
        reply = [[["a1", "cold1", "a2", "mixed"], ["a1", "a2", "cold1", "known", "missing"]],
                 [["b1", "cold2", "b2", "cross"], ["b1", "b2", "cold2", "left", "right"]]]
        reader_commands(self, ("report-group-reads", request, reply))
        progress.group_published_unit_reads(lanes, units, published)
        self.assertEqual(lanes, [physical,
                                 {"units": ["a1", "cold1", "a2", "mixed"], "owners": [],
                                  "modules": ["a1", "a2", "cold1", "known", "missing"]},
                                 {"units": ["b1", "cold2", "b2", "cross"], "owners": [],
                                  "modules": ["b1", "b2", "cold2", "left", "right"]}])

    def test_units_of_different_sizes_keep_their_original_slots(self):
        units = {"a": {"members": ["A"]}, "b": {"members": ["B"]},
                 "pairA": {"members": ["A1", "A2"]}, "pairB": {"members": ["B1", "B2"]}}
        published = {n: n[0] for unit in units.values() for n in unit["members"]}
        lanes = [{"units": ["b", "pairA"]}, {"units": ["pairB", "a"]}]
        request = [[["b", [["B", "B"]]], ["pairA", [["A1", "A"], ["A2", "A"]]]],
                   [["pairB", [["B1", "B"], ["B2", "B"]]], ["a", [["A", "A"]]]]]
        reply = [[["a", "pairA"], ["A", "A1", "A2"]], [["pairB", "b"], ["B", "B1", "B2"]]]
        reader_commands(self, ("report-group-reads", request, reply))
        progress.group_published_unit_reads(lanes, units, published)
        self.assertEqual(lanes, [{"units": ["a", "pairA"], "modules": ["A", "A1", "A2"]},
                                 {"units": ["pairB", "b"], "modules": ["B", "B1", "B2"]}])

    def test_existing_grouping_is_retained_when_sorting_would_add_downloads(self):
        units = {key: {"members": [key]} for key in ("a", "b", "c", "d")}
        units.update({"mixedA": {"members": ["left", "coldA"]}, "mixedB": {"members": ["right", "coldB"]}})
        published = dict(a="A", b="B", c="B", d="A", left="B", right="A")
        lanes = [{"units": ["b", "c", "mixedA"]}, {"units": ["a", "d", "mixedB"]}]
        request = [
            [["b", [["b", "B"]]], ["c", [["c", "B"]]], ["mixedA", [["left", "B"], ["coldA", None]]]],
            [["a", [["a", "A"]]], ["d", [["d", "A"]]], ["mixedB", [["right", "A"], ["coldB", None]]]],
        ]
        reader_commands(self, ("report-group-reads", request, []))
        progress.group_published_unit_reads(lanes, units, published)
        self.assertEqual(lanes, [{"units": ["b", "c", "mixedA"]}, {"units": ["a", "d", "mixedB"]}])

    def test_invalid_wave_replies_are_rejected_and_trivial_reads_skip_the_reader(self):
        inputs = {"A": ["A", "Dep"], "B": ["B"]}
        targets = {n: {"report_inputs": deps} for n, deps in inputs.items()}
        units = {"b": {"members": ["B"]}, "a": {"members": ["A"]}}
        lanes = [{"units": ["b"]}, {"units": ["a"]}]
        ready = [2, 4, inputs, [], [], ["A"], [], {}, [], [["b", ["B"]], ["a", ["A"]]], {}]
        reads = [[["b", [["B", None]]]], [["a", [["A", "S"]]]]]
        reader_commands(self, ("report-ready-wave", ready, None), ("report-group-reads", reads, None))
        with self.assertRaisesRegex(ValueError, "invalid report wave observations"):
            progress.assign_ready_wave({}, targets, set(), set(), {}, set(), 2, set(), restorable={"A"}, units=units)
        progress.group_published_unit_reads(lanes, units, {})
        progress.group_published_unit_reads(lanes[:1], units, {"A": "S"})
        with self.assertRaisesRegex(ValueError, "invalid report wave observations"):
            progress.group_published_unit_reads(lanes, units, {"A": "S"})
        self.assertEqual(lanes, [{"units": ["b"]}, {"units": ["a"]}])

    def test_ready_groups_proceed_past_busy_and_incomplete_neighbors(self):
        members = {"A": {"a"}, "B": {"busy"}, "C": {"missing", "ready"},
                   "D": {"d"}, "E": {"e"}, "F": {"cached"}}
        lanes = [{"owners": ["A", "D", "E"], "modules": ["a", "d", "e"]},
                 {"owners": [], "modules": ["ready"]}]
        self.assign(members, lanes, busy={"busy"}, missing={"missing", "e"}, cached={"cached"}, published={"E", "F"})


if __name__ == "__main__":
    unittest.main()
