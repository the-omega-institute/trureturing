"""Exercise early selection and the pinned Release and report shard readers."""

from contextlib import redirect_stderr, redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import MagicMock, Mock, patch
import zipfile

import restore_report_progress as reader
from lean_artifact_inventory import Module, PROJECT_BUILD
import lean_cache_release as host
import lean_module_shards as shards
from lean_generation_objects import GitHubHTTP
from lean_module_cache import shard_fingerprint
from lean_module_shards import inspector_publication, pack_shard, report_paths


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_module_report(root, name, source):
    public = inspector_publication()
    archive, sidecar, trace = [root / PROJECT_BUILD / path for path in report_paths(name)]
    archive.parent.mkdir(parents=True, exist_ok=True)
    row = dict(module=name, source_path=source.as_posix(),
               source_sha256="sha256:" + digest((root / source).read_bytes()), imports=[], declarations=[])
    with tempfile.TemporaryDirectory(dir=root) as temporary:
        report = Path(temporary) / public.RAW
        report.write_bytes(public.materials.canonical_json(dict(modules=[row], schema=public.materials.REPORT_SCHEMA)))
        with zipfile.ZipFile(public.member(report, ".materials.zip"), "w"):
            pass
        public.write_origin(report, name, dict(inspector_executable_sha256="a" * 64,
                                               producer_sources_sha256="b" * 64),
                            dict(schema="stratalint-judge-input-projection-v1", module=name, inputs=[]))
        public.zip_files(archive, [(public.RAW + suffix, public.member(report, suffix))
                                   for suffix in ("", ".materials.zip", ".provenance.json")])
    hash_value = digest(archive.read_bytes())[:16]
    sidecar.write_text(hash_value)
    trace.write_text(json.dumps(dict(schemaVersion="2025-09-10", synthetic=True, inputs=[], log=[],
                                     outputs=hash_value + ".zip", depHash="00000000000006bb")))


class ReportProgressTests(unittest.TestCase):
    def setUp(self):
        directory = self.enterContext(tempfile.TemporaryDirectory())
        self.root = Path(directory)
        self.producer = self.root / "producer"
        self.destination = self.root / PROJECT_BUILD
        self.dev, self.source, self.base = ("d" * 40, "c" * 40, "b" * 40)
        self.version = f"lean-modules-{self.source}-report"
        self.active = f"lean-modules-{self.dev}-report"
        self.base_version = f"lean-modules-{self.base}-report"
        self.mathlib = "a" * 40
        self.tag_source = self.source
        self.overflow_source = self.source
        self.protected = True
        self.compiler = "/protected/compiler"
        self.enterContext(patch.dict(os.environ, clear=True, TRURETURING_REPORT_COMPILER=self.compiler,
                                     LEAN_MODULE_ACTIONS_CACHE="0"))
        self.history = Mock(return_value=subprocess.CompletedProcess([], 0, json.dumps([self.dev, self.source]), ""))
        self.enterContext(patch.object(subprocess, "run", side_effect=self.run_history))
        self.processes = []
        self.enterContext(patch.object(subprocess, "Popen", side_effect=self.launch))
        self.addCleanup(self.assertEqual, self.processes, [])
        self.early = Mock(return_value=[])
        self.mirrors = Mock(side_effect=AssertionError("unexpected report mirror lookup"))
        self.fingerprint = Mock(return_value=True)
        self.facts_stub = patch.multiple(reader, _standalone_facts_reader=lambda: "facts",
                                         _archive_checks={"facts": self.check_archive}.__getitem__)
        self.facts_stub.start()
        self.addCleanup(self.facts_stub.stop)
        self.tags = [self.version, self.base_version]
        self.downloads, self.requests = [], []
        self.assets, self.payloads, self.addresses = {}, {}, {}
        self.layout = dict(schema=reader.PROGRESS_SCHEMA, source=self.source, mathlib=self.mathlib, groups={})
        self.scoped_roots = []
        self.targets = {
            "Demo.Root": dict(deps=["Demo.Dependency", "Demo.Changed"], key=digest(b"root")),
            "Demo.Dependency": dict(deps=[], key=digest(b"dependency")),
            "Demo.Changed": dict(deps=[], key=digest(b"current-transitive-key")),
            "Demo.Utility": dict(deps=[], key=digest(b"utility")),
            "Demo.Local": dict(deps=[], key=digest(b"local")),
            "Demo.Unrelated": dict(deps=[], key=digest(b"unrelated")),
        }
        self.modules = {name: Module("trureturing", Path(name.replace(".", "/") + ".lean"), Path("."), report=True)
                        for name in self.targets}
        for module in self.modules.values():
            for root in (self.root, self.producer):
                source = root / module.source
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text("def exampleValue := 0\n")
        self.enterContext(patch.object(reader, "checkout_targets", side_effect=self.checkout))
        self.enterContext(patch.object(reader, "publication_mathlib", return_value=(self.mathlib, "fixture")))
        self.enterContext(patch.object(host, "gh", side_effect=self.gh))
        self.enterContext(patch.object(GitHubHTTP, "api", side_effect=self.api))
        self.enterContext(patch.object(GitHubHTTP, "asset", side_effect=self.asset))
        if hasattr(shards, "_worker_publication"):
            self.enterContext(patch.object(shards, "_worker_publication", return_value=None))
        self.enterContext(patch.object(shards, "read_artifact_hashes", side_effect=self.read_lake_hashes))

    def run_history(self, command, **options):
        self.assertEqual(command[:2], [self.compiler, "report-history"])
        return self.history(command, **options)

    def check_archive(self, operation, request):
        if operation == "report-unit-row":
            key, receipt, mathlib, pairs, facts = request
            row = self.unit_rows[key]
            self.assertEqual((receipt, mathlib, facts), (row["compiler_receipt"], self.mathlib, row.get("facts")))
            self.assertEqual(pairs, [(n, self.targets[n]["key"]) for n in row["members"]])
            return row
        if operation == "report-unit-writes":
            return self.unit_writes(request)
        if operation == "report-early-groups":
            return self.early(request)
        if operation == "report-mirrors":
            return self.mirrors(request)
        if operation == "report-fingerprint":
            mathlib, rows = request
            targets = {name: {"key": key} for name, key in rows}
            return shard_fingerprint(mathlib, targets, targets, kind="report")
        self.assertEqual(operation, "fingerprint")
        path, key = request
        self.assertTrue(Path(path).is_absolute() and Path(path).is_file())
        return self.fingerprint(path, key)

    def launch(self, command, **options):
        self.assertTrue(self.processes, command)
        expected, child = self.processes.pop(0)
        self.assertEqual(command, expected)
        self.assertEqual(options["stdin"], subprocess.PIPE)
        self.assertEqual(options["stdout"], subprocess.PIPE)
        self.assertTrue(options["text"])
        self.assertEqual(options["encoding"], "utf-8")
        return child

    def expect_reader(self, command, requests, replies):
        sent = io.StringIO()
        child = MagicMock(stdin=Mock(write=sent.write),
                          stdout=io.StringIO("".join(json.dumps(row) + "\n" for row in replies)))
        child.__enter__.return_value = child
        child.wait.return_value = 0
        self.processes.append((command, child))

        def check_input():
            data = sent.getvalue()
            if command[-1] != "report-fact-inputs":
                self.assertTrue(data.endswith("\n"))
                self.assertEqual(child.stdin.flush.call_count, len(requests))
            self.assertEqual([json.loads(line) for line in data.splitlines()], requests)

        self.addCleanup(check_input)
        return child

    def expect_pr_reader(self, operation, requests, replies):
        tool = "trureturing-compiled-judge-runtime"
        profile = Path(__file__).resolve().parents[2] / "Meta/pr-report-restore"
        command = ["mise", "-C", profile, "exec", "http:" + tool, "--", tool, operation]
        self.expect_reader(command, requests, replies)

    def checkout(self, root, *, kind, requested, restore_only, scope_roots):
        self.assertEqual(root, self.root)
        self.assertEqual(kind, "report")
        self.assertTrue(restore_only)
        self.assertEqual(scope_roots, set(requested))
        if "Demo.Root" in scope_roots:
            scope_roots.add("Demo.Utility")
        self.scoped_roots.append(scope_roots)
        return self.modules, self.targets

    def test_pr_uses_protected_root_without_ancestor_queries(self):
        import report_cache_facts as policy
        import report_progress_units as unit_cache

        names = {"Demo.Root", "Demo.Dependency", "Demo.Changed", "Demo.Utility"}
        for n in names:
            self.targets[n]["report_inputs"] = [n]
        self.targets["Demo.Dependency"]["deps"] = ["Demo.Utility"]
        parents = {"Demo.Root": ["Demo.Changed", "Demo.Dependency"], "Demo.Dependency": ["Demo.Utility"],
                   "Demo.Changed": [], "Demo.Utility": []}
        graph = {**parents, "Demo.Local": [], "Demo.Unrelated": []}
        inputs = {name: [name] for name in names}
        current = {name: self.targets[name]["key"] for name in names}
        keys = {name: digest(name.encode()) for name in names}
        self.expect_pr_reader("report-fact-inputs", [[None, graph, inputs, current]], [[keys, parents]])
        self.expect_pr_reader("report-frontiers", [
            [["Demo.Root"], sorted(names), parents], {"Demo.Root": sorted(names)},
        ], [{"request": ["Demo.Root"]}, {"visited": ["Demo.Root"], "covered": sorted(names)}])
        unit = {"id": "f" * 64, "members": sorted(names), "facts": keys}
        digest_rows = {n: {"origin": {"report_sha256": self.targets[n]["key"]}} for n in names}
        facts = Mock()
        facts.read.side_effect = lambda build, name, key: {"facts": digest_rows}
        facts.named_materials.return_value = {}
        reads = []
        def install(root, bridge, units, modules, wanted, **options):
            self.assertTrue(options["trusted_report_cache"])
            reads.append(set(wanted))
            return set(wanted)
        result = {}
        manifest = self.root / "facts.json"
        with (patch.object(unit_cache, "discover_units", return_value=({"unit": unit}, names)),
              patch.object(unit_cache, "restore_units", side_effect=install),
              patch.object(reader.lean_module_shards, "inspector_publication", return_value=facts),
              patch.object(reader, "restore_actions", side_effect=AssertionError("ancestor lookup"))):
            reader.restore_pr_reports(self.root, "bridge", self.mathlib, self.modules, self.targets, {"Demo.Root"},
                                      names, set(), manifest, result)
        self.assertEqual(reads, [{"Demo.Root"}])
        self.assertEqual((result["fact_hits"], result["fact_covered"], result["missed"]), (1, 4, 0))
        self.assertEqual(json.loads(manifest.read_text())["keys"], {"Demo.Root": keys["Demo.Root"]})
        changed = {n: dict(v) for n, v in self.targets.items()}
        changed["Demo.Utility"]["key"] = digest(b"changed utility")
        updated = {**current, "Demo.Utility": digest(b"changed utility")}
        revised = {**keys, "Demo.Root": digest(b"new root"), "Demo.Utility": digest(b"new leaf")}
        self.expect_pr_reader("report-fact-inputs", [[None, graph, inputs, updated]], [[revised, parents]])
        new, _ = policy.fact_inputs(changed, root=self.root)
        self.assertNotEqual(keys["Demo.Root"], new["Demo.Root"])
        self.assertEqual(keys["Demo.Changed"], new["Demo.Changed"])

    def test_frontier_cold_shared_utility_and_mixed_hits(self):
        from report_cache_facts import restore_frontiers
        parents = {"A": {"B", "C"}, "B": {"X"}, "C": {"X"}, "X": set(), "U": set()}
        graph = [["A"], sorted(parents), {"A": ["B", "C"], "B": ["X"], "C": ["X"], "X": [], "U": []}]
        for warm, expected, replies, hits in (
            ({}, [{"A"}, {"B", "C"}, {"X"}, {"U"}], [{}, {}, {}, {}], []),
            ({"B": {"B", "X"}}, [{"A"}, {"B", "C"}, {"U"}], [{}, {"B": ["B", "X"]}, {}], ["B", "X"]),
        ):
            steps = [{"request": sorted(layer)} for layer in expected]
            steps.append({"visited": sorted(set.union(*expected)), "covered": hits})
            self.expect_pr_reader("report-frontiers", [graph, *replies], steps)
            calls = []
            def lookup(layer):
                calls.append(set(layer))
                return {n: warm[n] for n in layer if n in warm}
            visited, covered = restore_frontiers({"A"}, set(parents), parents, lookup)
            self.assertEqual(calls, expected)
            self.assertEqual(covered, set(hits))
            self.assertEqual(visited | covered, set(parents))

    def test_frontier_rejects_unrequested_or_incomplete_hits(self):
        from report_cache_facts import restore_frontiers
        parents = {"A": {"B"}, "B": set()}
        for reply in ({"B": {"B"}}, {"A": {"B"}}):
            self.expect_pr_reader("report-frontiers", [
                [["A"], ["A", "B"], {"A": ["B"], "B": []}], {k: sorted(v) for k, v in reply.items()},
            ], [{"request": ["A"]}])
            with self.subTest(reply=reply), self.assertRaisesRegex(ValueError, "missing report frontier result"):
                restore_frontiers({"A"}, set(parents), parents, lambda _: reply)

    def gh(self, deadline, *args):
        self.assertGreater(deadline, 0)
        self.assertTrue(args[1].endswith("/git/ref/heads/lean-modules-published-report"), args)
        if self.base is None:
            raise host.GitHubCommandError(1, args, output='{"status":"404"}', stderr="HTTP 404: Not Found")
        return json.dumps({"ref": "refs/heads/lean-modules-published-report", "object": {"sha": self.base}})

    def api(self, path, *, method="GET", **_):
        self.assertEqual(method, "GET")
        self.requests.append(path)
        if path == "branches/dev":
            return dict(name="dev", protected=self.protected, commit={"sha": self.dev})
        if path == "git/matching-refs/tags/lean-modules-":
            return [dict(ref="refs/tags/" + tag, object=dict(type="commit", sha=reader.TAG.fullmatch(tag)[1]))
                    for tag in self.tags]
        if path == "git/ref/tags/" + self.version:
            return dict(ref="refs/tags/" + self.version, object=dict(type="commit", sha=self.tag_source))
        if path == "git/ref/tags/" + self.version + "-part-2":
            return dict(ref="refs/tags/" + self.version + "-part-2", object=dict(type="commit", sha=self.overflow_source))
        for marker in (self.base, self.source):
            if marker is not None and path == f"compare/{marker}...{self.dev}?per_page=1":
                return dict(status="ahead", ahead_by=2, merge_base_commit={"sha": marker})
        if path == "git/matching-refs/tags/" + self.version + "-part-":
            return [{"ref": "refs/tags/" + self.version + "-part-2"}]
        if path.startswith("releases/tags/"):
            tag = path.removeprefix("releases/tags/")
            if tag in self.assets:
                return dict(tag_name=tag, draft=False, id=42, assets=list(self.assets[tag].values()))
            raise host.GitHubCommandError(1, [path], output='{"status":"404"}', stderr="HTTP 404: Not Found")
        self.fail(f"unexpected GitHub request {path}")

    def asset(self, asset, tag, offset=0, length=None):
        self.downloads.append((tag, asset["name"], length))
        data = self.payloads[tag, asset["name"]]
        yield data[offset:] if length is None else data[offset:offset + length]

    def upload_fixture(self, tag, name, payload):
        sha = digest(payload)
        self.assets.setdefault(tag, {})[name] = dict(name=name, state="uploaded",
                                                      size=len(payload), digest="sha256:" + sha)
        self.payloads[tag, name] = payload
        return [tag, len(payload), sha]

    def read_lake_hashes(self, root, request):
        hashes = [digest(Path(path).read_bytes())[:16] for path in request["files"]]
        return hashes + ["valid"] * len(request["localTraces"])

    def write_report(self, root, name):
        write_module_report(root, name, self.modules[name].source)

    def stage_group(self, group, names, *, changed=(), overflow=False, uploaded=True, hits=None):
        members = {name: digest(name.encode()) if name in changed else self.targets[name]["key"] for name in names}
        inputs = {name: {"key": key} for name, key in members.items()}
        fingerprint = shard_fingerprint(self.mathlib, inputs, members, kind="report")
        asset = f"early-report-{fingerprint}.tar.gz"
        self.layout["groups"][group] = dict(members=members, fingerprint=fingerprint, asset=asset)
        if hits is None or hits:
            shard = dict(self.layout["groups"][group], members=sorted(names), key=asset, artifact_kind="report")
            self.early.return_value.append([group, shard, hits if hits is not None else shard["members"]])
        tag = self.version + "-part-2" if overflow else self.version
        if uploaded:
            for name in names:
                self.write_report(self.producer, name)
            path = self.root / asset
            pack_shard(self.producer, self.modules, names, path, fingerprint, kind="report")
            self.addresses[group] = self.upload_fixture(tag, asset, path.read_bytes())
        return tag, asset

    def expect_mirrors(self, *groups):
        rows = {group: self.addresses[group] for group in groups}
        expected = [(group, tag, "uploaded", size, "sha256:" + sha)
                    for group, (tag, size, sha) in rows.items()]

        def reply(candidates):
            self.assertCountEqual(candidates, expected)
            return [rows, []]

        self.mirrors.side_effect = reply
        self.addCleanup(self.mirrors.assert_called)

    def restore(self, *requested, with_published=False):
        self.upload_fixture(self.version, reader.LAYOUT, json.dumps(self.layout).encode())
        with redirect_stderr(io.StringIO()):
            return reader.restore(self.root, list(requested), with_published=with_published)

    def assert_present(self, names):
        for name in self.targets:
            for path in report_paths(name):
                self.assertEqual((self.destination / path).is_file(), name in names, path)

    def test_indexed_report_restores_only_matching_keys(self):
        names = ["Demo.Root", "Demo.Changed"]
        tag, asset = self.stage_group("Demo", names, changed=["Demo.Changed"])
        group = self.layout["groups"]["Demo"]
        payload = self.payloads[tag, asset]
        row = dict(artifact_kind="report", members=names, fingerprint=group["fingerprint"],
                   bytes=len(payload), sha256=digest(payload))
        index = dict(kind="report", schema=reader.SCHEMA, shards={"Demo": row},
                     targets={n: dict(key=k, shard="Demo") for n, k in group["members"].items()})
        remote = Mock()
        remote.download.side_effect = lambda row, path: path.write_bytes(payload)
        restored = {"previous"}
        result = reader.restore_artifacts(self.root, self.modules, self.targets, index, set(names), remote,
                                          self.destination, "report", restored=restored)
        self.assertIs(result, restored)
        self.assertEqual(restored, {"previous", "Demo.Root"})
        self.assert_present({"Demo.Root"})
        remote.download.assert_called_once()

    def test_indexed_projection_stays_out_of_the_live_cache(self):
        exact, candidate = "Demo.Root", "Demo.Changed"
        names = [exact, candidate]
        tag, asset = self.stage_group("Demo", names, changed=[candidate])
        group = self.layout["groups"]["Demo"]
        payload = self.payloads[tag, asset]
        row = dict(artifact_kind="report", members=names, fingerprint=group["fingerprint"],
                   bytes=len(payload), sha256=digest(payload))
        index = dict(kind="report", schema=reader.SCHEMA, shards={"Demo": row},
                     targets={n: dict(key=k, shard="Demo") for n, k in group["members"].items()})
        remote = Mock()
        remote.download.side_effect = lambda row, path: path.write_bytes(payload)
        (self.root / self.modules[candidate].source).write_text("changed locally")
        result = reader.restore_artifacts(self.root, self.modules, self.targets, index, set(names), remote,
                                          self.destination, "report", report_candidates=True)
        self.assertEqual(result, {exact})
        self.assert_present({exact})
        area = self.destination / "lean-inspector/report-candidates"
        for path in report_paths(candidate):
            self.assertEqual((area / path.name).read_bytes(), (self.producer / PROJECT_BUILD / path).read_bytes())
        self.assertFalse((area / (exact + ".zip")).exists())

    def test_indexed_reports_keep_mixed_and_candidate_readers_separate(self):
        name = "Demo.Root"
        targets = {name: dict(key="old", shard="Demo", report_inputs=[])}
        row = dict(members=[name])
        index = dict(schema=reader.SCHEMA, shards={"Demo": row}, targets=targets)
        args = self.root, self.modules, self.targets, index, {name}, Mock(), self.destination
        with (patch.dict(os.environ, TRURETURING_REPORT_INDEX="pin", TRURETURING_REPORT_SHARD="pin"),
              patch.object(reader, "_archive_checks") as check, patch.object(reader.transport, "restore_artifacts") as legacy,
              patch.object(reader, "restore_shard", return_value={name}) as unpack):
            reader.restore_artifacts(*args, "compiler")
            legacy.assert_called_once_with(*args, "compiler")
            check.assert_not_called()
            check.return_value.return_value = [[["Demo", [name]]], [], {}]
            self.assertEqual(reader.restore_artifacts(*args, "report"), {name})
            self.assertNotIn("report_candidates", unpack.call_args.kwargs)
            index["kind"] = row["artifact_kind"] = "report"
            check.return_value.return_value = [[["Demo", [name]]], [name], {name: "report-key-mismatch"}]
            self.assertEqual(reader.restore_artifacts(*args, "report", report_candidates=True), set())
            self.assertEqual(unpack.call_args.kwargs["report_candidates"], {name})
            self.assertTrue(unpack.call_args.kwargs["projection_receipts"])

    def test_standalone_source_rejects_a_linked_root_before_reading(self):
        link = self.root / "checkout"
        link.symlink_to(self.producer, target_is_directory=True)
        name = "Demo.Root"
        with (patch.object(reader, "_standalone_facts_reader") as resolve,
              self.assertRaisesRegex(ValueError, "unsafe report source")):
            reader._verify_report_source(link, self.root / "report.zip", name, self.modules[name])
        resolve.assert_not_called()

    def test_source_reader_must_confirm_the_current_obligation_before_hashing(self):
        name = "Demo.Root"
        source = self.modules[name].source
        utility = dict(resultModule=name, modulePath=source.as_posix(), claimGid="claim", resultGid="result",
                       claimSourcePath="Demo/Dependency.lean", claimSourceSha256="sha256:" + "a" * 64)
        module = Module("trureturing", source, Path("."), report=True, report_utility=utility)
        stage = self.producer / PROJECT_BUILD
        request = [str(self.root), str(stage / report_paths(name)[0]), name, source.as_posix(), utility]
        args = ("trace", self.root, stage, {name: module}, self.destination, False, None)
        for pin in ("", "source"):
            trace = Mock(side_effect=[[{name: "0" * 16}, [], []]] * 4 + [[]])
            verify = Mock(side_effect=[False, 1, OSError("read failed"), True])
            readers = {"trace": trace, pin or "facts": verify}
            with (self.subTest(pin=pin),
                  patch.dict(os.environ, TRURETURING_REPORT_SOURCE=pin, TRURETURING_REPORT_HASH_STREAM="trace",
                             TRURETURING_REPORT_FINGERPRINT="inputs"),
                  patch.object(reader, "_standalone_facts_reader", return_value="facts") as resolve,
                  patch.object(reader, "_archive_checks", readers.__getitem__)):
                for error in (ValueError, ValueError, OSError):
                    with self.assertRaises(error):
                        reader._report_traces(*args)
                self.assertEqual(reader._report_traces(*args), [])
                self.assertEqual(resolve.call_count, 0 if pin else 4)
            self.assertEqual([call.args for call in verify.call_args_list], [("report-source", request)] * 4)
            self.assertEqual([call.args[0] for call in trace.call_args_list],
                             ["report-traces"] * 4 + ["report-hash-stream"])

    def test_invalid_owner_plan_stops_before_lookup(self):
        name = "Demo.Root"
        current = {name: self.targets[name]["key"]}
        groups = {"Demo": dict(members=current), "Other": dict(members=current)}
        layout = dict(schema=reader.PROGRESS_SCHEMA, layout_kind="compiler-owners", source=self.source,
                      mathlib=self.mathlib, mathlib_version="v1", groups=groups)
        remote = Mock()
        with (patch.dict(os.environ, TRURETURING_REPORT_OWNERS="pin"),
              patch.object(reader, "_standalone_facts_reader") as standalone,
              patch.object(reader, "_archive_checks") as checks):
            checks.return_value.return_value = None
            with self.assertRaisesRegex(ValueError, "invalid canonical report member inputs"):
                reader.restore_owner_reports(self.root, remote, self.version, layout, self.source,
                                             self.mathlib, self.modules, self.targets, {name}, set())
            checks.assert_called_once_with("pin")
            standalone.assert_not_called()
            checks.return_value.assert_called_once_with("report-owners", [self.mathlib, "v1", groups, current])
            self.assertFalse(remote.mock_calls)

    def facts_profile(self):
        self.facts_stub.stop()
        helpers = self.root / "report-workflow"
        profile = helpers / "Meta/report-publisher-facts"
        profile.mkdir(parents=True)
        tool = "trureturing-compiled-judge-runtime"
        runtime = str(self.root / "facts" / tool)
        reader._standalone_facts_reader.cache_clear()
        self.addCleanup(reader._standalone_facts_reader.cache_clear)
        self.enterContext(patch.dict(os.environ, GITHUB_WORKSPACE=str(self.root), PATH=str(self.root / "seed")))
        self.enterContext(patch("report_backlog.__file__", str(helpers / ".github/scripts/report_backlog.py")))
        return profile, tool, runtime

    def test_standalone_facts_reader_requires_the_protected_profile(self):
        profile, tool, runtime = self.facts_profile()
        with patch.object(subprocess, "check_output", side_effect=[tool, runtime + "\n"]) as resolve:
            with self.assertRaises(FileNotFoundError):
                reader._standalone_facts_reader()
            resolve.assert_not_called()
            (profile / "mise.toml").write_text(f'[tools."http:{tool}"]\nversion = "1.2.3"\n')
            with self.assertRaisesRegex(ValueError, "absolute"):
                reader._standalone_facts_reader()
            self.assertEqual(reader._standalone_facts_reader(), runtime)
            command, = resolve.call_args.args
            self.assertEqual(command[command.index("-C") + 1], profile)
            self.assertEqual(command[-4:], ["which", tool, "--tool", f"http:{tool}@1.2.3"])

    def test_empty_mirrors_need_no_reader(self):
        with (patch.object(reader, "_standalone_facts_reader") as resolve,
              patch.object(reader, "_archive_checks") as checks):
            for runtime in ("", "/legacy"):
                with patch.dict(os.environ, TRURETURING_REPORT_ARCHIVE=runtime):
                    self.assertEqual(reader._report_addresses([]), {})
            resolve.assert_not_called()
            checks.assert_not_called()

    def test_report_group_and_ordered_metadata_reach_both_address_readers(self):
        asset = "physical.tar.gz"
        part = self.version + "-part-2"
        sha = "a" * 64
        plan = dict(version=self.version, shards={"group": dict(asset=asset)})
        remote = Mock()
        remote.api.side_effect = self.api
        remote.candidates.return_value = [
            (self.version, {asset: dict(state="uploaded", size=2**64, digest="sha256:" + sha)}),
            (part, {asset: dict(state="uploaded", size=75, digest="sha256:" + sha)}),
        ]
        selected = {"group": [part, 75, sha]}
        for runtime, operation, reply in (("/legacy", "candidates", selected),
                                          ("", "report-mirrors", [selected, []])):
            with (self.subTest(operation=operation), patch.dict(os.environ, TRURETURING_REPORT_ARCHIVE=runtime),
                  patch.object(reader, "_standalone_facts_reader", return_value="/facts") as resolve,
                  patch.object(reader, "_archive_checks") as checks):
                checks.return_value.return_value = reply
                self.assertEqual(reader.report_candidates(remote, plan),
                                 {"group": dict(asset=asset, version=part, bytes=75, sha256=sha)})
                self.assertEqual(resolve.call_count, 0 if runtime else 1)
                checks.assert_called_once_with(runtime or "/facts")
                checks.return_value.assert_called_once_with(operation, [
                    ("group", self.version, "uploaded", 2**64, "sha256:" + sha),
                    ("group", part, "uploaded", 75, "sha256:" + sha),
                ])

    def test_owner_mirrors_use_the_pinned_address_reader_before_downloading(self):
        name = "Demo.Root"
        current = {name: self.targets[name]["key"]}
        asset = "selected-by-reader.tar.gz-report"
        layout = dict(schema=reader.PROGRESS_SCHEMA, layout_kind="compiler-owners", source=self.source,
                      mathlib=self.mathlib, mathlib_version="v1.2.3",
                      groups={"Demo": dict(members=current)})
        part = self.version + "-part-2"
        row = dict(state="uploaded", size=100, digest="sha256:" + "a" * 64)
        remote = Mock()
        remote.candidates.return_value = [(self.version, {asset: row}), (part, {asset: dict(row, size=101)})]
        args = (self.root, remote, self.version, layout, self.source, self.mathlib,
                self.modules, self.targets, {name}, set())
        owners = Mock(return_value=[current, [name], [asset]])
        addresses = Mock(return_value={})
        with (patch.dict(os.environ, TRURETURING_REPORT_ARCHIVE="pin", TRURETURING_REPORT_OWNERS=""),
              patch.object(reader, "_standalone_facts_reader", return_value="facts"),
              patch.object(reader, "_archive_checks", {"facts": owners, "pin": addresses}.__getitem__),
              patch.object(reader, "check_tag") as check):
            reader.restore_owner_reports(*args)
            owners.assert_called_once_with("report-owners", [self.mathlib, "v1.2.3", layout["groups"], current])
            addresses.assert_called_once_with("candidates", [
                (asset, self.version, "uploaded", 100, row["digest"]),
                (asset, part, "uploaded", 101, row["digest"]),
            ])
            remote.download.assert_not_called()
            check.side_effect = [None, ValueError("wrong part source")]
            with self.assertRaisesRegex(ValueError, "wrong part source"):
                reader.restore_owner_reports(*args)
            remote.download.assert_not_called()

    def test_pinned_member_reader_rejects_bad_reads_before_the_archive_check_and_recovers(self):
        name = "Demo.Unrelated"
        tag, old = self.stage_group("Demo", [name])
        row = self.layout["groups"]["Demo"]
        asset = "v1.2.3-Demo.tar.gz-report"
        address = self.upload_fixture(tag, asset, self.payloads[tag, old])
        layout = dict(self.layout, layout_kind="compiler-owners", mathlib_version="v1.2.3",
                      groups={"Demo": {"members": row["members"]}})
        restored = set()
        args = (self.root, reader.Remote(self.root, kind="report"), tag, layout, self.source, self.mathlib,
                self.modules, self.targets, {name}, restored)
        owners = Mock(return_value=[row["members"], [name], [asset]])
        members = Mock(side_effect=[None, ["Outside"], PermissionError("unreadable manifest"), [name]])
        archive = Mock(side_effect=[{asset: address}] * 4 + [True])
        fingerprint = Mock(return_value=row["fingerprint"])
        readers = {"owners": owners, "conflicts": members, "archive": archive, "inputs": fingerprint}
        with (patch.dict(os.environ, TRURETURING_REPORT_OWNERS="owners", TRURETURING_REPORT_CONFLICTS="conflicts",
                         TRURETURING_REPORT_ARCHIVE="archive", TRURETURING_REPORT_FINGERPRINT="inputs"),
              patch.object(reader, "_standalone_facts_reader") as resolve,
              patch.object(reader, "_archive_checks", readers.__getitem__), patch.object(reader, "warn") as warn):
            for _ in range(3):
                reader.restore_owner_reports(*args)
                self.assertFalse(restored)
                self.assert_present(set())
            reader.restore_owner_reports(*args)
            resolve.assert_not_called()
        self.assertEqual([call.args[0] for call in warn.call_args_list], [asset] * 3)
        self.assertEqual([call.args[0] for call in members.call_args_list], ["report-members"] * 4)
        fingerprint.assert_called_once_with("report-fingerprint", [self.mathlib, [(name, self.targets[name]["key"])]])
        self.assertEqual([call.args[0] for call in archive.call_args_list], ["candidates"] * 4 + ["fingerprint"])
        path = members.call_args.args[1]
        self.assertTrue(Path(path).is_absolute())
        archive.assert_called_with("fingerprint", [path, row["fingerprint"]])
        self.assertEqual(restored, {name})
        self.assert_present({name})

    def check_owner_restore(self, name, asset, members, current, *, changed=()):
        tag, old = self.stage_group("Demo", list(members), changed=changed, overflow=True)
        row = self.layout["groups"]["Demo"]
        groups = {"Demo": dict(members=row["members"])}
        address = self.upload_fixture(tag, asset, self.payloads[tag, old])
        self.upload_fixture(self.version, reader.OWNER_LAYOUT, json.dumps(dict(
            schema=reader.PROGRESS_SCHEMA, layout_kind="compiler-owners", source=self.source,
            mathlib=self.mathlib, mathlib_version="v1.2.3", groups=groups
        )).encode())
        profile, tool, runtime = self.facts_profile()
        (profile / "mise.toml").write_text(f'[tools."http:{tool}"]\nversion = "1.2.3"\n')
        self.addCleanup(reader._archive_checks.cache_clear)
        self.enterContext(patch("report_backlog.atexit")).register.side_effect = self.addCleanup
        request = ["report-owners", [self.mathlib, "v1.2.3", {"Demo": {"members": members}}, current]]
        reply = [members, [name], ["v1.2.3-Demo.tar.gz-report", asset]]
        mirrors = ["report-mirrors", [[asset, tag, "uploaded", address[1], "sha256:" + address[2]]]]
        requests = [request, mirrors]
        child = self.expect_reader([runtime, "report-archive-checks"], requests,
                                   [reply, [{asset: address}, []], sorted(members), row["fingerprint"], True])
        self.addCleanup(child.wait.assert_called_once_with)
        self.addCleanup(child.stdin.close.assert_called_once_with)
        with (patch.object(subprocess, "check_output", return_value=runtime + "\n") as resolve,
              patch.object(reader, "install_report_archive", side_effect=reader.install_report_archive) as install):
            result = reader.restore(self.root, [name])
        env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
                   MISE_CEILING_PATHS=str(profile.parent), MISE_TRUSTED_CONFIG_PATHS=str(profile))
        resolve.assert_called_once_with(["mise", "-q", "-C", profile, "exec", "http:" + tool, "--",
                                         "mise", "-q", "which", tool, "--tool", f"http:{tool}@1.2.3"],
                                        env=env, text=True)
        self.assertIn((tag, asset, None), self.downloads)
        self.assertNotIn((tag, old, None), self.downloads)
        install.assert_called_once()
        path = str(install.call_args.args[1].absolute())
        requests.extend([["report-members", path],
                         ["report-fingerprint", [self.mathlib, [[n, members[n]] for n in sorted(members)]]],
                         ["fingerprint", [path, row["fingerprint"]]]])
        self.assertEqual(install.call_args.args[2]["members"], sorted(members))
        self.assertEqual(install.call_args.args[6], row["fingerprint"])
        self.assertEqual(result["restored_module_names"], [name])
        self.assertEqual(result["versions"], [self.version])
        self.assert_present({name})

    def test_physical_split_report_restores_before_index_with_unchanged_member_keys(self):
        current = {n: self.targets[n]["key"] for n in ("Demo.Root", "Demo.Changed", "Demo.Dependency", "Demo.Utility")}
        members = {"Demo.Root": current["Demo.Root"], "Demo.Changed": digest(b"Demo.Changed")}
        self.check_owner_restore("Demo.Root", "v1.2.3-Demo.Root.tar.gz-report", members, current,
                                 changed=["Demo.Changed"])

    def test_commit_key_can_own_a_canonical_report_before_index(self):
        name = "Demo.Unrelated"
        current = {name: self.targets[name]["key"]}
        self.check_owner_restore(name, self.mathlib + "-Demo.tar.gz-report", current, current)

    def test_legacy_compiler_key_can_own_a_canonical_report_before_index(self):
        name = "Demo.Unrelated"
        current = {name: self.targets[name]["key"]}
        self.check_owner_restore(name, self.mathlib + "-Demo-report", current, current)

    def test_mixed_scoped_hits_with_no_complete_report_release(self):
        self.base = None
        mixed = self.stage_group("mixed", ["Demo.Dependency", "Demo.Changed", "Demo.Unrelated"],
                                 changed=["Demo.Changed"], overflow=True, hits=["Demo.Dependency"])
        utilities = self.stage_group("utility", ["Demo.Utility"])
        self.stage_group("pending", ["Demo.Root"], uploaded=False)
        self.stage_group("local", ["Demo.Local"], hits=[])
        self.write_report(self.root, "Demo.Local")
        self.expect_mirrors("mixed", "utility")
        self.assertEqual(self.restore("Demo.Root", "Demo.Local"),
                         dict(requested=5, already_present=1, restored=2, missed=2, versions=[self.version], actions_cache_restored=0, release_restored=2,
                              restored_module_names=["Demo.Dependency", "Demo.Utility"]))
        self.assertEqual(self.scoped_roots, [{"Demo.Root", "Demo.Local", "Demo.Utility"}])
        self.assert_present({"Demo.Dependency", "Demo.Utility", "Demo.Local"})
        self.assertCountEqual(self.downloads, [(self.version, reader.LAYOUT, None),
                                              (*mixed, None), (*utilities, None)])

    def write_projection_receipt(self, name):
        proof = dict(algorithm="stratalint-judge-input-types-v2", module=name, compiler_inputs="1" * 16,
                     projection=dict(schema="stratalint-judge-input-projection-v1", module=name, inputs=[]))
        judge = self.producer / PROJECT_BUILD / "lean-inspector/judge-inputs"
        judge.mkdir(parents=True)
        (judge / (name + ".json.classification.json")).write_text(json.dumps(proof))
        return proof

    def test_standalone_catalog_preserves_receipts_above_the_reader_size_limit(self):
        import report_progress_units as units
        name, key = "Demo.Root", "1" * 64
        row = dict(members=[name], compiler_receipt=["2" * 64, "3" * 64, 2**64], fingerprint="4" * 64,
                   id="3ca0f0a851bd5e4eeb68684ad4dd58be039daf5ebafc304db3000c8d34068366")
        with patch.object(reader, "report_fingerprint", return_value=row["fingerprint"]) as fingerprint:
            units.validate_unit(key, row, self.mathlib, self.targets)
            fingerprint.assert_called_once_with(self.mathlib, self.targets, [name])
            enriched = dict(row, facts={name: "5" * 64},
                            id="4107541666f70db8686de343a5fbaee948d70f25697f00cbe37587311a882ba1")
            units.validate_unit(key, enriched, self.mathlib, self.targets)
            with self.assertRaisesRegex(ValueError, "invalid compiler receipt"):
                units.validate_unit(key, dict(enriched, id=row["id"]), self.mathlib, self.targets)

    def expect_discovery(self, *exchanges, runtime="facts"):
        pending = list(exchanges)

        def discover(command, *, input):
            self.assertEqual(command, [runtime, "report-discover-units"])
            self.assertTrue(pending, command)
            request, reply = pending.pop(0)
            data = json.loads(input)
            self.assertEqual(data, request)
            self.assertEqual(input, json.dumps(data, separators=(",", ":")).encode())
            return json.dumps(reply).encode()

        self.enterContext(patch.object(subprocess, "check_output", side_effect=discover))
        self.addCleanup(self.assertFalse, pending)

    def test_unit_write_catalog_and_standard_consumer_read_back(self):
        import report_progress_units as units
        names = {"Demo.Unrelated", "Demo.Local"}
        for name in names:
            self.write_report(self.producer, name)
        key = digest(b"compiler unit")
        row = dict(id=digest(b"unit"), members=sorted(names), fingerprint=digest(b"reports"),
                   compiler_receipt=[digest(b"compiler input"), digest(b"compiler archive"), 123])
        self.unit_rows = {key: row}
        self.unit_writes = Mock(side_effect=[[], [[0]]])
        plan = {key: row}
        fallback = "Demo.Changed"
        tag, asset = self.stage_group("singleton", [fallback])
        facet_key = self.targets[fallback]["key"]
        cache, operations = {facet_key: self.payloads[tag, asset]}, []
        keys = {n: self.targets[n]["key"] for n in names}
        catalog = dict(schema=units.CATALOG_SCHEMA, source=self.source, mathlib=self.mathlib, units=plan, keys=keys)

        def merge(command, *, input):
            self.assertEqual(command, ["facts", "report-merge-catalog"])
            operations.append(command[1])
            self.assertEqual(json.loads(input), [self.source, self.mathlib, [[key, row]],
                                                {n: [k, False] for n, k in keys.items()}, None, [row["id"]], {}, {}, []])
            return json.dumps(catalog).encode()

        def bridge(command, **options):
            self.assertEqual(command[0], "node")
            self.assertIn(command[1], ("bridge", "bridge.mjs"))
            _, _, operation, request, output = command
            operations.append(operation)
            inputs = json.loads(Path(request).read_text())
            if operation.startswith("put-"):
                entry, = inputs
                data = Path(entry["path"]).read_bytes()
                self.assertEqual((digest(data), len(data)), (entry["sha256"], entry["bytes"]))
                cache[entry["id"]] = data
                Path(output).write_text(json.dumps([entry["id"]]))
                return
            hits = {}
            for identity in inputs:
                if identity in cache:
                    data = cache[identity]
                    (Path(output) / (identity + ".tar.gz")).write_bytes(data)
                    hits[identity] = dict(bytes=len(data), sha256=digest(data), source=self.source)
            (Path(output) / "hits.json").write_text(json.dumps(hits))
            if operation == "get":
                # Only completed, hashed blobs enter hits.json before an interrupted read.
                (Path(output) / "unfinished").write_bytes(b"partial retry")
                raise subprocess.CalledProcessError(-6, command)
        with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge.mjs"),
              patch.object(subprocess, "run", side_effect=bridge)):
            self.assertEqual(units.save_units(self.producer, "bridge", self.source, self.modules, plan,
                                              {"Demo.Local"}), set())
            self.assertEqual(operations, [])
            self.assertEqual(units.save_units(self.producer, "bridge", self.source, self.modules, plan, names), {key})
            for call, available in zip(self.unit_writes.call_args_list, ({"Demo.Local"}, names), strict=True):
                rows, present, prepared = call.args[0]
                self.assertEqual(rows, [[sorted(names), []]])
                self.assertCountEqual(present, available)
                self.assertEqual(prepared, [])
            with patch.object(subprocess, "check_output", side_effect=merge):
                self.assertTrue(units.publish_catalog(self.producer, "bridge", self.source, self.mathlib, plan, self.targets,
                                                      present={row["id"]}, fact_keys={}, planned=plan))
            self.assertEqual(operations, ["put-unit", "get-catalog-base", "report-merge-catalog", "put-catalog"])
            groups = [[[key, row["id"], sorted(names)]]]
            self.expect_discovery(
                ([False, sorted(names | {fallback}), keys, keys, groups, None],
                 dict(matches=sorted(names), rows=[[0, 0, key]])),
                ([False, ["Demo.Unrelated"], keys, {**keys, "Demo.Local": digest(b"changed")}, groups, None],
                 dict(matches=["Demo.Unrelated"], rows=[[0, 0, None]])),
            )
            with redirect_stdout(io.StringIO()) as out, redirect_stderr(io.StringIO()):
                result = reader.restore(self.root, sorted(names | {fallback}), actions_only=True)
            self.assertEqual(set(result["actions_cache_module_names"]), names | {fallback})
            self.assertEqual(operations[4:], ["get-catalog", "get-unit", "get"])
            catalog_key = units.digest([units.CATALOG_SCHEMA, self.mathlib])
            self.assertEqual(json.loads(cache[catalog_key]), catalog)
            byte_prefix = "Report cache verified bytes "
            catalog_prefix = "Report selected protected catalog "
            logs = out.getvalue().splitlines()
            totals = [json.loads(line.removeprefix(byte_prefix)) for line in logs if line.startswith(byte_prefix)]
            self.assertEqual(totals, [dict(family=family, blobs=1, bytes=len(cache[identity]))
                                      for family, identity in [("catalog", catalog_key), ("unit", row["id"]),
                                                               ("legacy-facet", facet_key)]])
            selected = [json.loads(line.removeprefix(catalog_prefix)) for line in logs if line.startswith(catalog_prefix)]
            self.assertEqual(selected, [dict(source=self.source, key_sha256=catalog_key,
                                             content_sha256=digest(cache[catalog_key]))])
            self.assertEqual(self.requests, [])
            self.assert_present(names | {fallback})
            changed = {**self.targets, "Demo.Local": {"key": digest(b"changed")}}
            self.assertEqual(units.discover_units(self.root, "bridge", self.mathlib, {"Demo.Unrelated"}, changed),
                             ({}, {"Demo.Unrelated"}))
            del cache[row["id"]]
            self.assertEqual(units.restore_units(self.root, "bridge", plan, self.modules, names), set())

    def test_discovery_validates_a_stale_unit_after_sibling_checkout(self):
        import report_progress_units as units
        name, sibling = "Demo.Root", "Demo.Local"
        key = digest(b"compiler")
        row = dict(id=digest(b"unit"), members=[sibling, name], fingerprint=digest(b"reports"),
                   compiler_receipt=[key, digest(b"archive"), 42])
        self.unit_rows = {key: row}
        keys = {n: self.targets[n]["key"] for n in row["members"]}
        catalog = dict(source=self.source, keys=keys, units={key: dict(row, fingerprint=digest(b"bad"))})
        request = [False, [name], keys, {name: keys[name]}, [[[key, row["id"], [sibling, name]]]]]
        changed = digest(b"changed")
        runtime = "/protected/publisher"
        self.expect_discovery(
            ([*request, None], dict(missing=[sibling])),
            ([*request, {sibling: changed}], dict(matches=[name], rows=[[0, 0, None]])),
            runtime=runtime,
        )
        more = {sibling: {"key": changed}, "Demo.Utility": self.targets["Demo.Utility"]}
        check = Mock(wraps=self.check_archive)
        with (patch.dict(os.environ, TRURETURING_REPORT_UNIT_ROW=runtime),
              patch.object(reader, "_standalone_facts_reader", side_effect=AssertionError),
              patch.object(reader, "_archive_checks", {runtime: check}.__getitem__),
              patch.object(units, "read_catalog", return_value=catalog),
              patch.object(units, "checkout_targets", return_value=({}, more)) as checkout,
              self.assertRaisesRegex(ValueError, "invalid compiler receipt")):
            units.discover_units(self.root, "bridge", self.mathlib, {name}, {name: self.targets[name]})
        checkout.assert_called_once_with(self.root, kind="report", requested=[sibling], restore_only=True,
                                         scope_roots={sibling})
        check.assert_called_once()

    def test_sparse_catalog_projects_whole_plans_and_keeps_source_pinned_reads_native(self):
        import report_progress_units as units
        names = ["Demo.Root", "Demo.Local", "Demo.Utility", "Demo.Unrelated", "Demo.Dependency"]
        root, local, utility, unrelated, dependency = names
        for n in names:
            self.targets[n]["report_inputs"] = [n]
        self.unit_rows = {}
        def unit(label, members, facts=None):
            key = digest(label.encode())
            row = dict(id=digest(("unit " + label).encode()), members=sorted(members),
                       compiler_receipt=[key, digest(b"compiler receipt"), 42], fingerprint=key)
            if facts:
                row["facts"] = facts
            self.unit_rows[key] = row
            return key, row
        fact = digest(b"facts")
        overlap_key, overlap_row = unit("overlap", [root, local], {root: fact})
        absent_key, absent_row = unit("absent", [utility])
        old_key, old_row = unit("changed sibling", [dependency, unrelated], {"Demo.Extra": fact})
        fresh_key, fresh_row = unit("new root", [root])
        extra_key, extra_row = unit("native only", ["Demo.New"])
        fresh = dict(sorted([(fresh_key, fresh_row), (extra_key, extra_row)], reverse=True))
        native_pairs = [[key, row] for key, row in fresh.items()]
        older = {overlap_key: overlap_row, absent_key: absent_row}
        keys = {n: self.targets[n]["key"] for n in names}
        previous = dict(source=self.base, units=older, keys={**keys, "Retired": digest(b"old")},
                        inherited=[[self.dev, {old_key: old_row}]])
        changed = {**self.targets, root: dict(self.targets[root], report_inputs=[]),
                   "Demo.New": {"key": digest(b"native"), "report_inputs": ["Demo.New"]},
                   unrelated: {"key": digest(b"new input")}, "Internal": {}}
        present = dict.fromkeys([overlap_row["id"], old_row["id"], fresh_row["id"]], "protected address")
        plans = {overlap_key: {"members": [root, "Internal", local]}, **fresh,
                 digest(b"unused"): {"members": ["Demo.Changed"]}}
        overlap = {overlap_key: overlap_row}
        reply = dict(schema=units.CATALOG_SCHEMA, source=self.source, mathlib=self.mathlib, units=fresh,
                     keys={root: keys[root], local: keys[local], "Demo.New": digest(b"native")},
                     inherited=[[self.base, overlap]])
        with (patch.dict(os.environ, TRURETURING_REPORT_UNIT_ROW="/protected/publisher"),
              patch.object(reader, "_standalone_facts_reader", side_effect=AssertionError),
              patch.object(subprocess, "check_output", return_value=json.dumps(reply).encode()) as merge):
            carried = units.merge_catalog(self.source, self.mathlib, fresh, changed, previous, present,
                                          {root: fact, "Demo.Extra": fact, "Demo.Changed": digest(b"unused")}, plans)
        self.assertEqual(carried, reply)
        self.assertEqual(list(carried["units"]), list(fresh))
        data = merge.call_args.kwargs["input"]
        request = json.loads(data)
        merge.assert_called_once_with(["/protected/publisher", "report-merge-catalog"],
                                      input=json.dumps(request, separators=(",", ":")).encode())
        self.assertIsInstance(request[5], list)
        self.assertCountEqual(request[5], present)
        self.assertEqual(request, [
            self.source, self.mathlib, native_pairs,
            {**{n: [keys[n], True] for n in (root, local, utility, dependency)},
             "Demo.New": [digest(b"native"), True], unrelated: [digest(b"new input"), False], "Internal": [None, False]},
            [previous["keys"], [[self.base, [[overlap_key, overlap_row], [absent_key, absent_row]]],
                                [self.dev, [[old_key, old_row]]]]],
            request[5], {root: fact, "Demo.Extra": fact}, {overlap_key: [root, "Internal", local]}, [],
        ])
        recorded = reply["keys"]
        native = [[extra_key, extra_row["id"], ["Demo.New"]], [fresh_key, fresh_row["id"], [root]]]
        inherited = [[overlap_key, overlap_row["id"], [local, root]]]
        pinned_reply = dict(matches=[root], rows=[[0, 1, fresh_key]])
        self.expect_discovery(
            ([False, sorted(names), recorded, recorded, [native, inherited], None],
             dict(matches=[local, root], rows=[[0, 1, fresh_key], [1, 0, overlap_key]])),
            ([True, sorted(names), recorded, recorded, [native], None], pinned_reply),
            ([True, [local, root], recorded, recorded, [native], None], pinned_reply),
        )
        general = units.digest([units.CATALOG_SCHEMA, self.mathlib])
        fixed = units.digest([units.CATALOG_SCHEMA, self.mathlib, self.source])
        reads = [(general, None, carried)]

        def bridge(command, *, cwd, timeout, check):
            self.assertTrue(reads, command)
            identity, source, catalog = reads.pop(0)
            directory = Path(command[4])
            request = directory / "requested.json"
            expected = ["node", "bridge", "get-catalog", str(request), str(directory)]
            self.assertEqual(command, expected if source is None else [*expected, source])
            self.assertEqual((cwd, timeout, check), (self.root, 120, True))
            self.assertEqual(json.loads(request.read_bytes()), [identity])
            hits = {}
            if catalog is not None:
                data = json.dumps(catalog).encode()
                (directory / (identity + ".tar.gz")).write_bytes(data)
                hits[identity] = dict(source=catalog["source"], bytes=len(data), sha256=digest(data))
            (directory / "hits.json").write_text(json.dumps(hits))

        with patch.object(subprocess, "run", side_effect=bridge), redirect_stdout(io.StringIO()):
            all_rows, matched = units.discover_units(self.root, "bridge", self.mathlib, set(names), changed)
            self.assertEqual(all_rows, {fresh_key: fresh_row, **overlap})
            self.assertEqual(matched, {root, local})
            self.assertFalse(reads)
            miss = (fixed, self.source, None)
            for rejected in ([(fixed, self.source, dict(carried, mathlib=self.base))],
                             [miss, (general, self.source, dict(carried, source=self.dev))]):
                reads.extend(rejected)
                with (patch.object(subprocess, "check_output", side_effect=AssertionError),
                      self.assertRaisesRegex(ValueError, "differs from its protected source")):
                    units.discover_units(self.root, "bridge", self.mathlib, set(names), changed, source=self.source)
                self.assertFalse(reads)
            reads.extend([miss, (general, self.source, carried)])
            self.assertEqual(units.discover_units(self.root, "bridge", self.mathlib, set(names), changed,
                                                  source=self.source), ({fresh_key: fresh_row}, {root}))
            self.assertFalse(reads)
            # A pinned plan can still restore its exact native unit from older protected bytes.
            reads.append((fixed, self.source, carried))
            pinned, matched = units.discover_units(self.root, "bridge", self.mathlib, {root, local}, changed,
                                                   source=self.source)
            self.assertFalse(reads)
            latest = fresh_row["id"]
            old_blob = dict(source=self.base, sha256=digest(b"archive"), bytes=42)
            with (patch.object(units, "read_entries", return_value={latest: old_blob}) as blobs,
                  patch.object(reader, "install_report_archive", side_effect=lambda *args, **kw: args[3])):
                self.assertEqual(units.restore_units(self.root, "bridge", pinned, self.modules, matched), {root})
                self.assertEqual(blobs.call_args.args[3], [latest])
                self.assertNotIn(local, matched)

    def test_overlapping_unit_reads_use_primary_then_only_missing_and_match_current_facts(self):
        import report_progress_units as units
        root, other = "Demo.Root", "Demo.Local"
        key, older = digest(b"primary"), digest(b"older")
        fact = digest(b"fact")
        rows = {"primary": dict(id=key, members=[root], fingerprint=key, facts={root: digest(b"former fact")}),
                "older": dict(id=older, members=[root, other], fingerprint=older, facts={root: fact})}
        receipt = dict(source=self.base, sha256=digest(b"archive"), bytes=1)
        def restore(names, available, **options):
            requests = []
            def fetch(_, __, op, inputs, directory, source=None):
                requests.append(inputs)
                return {i: receipt for i in inputs if i in available}
            def install(_, path, row, selected, *args, **kwargs):
                return selected
            with (patch.object(units, "read_entries", side_effect=fetch),
                  patch.object(reader, "install_report_archive", side_effect=install)):
                restored = units.restore_units(self.root, "bridge", rows, self.modules, names, **options)
            return requests, restored
        self.assertEqual(restore({root}, {key, older}), ([[key]], {root}))
        self.assertEqual(restore({root}, {older}), ([[key], [older]], {root}))
        self.assertEqual(restore({root, other}, {older}), ([sorted([key, older])], {root, other}))
        self.assertEqual(restore({root}, {key, older}, fact_keys={root: fact}), ([[older]], {root}))

    def test_producer_baseline_is_read_once_and_only_acknowledged_updates_are_reused(self):
        import report_progress_units as units
        key = digest(b"current")
        row = dict(id=digest(b"unit"), members=["Demo.Root"], compiler_receipt=[key, key, 1], fingerprint=key)
        options = dict(present={row["id"]}, fact_keys={}, planned={key: row}, state={})
        args = self.root, "bridge", self.source, self.mathlib, {key: row}, self.targets
        keys = {"Demo.Root": self.targets["Demo.Root"]["key"]}
        catalog = dict(schema=units.CATALOG_SCHEMA, source=self.source, mathlib=self.mathlib, units={key: row}, keys=keys)
        command = ["facts", "report-merge-catalog"]
        reply = json.dumps(catalog).encode()
        with (patch.object(units, "read_catalog", side_effect=[OSError("unreadable"), None]) as read,
              patch.object(subprocess, "check_output", side_effect=[
                  subprocess.CalledProcessError(1, command), reply, reply, reply]) as merge,
              patch.object(units, "write_entry", side_effect=[False, True]) as put):
            with self.assertRaises(OSError):
                units.publish_catalog(*args, **options)
            merge.assert_not_called()
            with self.assertRaises(subprocess.CalledProcessError):
                units.publish_catalog(*args, **options)
            put.assert_not_called()
            self.assertEqual(options["state"], {"catalog": None})
            self.assertFalse(units.publish_catalog(*args, **options))
            self.assertEqual(options["state"], {"catalog": None})
            self.assertTrue(units.publish_catalog(*args, **options))
            self.assertEqual(options["state"], {"catalog": catalog})
            self.assertTrue(units.publish_catalog(*args, **options))
            self.assertEqual(put.call_count, 2)
            self.assertEqual(read.call_count, 2)
            prior = [keys, [[self.source, [[key, row]]]]]
            for call, baseline in zip(merge.call_args_list, (None, None, None, prior), strict=True):
                self.assertEqual(call.args, (command,))
                self.assertEqual(json.loads(call.kwargs["input"])[4], baseline)

    def test_direct_module_hit_uses_no_release_or_history_lookups(self):
        name = "Demo.Unrelated"
        key = self.targets[name]["key"]
        proof = self.write_projection_receipt(name)
        tag, asset = self.stage_group("direct", [name])
        payload = self.payloads[tag, asset]

        def run(command, **kwargs):
            self.assertEqual(command[:2], ["node", "bridge.mjs"])
            _, bridge, operation, request, destination = command
            if operation == "get-catalog":
                (Path(destination) / "hits.json").write_text("{}")
                return
            self.assertEqual((bridge, operation), ("bridge.mjs", "get"))
            self.assertEqual(json.loads(Path(request).read_text()), [key])
            directory = Path(destination)
            (directory / (key + ".tar.gz")).write_bytes(payload)
            metadata = {key: dict(sha256=digest(payload), bytes=len(payload), source=self.source)}
            (directory / "hits.json").write_text(json.dumps(metadata))

        with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge.mjs"),
              patch.object(subprocess, "run", side_effect=run)):
            result = self.restore(name, with_published=True)
        self.assertEqual(result["actions_cache_module_names"], [name])
        self.assertEqual((result["actions_cache_restored"], result["release_restored"], result["missed"]), (1, 0, 0))
        self.assertEqual(self.requests, [])
        self.history.assert_not_called()
        self.assert_present({name})
        receipt = self.destination / "lean-inspector/report-candidates" / (name + ".classification.json")
        if reader.HAS_PROJECTION_RECEIPTS:
            self.assertEqual(json.loads(receipt.read_bytes()), proof)
        else:
            self.assertFalse(receipt.exists())

    def test_pr_cache_only_passes_missing_reports_to_the_scoped_build(self):
        root, dependency = "Demo.Root", "Demo.Dependency"
        self.stage_group("available", [root, dependency])
        for received in ({dependency}, set(), TimeoutError("cache offline")):
            with self.subTest(received=received):
                with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge.mjs"),
                      patch("report_progress_units.discover_units", return_value=({}, set())),
                      patch.object(reader, "restore_actions", return_value=received,
                                   side_effect=received if isinstance(received, Exception) else None),
                      patch.object(reader, "promoted_reports") as promoted,
                      redirect_stderr(io.StringIO())):
                    result = reader.restore(self.root, [root], actions_only=True)
                promoted.assert_not_called()
                self.assertEqual(self.requests, [])
                self.assertEqual(result["release_restored"], 0)
                hits = 1 if received == {dependency} else 0
                self.assertEqual(result["actions_cache_restored"], hits)
                self.assertEqual(result["missed"], result["requested"] - hits)
                self.assertGreater(result["missed"], 0)

    def test_cache_unavailable_falls_back_to_a_verified_release(self):
        self.stage_group("release", ["Demo.Dependency"])
        self.expect_mirrors("release")
        with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge.mjs"),
              patch("report_progress_units.discover_units", return_value=({}, set())),
              patch.object(reader, "restore_actions", side_effect=TimeoutError)):
            result = self.restore("Demo.Root")
        self.assertEqual((result["actions_cache_restored"], result["release_restored"]), (0, 1))
        self.assertEqual(result["restored_module_names"], ["Demo.Dependency"])
        self.assert_present({"Demo.Dependency"})

    def test_only_cache_misses_enter_the_promoted_then_in_progress_readers(self):
        hit = "Demo.Dependency"
        promoted = "Demo.Utility"
        current = "Demo.Root"
        self.stage_group("active", [current])
        self.expect_mirrors("active")
        def published(root, mathlib, modules, targets, wanted, restored, *, report_candidates):
            self.assertTrue(report_candidates)
            self.assertEqual(wanted, {promoted, current, "Demo.Changed"})
            restored.add(promoted)
        with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge.mjs"),
              patch("report_progress_units.discover_units", return_value=({}, set())),
              patch.object(reader, "restore_actions", return_value={hit}),
              patch.object(reader, "promoted_reports", side_effect=published)):
            result = self.restore(current, with_published=True)
        self.assertEqual(result["restored_module_names"], sorted((promoted, hit, current)))
        self.assertEqual((result["actions_cache_restored"], result["release_restored"], result["missed"]), (1, 2, 1))

    def test_only_direct_promoted_restore_stages_key_mismatches(self):
        hit, changed = "Demo.Dependency", "Demo.Changed"
        names = [hit, changed]
        tag, asset = self.stage_group("Demo", names, changed=[changed])
        row = self.layout["groups"]["Demo"]
        compiler_key = "v1-Demo.tar.gz"
        promoted = dict(schema=reader.SCHEMA, kind="report", source=self.source, mathlib=self.mathlib,
                        compiler_version="compiler", targets={}, shards={})
        paired = dict(version="compiler", source=self.source, mathlib=self.mathlib, targets={},
                      shards={"Demo": dict(key=compiler_key, members=names)})
        for name in names:
            key = row["members"][name]
            promoted["targets"][name] = dict(key=key, compiler_input=key, shard="Demo")
            paired["targets"][name] = dict(key=key, shard="Demo")
        archive = self.root / asset
        promoted["shards"]["Demo"] = dict(members=sorted(names), artifact_kind="report",
            asset=compiler_key + "-report", key=compiler_key + "-report", bytes=archive.stat().st_size,
            sha256=digest(archive.read_bytes()), fingerprint=row["fingerprint"])
        releases = Mock()
        releases.latest.return_value = promoted
        releases.download.side_effect = lambda _, target: target.write_bytes(archive.read_bytes())
        compilers = Mock()
        compilers.published.return_value = paired
        compilers.latest.return_value = dict(kind="compiler")
        for driver in ("lake", "direct"):
            with (self.subTest(driver=driver), patch.dict(os.environ, STRATALINT_SCOPED_REPORT_DRIVER=driver),
                  patch.object(reader, "Remote", side_effect=lambda *_, kind=None:
                               releases if kind == "report" else compilers),
                  patch.object(reader, "protected_tip", return_value=self.dev),
                  patch.object(reader, "versions", return_value=[])):
                stats = reader.restore(self.root, names, with_published=True)
                self.assertEqual(stats["restored_module_names"], [hit])
                self.assertEqual((stats["restored"], stats["release_restored"], stats["missed"]), (1, 1, 1))
                self.assert_present({hit})
                staged = self.destination / "lean-inspector/report-candidates"
                for path in report_paths(changed):
                    self.assertEqual((staged / path.name).exists(), driver == "direct" and reader.HAS_REPORT_CANDIDATES)
                for path in report_paths(hit):
                    (self.destination / path).unlink()
        self.assertEqual(releases.download.call_count, 2)

    def test_early_report_receipt_is_only_installed_by_the_direct_consumer(self):
        name = "Demo.Unrelated"
        proof = self.write_projection_receipt(name)
        self.stage_group("one", [name])
        self.expect_mirrors("one")
        dest = self.destination / "lean-inspector/report-candidates" / (name + ".classification.json")
        for driver in ("lake", "direct"):
            with self.subTest(driver=driver), patch.dict(os.environ, STRATALINT_SCOPED_REPORT_DRIVER=driver):
                self.assertEqual(self.restore(name)["restored_module_names"], [name])
                if reader.HAS_PROJECTION_RECEIPTS and driver == "direct":
                    self.assertEqual(json.loads(dest.read_bytes()), proof)
                else:
                    self.assertFalse(dest.exists())
                for path in report_paths(name):
                    (self.destination / path).unlink()

    def test_compiler_step_keeps_pr_seed_and_reads_only_compiler_facets_even_from_a_combined_release(self):
        import lean_module_cache
        name = "Demo.Unrelated"
        self.targets[name]["report_inputs"] = [name]
        remote = Mock()
        index = dict(source=self.source, targets={name: {"key": "report", "compiler_input": "compiler",
                                                         "report_inputs": [name]}})
        for kind in (None, "compiler"):
            if kind:
                index["kind"] = kind
            remote.latest.return_value = index
            def install(root, modules, targets, source, names, service, path, facet, **opts):
                if facet == "compiler":
                    self.assertIs(service, remote)
                    self.assertEqual(names, {name})
                    self.assertEqual(source["targets"][name]["compiler_input"], "compiler")
                    opts["seeded"].add(name)
                elif source:
                    self.assertTrue(all("report_inputs" not in source["targets"][n] for n in names))
                return set()
            with (patch.object(reader, "Remote", return_value=remote),
                  patch.object(lean_module_cache, "checkout_targets", side_effect=self.checkout),
                  patch.object(lean_module_cache, "seed_environment_matches", return_value=True),
                  patch.object(lean_module_cache, "restore_artifacts", side_effect=install)):
                stats = reader.restore_compilers(self.root, [name], True)
            self.assertEqual(stats["compiler_seeded"], 1)
            self.assertEqual(stats["compiler_restored"], 0)
        self.assertIsNone(index["targets"][name].get("kind"))
        self.assertIn("report_inputs", index["targets"][name])

    def test_compiler_restore_without_lake_seeds_does_not_read_report_inputs(self):
        import lean_module_cache
        name = "Demo.Unrelated"
        modules = {name: Module("trureturing", Path("Demo/Unrelated.lean"), Path("."))}
        targets = {name: self.targets[name]}
        remote = Mock()
        remote.latest.return_value = dict(kind="compiler", source=self.source, targets=targets)
        with (patch.object(reader, "Remote", return_value=remote),
              patch.object(lean_module_cache, "checkout_targets", return_value=(modules, targets)) as checkout,
              patch.object(lean_module_cache, "restore_artifacts", return_value={name}) as restore):
            stats = reader.restore_compilers(self.root, [name], False)
        checkout.assert_called_once_with(self.root, kind="compiler", requested=[name],
                                         restore_only=True, scope_roots={name})
        self.assertEqual(restore.call_count, 1)
        self.assertEqual(restore.call_args.args[-1], "compiler")
        self.assertEqual(stats, {"requested": 1, "source": self.source, "compiler_restored": 1})

    def test_one_bad_download_leaves_an_overflow_sibling_available_without_range_reads(self):
        failed = self.stage_group("failed", ["Demo.Root"])
        valid = self.stage_group("valid", ["Demo.Dependency"], overflow=True)
        self.expect_mirrors("failed", "valid")
        for index in range(15000):
            self.stage_group(f"pending-{index}", [f"Other.Module{index}"], changed=[f"Other.Module{index}"],
                             uploaded=False, hits=[])
        def read(asset, tag, offset=0, length=None):
            if length is not None or (tag, asset["name"]) == failed:
                raise reader.HTTPException("unavailable")
            yield from self.asset(asset, tag, offset, length)
        with patch.object(GitHubHTTP, "asset", side_effect=read):
            self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Dependency"])
        self.assertIn((*valid, None), self.downloads)
        self.assertEqual(self.requests.count("git/matching-refs/tags/" + self.version + "-part-"), 1)
        self.assertEqual(self.requests.count("releases/tags/" + valid[0]), 1)

    def test_reported_conflict_warns_without_hiding_a_sibling_or_blocking_a_later_read(self):
        tag, name = self.stage_group("conflict", ["Demo.Root"])
        part = tag + "-part-2"
        self.upload_fixture(part, name, self.payloads[tag, name] + b"bad")
        self.stage_group("valid", ["Demo.Dependency"])
        self.early.side_effect = [self.early.return_value, self.early.return_value[:1]]
        self.mirrors.side_effect = [
            [{"valid": self.addresses["valid"]}, ["conflict"]],
            [{"conflict": self.addresses["conflict"]}, []],
        ]
        with patch.object(reader, "warn") as warn:
            self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Dependency"])
            self.assertFalse(any(asset == name for _, asset, _ in self.downloads))
            del self.assets[part]
            self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Root"])
        self.assertEqual(self.mirrors.call_count, 2)
        warn.assert_called_once()
        group, error = warn.call_args.args
        self.assertEqual(group, "conflict")
        self.assertIsInstance(error, ValueError)
        self.assertEqual(str(error), "conflicting early report addresses")

    def test_mirror_reader_failure_leaves_a_cold_miss_until_the_next_restore(self):
        tag, asset = self.stage_group("matching", ["Demo.Root"])
        failure = BrokenPipeError("reader unavailable")
        self.mirrors.side_effect = failure
        with patch.object(reader, "warn") as warn:
            self.assertEqual(self.restore("Demo.Root")["restored"], 0)
            warn.assert_called_once_with(self.version, failure)
            self.mirrors.assert_called_once()
        self.assertNotIn((tag, asset, None), self.downloads)
        self.assert_present(set())
        self.expect_mirrors("matching")
        self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Root"])

    def test_wrong_source_binding_and_unprotected_sources_fail_closed(self):
        self.stage_group("matching", ["Demo.Root"])
        self.early.side_effect = [{"error": "invalid early report layout"}, self.early.return_value]
        for layout_source, tag_source, ancestry, protected in (
                (self.base, self.source, True, True),
                (self.source, self.base, True, True),
                (self.source, self.source, False, True),
                (self.source, self.source, True, False)):
            with self.subTest(layout_source=layout_source, tag_source=tag_source, ancestry=ancestry, protected=protected):
                self.layout["source"], self.tag_source, self.protected = layout_source, tag_source, protected
                self.history.return_value.stdout = json.dumps([self.dev, self.source] if ancestry else [self.dev])
                self.downloads.clear()
                self.assertEqual(self.restore("Demo.Root")["restored"], 0)
                self.assertFalse(any(name != reader.LAYOUT for _, name, _ in self.downloads))
                self.assert_present(set())
        self.assertEqual(self.early.call_args_list[0].args[0][0]["source"], self.base)

    def test_merged_side_parent_is_rejected_before_shard_lookup(self):
        # Both parents share the merge tip, and GitHub's compare returns
        # "ahead" for either. Only the merge's first parent may seed a report.
        self.stage_group("matching", ["Demo.Root"])
        self.upload_fixture(self.version, reader.LAYOUT, json.dumps(self.layout).encode())
        remote = reader.Remote(self.root, kind="report")
        self.history.return_value = subprocess.CompletedProcess([], 1, "", "missing marker in first-parent history")
        with self.assertRaisesRegex(ValueError, "first-parent history"):
            reader.restore_version(self.root, remote, self.version, self.dev, self.mathlib,
                                   self.modules, self.targets, {"Demo.Root"}, set())
        self.assertEqual(self.requests, ["releases/tags/" + self.version,
                                         f"compare/{self.source}...{self.dev}?per_page=1"])
        self.history.assert_called_once()
        command, = self.history.call_args.args
        self.assertEqual(command[:3], [self.compiler, "report-history", self.dev])
        self.assertEqual(command[4:], [self.source])
        self.assertGreater(int(command[3]), 0)
        self.assertEqual(json.loads(self.history.call_args.kwargs["input"]),
                         dict(status="ahead", ahead_by=2, merge_base_commit={"sha": self.source}))
        self.assert_present(set())
        self.assertEqual(self.downloads, [(self.version, reader.LAYOUT, None)])

    def test_final_seed_at_the_tip_needs_no_history_reader(self):
        del os.environ["TRURETURING_REPORT_COMPILER"]
        self.stage_group("matching", ["Demo.Root"])
        self.expect_mirrors("matching")
        self.upload_fixture(self.version, reader.LAYOUT, json.dumps(self.layout).encode())
        remote = reader.Remote(self.root, kind="report")
        restored = set()
        reader.restore_version(self.root, remote, self.version, self.source, self.mathlib,
                               self.modules, self.targets, {"Demo.Root"}, restored)
        self.assertEqual(restored, {"Demo.Root"})
        self.history.assert_not_called()
        self.assertFalse(any(path.startswith("compare/") for path in self.requests))

    def test_history_reader_is_required_only_when_a_range_is_needed(self):
        del os.environ["TRURETURING_REPORT_COMPILER"]
        remote = reader.Remote(self.root, reader.time.monotonic() + reader.READ_SECONDS, kind="report")
        self.assertEqual(list(reader.versions(remote, self.base, set())), [])
        self.assertEqual(self.requests, [])
        self.tags = [self.base_version]
        self.assertEqual(list(reader.versions(remote, self.dev, set())), [])
        self.assertEqual(self.requests, ["git/matching-refs/tags/lean-modules-"])
        self.tags.append(self.version)
        with patch.object(reader, "warn") as warn:
            self.assertEqual(self.restore("Demo.Root")["missed"], 4)
        warn.assert_called_once()
        self.assertIn("TRURETURING_REPORT_COMPILER", str(warn.call_args.args[1]))
        self.history.assert_not_called()
        self.assertFalse(any(path.startswith("compare/") for path in self.requests))
        self.assertEqual(self.downloads, [])

    def test_failed_history_leaves_a_cold_miss_and_recovery_reuses_one_walk(self):
        self.stage_group("matching", ["Demo.Root"])
        self.expect_mirrors("matching")
        self.history.side_effect = [subprocess.CompletedProcess([], 1, "", "history unavailable"),
                                    self.history.return_value]
        with patch.object(reader, "warn") as warn:
            self.assertEqual(self.restore("Demo.Root")["missed"], 4)
        warn.assert_called_once()
        self.assertIn("history unavailable", str(warn.call_args.args[1]))
        self.assertEqual(self.downloads, [])
        self.assert_present(set())
        self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Root"])
        query = f"compare/{self.base}...{self.dev}?per_page=1"
        self.assertEqual(self.requests[:6], ["branches/dev", "git/matching-refs/tags/lean-modules-", query] * 2)
        self.assertEqual([p for p in self.requests if p.startswith("compare/")], [query, query])
        self.assertEqual(self.history.call_count, 2)
        for invocation in self.history.call_args_list:
            command, = invocation.args
            self.assertEqual(command[:3], [self.compiler, "report-history", self.dev])
            self.assertTrue(0 < int(command[3]) <= reader.READ_SECONDS * 1000)
            self.assertEqual(command[4:], [self.base])
            self.assertEqual(json.loads(invocation.kwargs["input"]),
                             dict(status="ahead", ahead_by=2, merge_base_commit={"sha": self.base}))

    def test_explicit_fingerprint_reader_rejects_invalid_replies_and_recovers(self):
        names = ["Demo.Root", "Demo.Unrelated"]
        check = Mock(side_effect=[None, "A" * 64, BrokenPipeError("reader unavailable"), "b" * 64])
        with (patch.dict(os.environ, TRURETURING_REPORT_FINGERPRINT="/legacy"),
              patch.object(reader, "_archive_checks", {"/legacy": check}.__getitem__)):
            for _ in range(2):
                with self.assertRaisesRegex(ValueError, "invalid report fingerprint inputs"):
                    reader.report_fingerprint(self.mathlib, self.targets, names)
            with self.assertRaises(BrokenPipeError):
                reader.report_fingerprint(self.mathlib, self.targets, names)
            self.assertEqual(reader.report_fingerprint(self.mathlib, self.targets, names), "b" * 64)
        check.assert_called_with("report-fingerprint", [self.mathlib, [(n, self.targets[n]["key"]) for n in names]])

    def test_early_groups_send_one_ordered_layout_and_only_requested_keys_to_the_protected_reader(self):
        self.stage_group("Z", ["Demo.Root", "Demo.Unrelated"], uploaded=False, hits=["Demo.Root"])
        self.stage_group("A", ["Demo.Utility"], uploaded=False)
        layout = dict(self.layout, lanes=[["A", "Z"]])
        wanted = {"Demo.Root", "Demo.Utility"}
        targets = dict(self.targets, unused={})
        with patch.dict(os.environ, TRURETURING_REPORT_ARCHIVE="/legacy", TRURETURING_REPORT_FINGERPRINT="/legacy"):
            shards, hits = reader.matching_groups(layout, self.source, self.mathlib, wanted, targets)
        wire = dict(self.layout, groups=list(self.layout["groups"].items()))
        self.early.assert_called_once_with([wire, self.source, self.mathlib, {n: targets[n]["key"] for n in wanted}])
        self.assertEqual(list(shards.items()), [(group, row) for group, row, _ in self.early.return_value])
        self.assertEqual(list(hits.items()), [("Z", {"Demo.Root"}), ("A", {"Demo.Utility"})])

    def test_early_group_reader_decides_incomplete_and_malformed_layouts(self):
        header = dict(schema=reader.PROGRESS_SCHEMA, source=self.source, mathlib=self.base)
        self.early.return_value = {"error": "invalid early report layout"}
        for layout, expected in ((None, None), ({"groups": {}}, {"groups": []}),
                                 (dict(header, groups=[]), header), (header, header)):
            with self.subTest(layout=layout), self.assertRaisesRegex(ValueError, "invalid early report layout"):
                reader.matching_groups(layout, self.source, self.mathlib, set(), self.targets)
            self.early.assert_called_once_with([expected, self.source, self.mathlib, {}])
            self.early.reset_mock()

    def test_early_group_error_stops_before_asset_lookup_and_recovers(self):
        self.stage_group("matching", ["Demo.Root", "Demo.Unrelated"], hits=["Demo.Root"])
        members = self.layout["groups"]["matching"]["members"]
        old = members["Demo.Unrelated"]
        members["Demo.Unrelated"] = digest(b"changed sibling")
        error = "early report fingerprint or asset differs from its input map"
        self.early.side_effect = [{"error": error}, BrokenPipeError("reader unavailable"), self.early.return_value]
        with patch.object(reader, "warn") as warn:
            for _ in range(2):
                self.assertEqual(self.restore("Demo.Root")["restored"], 0)
            self.assertEqual([str(call.args[1]) for call in warn.call_args_list], [error, "reader unavailable"])
        self.assertEqual(self.downloads, [(self.version, reader.LAYOUT, None)] * 2)
        layout, _, _, requested = self.early.call_args.args[0]
        self.assertEqual(layout["groups"], list(self.layout["groups"].items()))
        self.assertNotIn("Demo.Unrelated", requested)
        self.assert_present(set())
        members["Demo.Unrelated"] = old
        self.expect_mirrors("matching")
        self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Root"])

    def test_asset_label_cannot_replace_the_embedded_gzip_fingerprint(self):
        tag, name = self.stage_group("labeled", ["Demo.Root"])
        self.expect_mirrors("labeled")
        key = self.layout["groups"]["labeled"]["fingerprint"]
        self.assets[tag][name]["label"] = key
        self.fingerprint.side_effect = [False, 1, PermissionError("unreadable archive"), True]
        with patch.object(reader, "restore_shard", side_effect=reader.restore_shard) as install:
            for _ in range(3):
                self.assertEqual(self.restore("Demo.Root")["restored"], 0)
                install.assert_not_called()
                self.assert_present(set())
            self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Root"])
            install.assert_called_once()
        self.assertEqual([call.args[1] for call in self.fingerprint.call_args_list], [key] * 4)
        self.assert_present({"Demo.Root"})

    def test_overflow_tag_must_point_at_the_primary_source(self):
        tag, name = self.stage_group("overflow", ["Demo.Root"], overflow=True)
        self.overflow_source = self.base
        self.stage_group("valid", ["Demo.Dependency"])
        self.expect_mirrors("valid")
        self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Dependency"])
        self.assertNotIn((tag, name, None), self.downloads)
        self.assert_present({"Demo.Dependency"})

    def test_pack_rejects_invalid_report_trace(self):
        name = "Demo.Root"
        self.write_report(self.producer, name)
        trace = self.producer / PROJECT_BUILD / report_paths(name)[2]
        trace.write_bytes(b"previous report")

        def pack():
            pack_shard(self.producer, self.modules, [name], self.root / "invalid.tar.gz", "a" * 64, kind="report")

        with self.assertRaises(json.JSONDecodeError) as caught:
            pack()
        self.assertEqual(caught.exception.doc, "previous report")
        if hasattr(shards, "_worker_publication"):
            publisher = self.root / "trureturing-compiler-publication"
            command = [publisher, "pack-report-shard"]
            with (patch.object(shards, "_worker_publication", return_value=publisher),
                  patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired(command, 1)) as launch,
                  self.assertRaises(subprocess.TimeoutExpired)):
                pack()
            self.assertEqual(launch.call_args.args[0], command)

    def test_corrupt_archive_leaves_other_shards_available(self):
        corrupt = self.stage_group("corrupt", ["Demo.Root"])
        original = self.payloads[corrupt]
        self.payloads[corrupt] = original[:-1] + bytes([original[-1] ^ 1])
        self.stage_group("valid", ["Demo.Dependency"])
        self.expect_mirrors("corrupt", "valid")
        self.assertEqual(self.restore("Demo.Root"),
                         dict(requested=4, already_present=0, restored=1, missed=3, versions=[self.version], actions_cache_restored=0, release_restored=1,
                              restored_module_names=["Demo.Dependency"]))
        self.assert_present({"Demo.Dependency"})

    def test_report_for_changed_source_fails_pinned_verification(self):
        self.stage_group("stale", ["Demo.Root"])
        self.expect_mirrors("stale")
        (self.root / self.modules["Demo.Root"].source).write_text("def exampleValue := 1\n")
        self.assertEqual(self.restore("Demo.Root")["missed"], 4)
        self.assert_present(set())

    def test_wrong_mathlib_and_ineligible_keys_do_not_download(self):
        self.stage_group("matching", ["Demo.Root"], hits=[])
        self.layout["mathlib"] = "f" * 40
        self.assertEqual(self.restore("Demo.Root")["restored"], 0)
        self.assertEqual(self.early.call_args.args[0][0]["mathlib"], "f" * 40)
        self.assertEqual(self.downloads, [(self.version, reader.LAYOUT, None)])
        self.targets["Demo.Unrelated"]["key"] = None
        self.requests.clear()
        self.assertEqual(self.restore("Demo.Unrelated")["missed"], 1)
        self.assertEqual(self.requests, [])

    def test_older_unfinished_release_is_read_after_newer_report_finishes(self):
        self.tags.append(self.active)
        self.stage_group("matching", ["Demo.Root"])
        self.expect_mirrors("matching")
        with patch.object(reader.Remote, "current", return_value=self.dev):
            self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Root"])

    def test_active_source_after_seven_old_tags_and_marker_is_found(self):
        old = [f"lean-modules-{n:040x}-report" for n in range(1, 8)]
        self.tags = [*old, self.base_version, self.version]
        self.stage_group("matching", ["Demo.Root"])
        self.expect_mirrors("matching")
        self.assertEqual(self.restore("Demo.Root")["restored_module_names"], ["Demo.Root"])
        self.assertFalse(any("releases/tags/" + tag in self.requests for tag in [*old, self.base_version]))

    def test_lookup_budget_applies_to_primary_reports_in_publisher_order(self):
        sources = [f"{n:040x}" for n in range(1, 9)]
        self.history.return_value.stdout = json.dumps([self.dev, *sources])
        self.tags = [f"lean-modules-{s}-report" for s in sources]
        self.assertEqual(self.restore("Demo.Root")["restored"], 0)
        self.assertEqual([p for p in self.requests if p.startswith("releases/tags/")],
                         ["releases/tags/" + t for t in self.tags[::-1][:reader.MAX_VERSIONS]])

    def test_cli_reports_empty_scope_without_network(self):
        targets = self.root / "targets"
        targets.write_text("\n")
        with redirect_stdout(io.StringIO()) as output:
            reader.main(["--targets-file", str(targets)])
        self.assertEqual(json.loads(output.getvalue()),
                         dict(requested=0, already_present=0, restored=0, missed=0, versions=[], actions_cache_restored=0, release_restored=0))
        self.assertEqual(self.requests, [])


if __name__ == "__main__":
    unittest.main()
