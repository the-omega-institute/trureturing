"""Selection and dispatch tests with a mocked portable adapter."""

import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

spec = importlib.util.spec_from_file_location("consumer", Path(__file__).with_name("omega-consumer.py"))
consumer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consumer)

from ci_contract import load, selection
import ci_required


class ConsumerTests(unittest.TestCase):
    graph = {"OmegaInit.Core": set(), "OmegaMath.Base": {"OmegaInit.Core"},
             "OmegaChecks.Portable.Common": {"OmegaInit.Core"},
             "D5.Plain": set(), "D5.Direct": {"OmegaMath.Base", "D5.Plain"},
             "D5.Independent": {"OmegaMath.Base"}, "D5.Inherited": {"D5.Direct"},
             "Reg.Observation": {"D5.Inherited"}, "Reg.Separate": {"D5.Independent"},
             "Trureturing": {"D5.Inherited", "D5.Independent"}}
    eligible = [name for name in graph if name not in {"OmegaInit.Core", "D5.Plain"}]

    def test_downstream_dependencies_and_reg_are_selected(self):
        for path in ("D5/Plain.lean", "D5/Direct.lean"):
            with self.subTest(path=path):
                self.assertEqual(consumer.select(self.graph, self.eligible, [path]),
                                 ["D5.Direct", "D5.Inherited", "Reg.Observation", "Trureturing"])

    def test_only_affected_reg_modules_on_reg_pin_change(self):
        self.assertEqual(consumer.select(self.graph, self.eligible, ["Reg/lake-manifest.json"]),
                         ["Reg.Observation", "Reg.Separate"])

    def test_package_pin_and_adapter_changes_select_all_consumer_roots(self):
        expected = ["D5.Direct", "D5.Independent", "D5.Inherited", "Reg.Observation", "Reg.Separate", "Trureturing"]
        for paths in (None, ["lake-manifest.json"], ["src/D5Checks/portable.py"]):
            self.assertEqual(consumer.select(self.graph, self.eligible, paths), expected)

    def test_pinned_module_changes_follow_all_three_backend_graphs(self):
        changed = Path("pin-paths")
        adapter = Mock()
        primary = {**self.graph, "OmegaMath.Base": set()}
        adapter.import_graph.return_value = ({}, primary)
        adapter.consumers.return_value = self.eligible
        upstream = adapter.upstream_portable.return_value
        upstream.import_graph.return_value = ({}, {"OmegaMath.Base": {"OmegaInit.Reference"}, "OmegaInit.Reference": set()})
        upstream.source_graph.return_value = ({}, {"OmegaMath.Base": {"OmegaInit.Product"}, "OmegaInit.Product": set()})
        with patch.object(consumer, "read_changed", return_value=list(consumer.PIN_FILES)), \
             patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")):
            for module in ("OmegaInit.Product", "OmegaInit.Reference", "OmegaMath.Unused"):
                with self.subTest(module=module), patch.object(consumer, "pin_delta", return_value={module}):
                    scope, _, _ = consumer.discover(changed, "a" * 40)
                    self.assertTrue(scope["verify_release"])
                    self.assertEqual("D5.Direct" in scope["consumers"], module != "OmegaMath.Unused")
                    self.assertEqual("Reg.Observation" in scope["consumers"], module != "OmegaMath.Unused")

    def test_pin_only_comparison_keeps_other_lake_inputs(self):
        rev = "a" * 40
        package = {"name": "omegamath", "url": consumer.OMEGA_URL, "rev": rev, "inputRev": rev}
        lock = {"packages": [package, {"name": "mathlib", "rev": "b" * 40}]}
        _, before = consumer.host_pin_file("lake-manifest.json", json.dumps(lock).encode())
        package.update(rev="c" * 40, inputRev="c" * 40)
        after, normalized = consumer.host_pin_file("lake-manifest.json", json.dumps(lock).encode())
        self.assertEqual(after, "c" * 40)
        self.assertEqual(normalized, before)
        lock["packages"][1]["rev"] = "e" * 40
        _, other = consumer.host_pin_file("lake-manifest.json", json.dumps(lock).encode())
        self.assertNotEqual(other, before)

    def test_upstream_build_code_and_release_metadata(self):
        with patch.object(consumer.subprocess, "check_output") as git, patch.object(consumer, "git_blob") as blob:
            for path in ("src/OmegaInit/Core.lean", "strict/OmegaInit/Core.lean",
                         "checks/mathlib/src/OmegaMathlib/Data/A.lean"):
                git.return_value = (path + "\0").encode()
                name, = consumer.upstream_delta(Path("."), "old", "new")
                self.assertIn(name, {"OmegaInit.Core", "OmegaMathlib.Data.A"})
            git.return_value = b"lakefile.toml\0docs/release.md\0"
            blob.side_effect = [b'version="1"', b'version="2"\npreferReleaseBuild=false']
            self.assertEqual(consumer.upstream_delta(Path("."), "old", "new"), set())
            blob.side_effect = [b'version="1"', b'version="2"\nmoreLeanArgs=["-DautoImplicit=false"]']
            self.assertIsNone(consumer.upstream_delta(Path("."), "old", "new"))
            git.return_value = b"src/OmegaChecks/strict_lake.py\0"
            self.assertIsNone(consumer.upstream_delta(Path("."), "old", "new"))

    def test_removed_leaf_is_empty_and_remaining_import_is_an_error(self):
        self.assertEqual(consumer.select(self.graph, self.eligible, ["D5/Removed.lean"]), [])
        graph = dict(self.graph, **{"D5.Direct": {"D5.Removed"}})
        with self.assertRaisesRegex(ValueError, "still imported"):
            consumer.select(graph, self.eligible, ["D5/Removed.lean"])

    def test_discovery_requires_manifest_and_preserves_adapter_selection(self):
        adapter = Mock()
        adapter.import_graph.return_value = ({}, self.graph)
        adapter.consumers.return_value = self.eligible
        with tempfile.TemporaryDirectory() as temporary, patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")):
            manifest = Path(temporary) / "changed"
            with self.assertRaisesRegex(ValueError, "missing changed-path manifest"):
                consumer.discover(manifest)
            manifest.write_bytes(b"D5/Direct.lean\0")
            scope, selected_adapter, discovered = consumer.discover(manifest)
            names = scope["consumers"]
            self.assertFalse(scope["verify_release"])
            self.assertIs(selected_adapter, adapter)
            self.assertEqual(names, ["D5.Direct", "D5.Inherited", "Reg.Observation", "Trureturing"])
            adapter.import_graph.assert_called_once_with("lean", with_reg=True)
            adapter.consumers.assert_called_once_with(self.graph)
            consumer.check(names, adapter, discovered)
            adapter.check.assert_called_once_with(names, "both", basis_roots=[], common_roots=(), discovered=discovered)

    def test_hosted_plan_and_dispatch_share_selected_targets(self):
        adapter = Mock()
        adapter.import_graph.return_value = ({}, self.graph)
        adapter.consumers.return_value = self.eligible
        with tempfile.TemporaryDirectory() as temporary, patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")):
            root = Path(temporary)
            changed, scope, targets, output = (root / name for name in ("changed", "scope", "targets", "output"))
            changed.write_bytes(b"Reg/Observation.lean\0")
            with patch.dict(os.environ, {"CI_CHANGED_PATHS_FILE": str(changed), "GITHUB_OUTPUT": str(output)}, clear=True):
                with patch.object(sys, "argv", ["omega-consumer.py", "--write-scope", str(scope), "--cache-targets", str(targets)]):
                    consumer.main()
                self.assertEqual(json.loads(scope.read_text()), {"consumers": ["Reg.Observation"], "verify_release": False})
                self.assertEqual(targets.read_text(), "Reg.Observation\n")
                self.assertEqual(output.read_text().splitlines(), [f"targets-file={targets}", f"report-file={consumer.REPORT}"])
                with patch.dict(os.environ, {"OMEGA_SCOPE_FILE": str(scope)}), patch.object(sys, "argv", ["omega-consumer.py"]):
                    consumer.main()
                adapter.check.assert_called_once_with(["Reg.Observation"], "both", basis_roots=[], common_roots=(), discovered=None)

    def test_release_gate_is_selected_by_pins_receipt_and_verifier(self):
        adapter = Mock()
        adapter.import_graph.return_value = ({}, self.graph)
        adapter.consumers.return_value = self.eligible
        with tempfile.TemporaryDirectory() as temporary, patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")):
            path = Path(temporary) / "changed"
            for changed in sorted(consumer.RELEASE_INPUTS):
                with self.subTest(changed=changed):
                    path.write_bytes(changed.encode() + b"\0")
                    scope, _, _ = consumer.discover(path)
                    self.assertTrue(scope["verify_release"])
            scope, _, _ = consumer.discover(None)
            self.assertTrue(scope["verify_release"])
            path.write_bytes(b"")
            scope, _, _ = consumer.discover(path)
            self.assertFalse(scope["verify_release"])

    def test_required_unit_accounts_for_release_gate_on_both_events(self):
        contract, _ = load(consumer.ROOT)
        for changed in sorted(consumer.RELEASE_INPUTS):
            for purpose in ("pull-request", "push"):
                with self.subTest(path=changed, purpose=purpose):
                    hits = selection(contract, [changed], purpose)["hits"]
                    self.assertTrue(hits["omega-consumer"])
                    self.assertNotIn("omega", hits)
                    needs = {"detect": {"result": "success"},
                             "source": {"result": "success", "outputs": {"source_status": "accepted", "continuation": "true"}}}
                    needs.update({name: {"result": "success" if hit else "skipped", "outputs": {"unit": name} if hit else {}}
                                  for name, hit in hits.items()})
                    with patch.dict(os.environ, {"NEEDS": json.dumps(needs), "HITS": json.dumps(hits)}), patch("builtins.print"):
                        self.assertEqual(ci_required.main(), 0)
                    needs["omega-consumer"]["result"] = "skipped"
                    with patch.dict(os.environ, {"NEEDS": json.dumps(needs), "HITS": json.dumps(hits)}), patch("builtins.print"):
                        self.assertEqual(ci_required.main(), 1)

    def test_receipt_only_scope_runs_just_the_release_verifier(self):
        with tempfile.TemporaryDirectory() as temporary, \
             patch.object(consumer, "portable_adapter") as load_adapter, \
             patch.object(consumer.subprocess, "run") as run:
            root = Path(temporary)
            changed, scope, targets = (root / name for name in ("changed", "scope", "targets"))
            changed.write_bytes(b"Meta/omegamath-release.json\0")
            with patch.dict(os.environ, {"CI_CHANGED_PATHS_FILE": str(changed)}, clear=True):
                with patch.object(sys, "argv", ["omega-consumer.py", "--write-scope", str(scope), "--cache-targets", str(targets)]):
                    consumer.main()
                self.assertEqual(json.loads(scope.read_text()), {"consumers": [], "verify_release": True})
                self.assertEqual(targets.read_text(), "")
                run.assert_not_called()
                with patch.dict(os.environ, {"OMEGA_SCOPE_FILE": str(scope)}), patch.object(sys, "argv", ["omega-consumer.py"]):
                    consumer.main()
                run.assert_called_once_with(["make", "verify-omegamath-release"], cwd=consumer.ROOT, check=True)
                load_adapter.assert_not_called()

    def test_release_and_backend_checks_run_in_order_and_propagate_release_failure(self):
        adapter = Mock()
        with tempfile.TemporaryDirectory() as temporary, \
             patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")) as load_adapter, \
             patch.object(consumer.subprocess, "run") as run:
            scope = Path(temporary) / "scope"
            names = ["D5.Direct", "Reg.Observation"]
            scope.write_text(json.dumps({"consumers": names, "verify_release": True}))
            with patch.dict(os.environ, {"OMEGA_SCOPE_FILE": str(scope)}, clear=True), patch.object(sys, "argv", ["omega-consumer.py"]):
                failure = subprocess.CalledProcessError(1, "make")
                run.side_effect = failure
                with self.assertRaises(subprocess.CalledProcessError) as error:
                    consumer.main()
                self.assertIs(error.exception, failure)
                load_adapter.assert_not_called()
                adapter.check.assert_not_called()
                run.assert_called_once_with(["make", "verify-omegamath-release"], cwd=consumer.ROOT, check=True)
                run.reset_mock()
                run.side_effect = None
                adapter.check.side_effect = lambda *args, **kwargs: run.assert_called_once_with(
                    ["make", "verify-omegamath-release"], cwd=consumer.ROOT, check=True)
                consumer.main()
                adapter.check.assert_called_once_with(names, "both", basis_roots=[], common_roots=(), discovered=None)

    def test_empty_scope_does_not_call_adapter_and_invalid_scope_fails(self):
        adapter = Mock()
        consumer.check([], adapter)
        adapter.check.assert_not_called()
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "scope"
            for value in (["OmegaMath.Base"], ["D5.Direct", "D5.Direct"], ["Reg.Z", "D5.A"], "D5.A"):
                path.write_text(json.dumps({"consumers": value, "verify_release": False}))
                with self.assertRaisesRegex(ValueError, "invalid downstream consumer scope"):
                    consumer.load_scope(path)


class ParallelTests(unittest.TestCase):
    def test_thresholds_and_dependency_affinity(self):
        names = [f"D5.M{i:03}" for i in range(257)]
        graph = {name: {f"Leaf{i // 8}"} for i, name in enumerate(names)}
        for size, workers in [(0, 1), (64, 1), (65, 2), (128, 2), (129, 3), (257, 4)]:
            groups = consumer.partition_consumers(names[:size], graph)
            self.assertEqual(len(groups), workers)
            self.assertEqual(sorted(sum(groups, [])), names[:size])
            self.assertLessEqual(max(map(len, groups)) - min(map(len, groups)), 1)
        # The allocation can distinguish two equal-sized families with shared imports.
        graph = {n: {f"Shared{j}-{i % 2}" for j in range(10)} for i, n in enumerate(names[:66])}
        groups = consumer.partition_consumers(names[:66], graph)
        self.assertEqual({frozenset(g) for g in groups}, {frozenset(names[:66:2]), frozenset(names[1:66:2])})

    def test_merge_reports_and_fail_closed_on_missing_or_disagreeing_workers(self):
        with tempfile.TemporaryDirectory() as workspace:
            root = Path(workspace)
            parts = root / "parts"
            names = ["D5.A", "D5.B"]
            graph = {name: {"D5.Common"} for name in names}
            scope = {"consumers": names, "verify_release": True}
            (root / "scope.json").write_text(json.dumps(scope))
            with patch.object(consumer, "TARGETS_PER_WORKER", 1):
                consumer.write_matrix(root / "matrix.json", scope, graph)
            reports = []
            common = {"name": "common", "module": "D5.Common", "axioms": []}
            for i in range(2):
                name, = consumer.load_scope(root / f"scope-{i}.json")["consumers"]
                group = parts / str(i)
                group.mkdir(parents=True)
                (group / "unit").write_text("omega-consumer\n")
                row = {"name": name, "module": name, "axioms": ["propext"]}
                report = {"backend": "mathlib", "consumerModules": [name,"D5.Common"],
                          "declarations": [row, common], "mathlibOnly": {name: [name]}}
                (group / "report.json").write_text(json.dumps(report))
                reports.append(report)
            output = root / "result.json"
            consumer.collect_reports(root, parts, output)
            merged = json.loads(output.read_text())
            self.assertEqual(merged["consumerModules"], sorted(names + ["D5.Common"]))
            self.assertEqual(len(merged["declarations"]), 3)
            self.assertEqual(set(merged["mathlibOnly"]), set(names))
            second = reports[1]
            second["declarations"][-1] = {**common, "axioms": ["Classical.choice"]}
            (parts / "1/report.json").write_text(json.dumps(second))
            with self.assertRaisesRegex(ValueError, "inconsistent official"):
                consumer.collect_reports(root, parts, output)
            second["consumerModules"] = []
            (parts / "1/report.json").write_text(json.dumps(second))
            with self.assertRaisesRegex(ValueError, "incomplete Omega report"):
                consumer.collect_reports(root, parts, output)
            (parts / "1/unit").write_text("current")
            with self.assertRaisesRegex(ValueError, "did not execute"):
                consumer.collect_reports(root, parts, output)

    def test_empty_release_scope_keeps_worker_proof_and_produces_no_report(self):
        with tempfile.TemporaryDirectory() as workspace:
            root = Path(workspace)
            scope = {"consumers": [], "verify_release": True}
            (root / "scope.json").write_text(json.dumps(scope))
            consumer.write_matrix(root / "matrix.json", scope, {})
            parts = root / "parts"
            (parts / "0").mkdir(parents=True)
            (parts / "0/unit").write_text("omega-consumer")
            self.assertEqual(consumer.load_scope(root / "scope-0.json"), scope)
            consumer.collect_reports(root, parts, root / "result.json")
            self.assertFalse((root / "result.json").exists())


if __name__ == "__main__":
    unittest.main()
