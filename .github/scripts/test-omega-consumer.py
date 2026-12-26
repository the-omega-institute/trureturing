"""Selection and dispatch tests with a mocked portable adapter."""

from fnmatch import fnmatchcase
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import Mock, call, patch

spec = importlib.util.spec_from_file_location("consumer", Path(__file__).with_name("omega-consumer.py"))
consumer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consumer)

sys.path.insert(0, str(consumer.ROOT / "src/D5Checks"))

from omega_test_selection import selected_hits


WORKFLOW = b"""on: [push]
jobs:
  omega-consumer:
    name: Omega job
    runs-on: ubuntu-latest
    timeout-minutes: 20
    strategy:
      matrix: {version: [a, b]}
      max-parallel: 2
    steps:
      - name: Run checks
        run: make check
"""
OPERATIONAL_WORKFLOW = (WORKFLOW.replace(b"Run checks", b"Check consumers")
                        .replace(b"timeout-minutes: 20", b"timeout-minutes: 360"))
WORKER_WORKFLOW = b"""on: {workflow_call: {}}
jobs:
  omega-consumer:
    strategy:
      fail-fast: false
      matrix: ${{ fromJSON(inputs.batches) }}
      max-parallel: 2
    uses: ./.github/workflows/ci-omega-batch.yml
    with:
      batch: ${{ matrix.batch }}
"""
OPERATIONAL_WORKER = WORKER_WORKFLOW.replace(b"max-parallel: 2", b"max-parallel: 4")
BASE = "a" * 40
ACTIVATION_PRINT = b"        print(manifest_activation(manifest, args.base))"


def consumer_manifest(paths):
    return b"".join(path.encode() + b"\0" for path in paths)


def operational_edits(paths):
    return [blob for path in paths for blob in (
        (WORKER_WORKFLOW, OPERATIONAL_WORKER) if path == consumer.WORKER_WORKFLOW
        else (WORKFLOW, OPERATIONAL_WORKFLOW)
    )]


def release_verifier():
    pins = consumer.ROOT / "Meta/omegamath-verifier"
    return ["mise", "-C", str(pins), "exec", "http:trureturing-omega-release",
            "http:chrono-distribution", "--",
            "/bin/sh", "-c", 'CDPATH= cd "$1" && shift && exec /usr/bin/env "$@"', "env-in-directory",
            str(consumer.ROOT), "trureturing-omega-release"]


class ConsumerTests(unittest.TestCase):
    graph = {"OmegaInit.Core": set(), "OmegaMath.Base": {"OmegaInit.Core"},
             "OmegaChecks.Portable.Common": {"OmegaInit.Core"},
             "D5.Plain": set(), "D5.Direct": {"OmegaMath.Base", "D5.Plain"},
             "D5.Independent": {"OmegaMath.Base"}, "D5.Inherited": {"D5.Direct"},
             "Reg.Observation": {"D5.Inherited"}, "Reg.Separate": {"D5.Independent"},
             "Trureturing": {"D5.Inherited", "D5.Independent"}}
    eligible = [name for name in graph if name not in {"OmegaInit.Core", "D5.Plain"}]

    def setUp(self):
        # Mocked adapters have no on-disk Lean sources. The pinned fixtures exercise elaboration.
        self.patch_probe = self.enterContext(patch("pure_mathlib.check_private_imports"))

    def test_discovery_rejects_command_only_imports_before_selecting_consumers(self):
        graph = {**self.graph, "D5.Marked": {"OmegaBuild.Commands", "Mathlib"},
                 "Reg.Inherited": {"D5.Marked"}}
        adapter = Mock()
        adapter.import_graph.return_value = ({}, graph)
        with patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")):
            with self.assertRaisesRegex(ValueError, r"(?s)D5.Marked.*Reg.Inherited"):
                consumer.discover(None)
        adapter.consumers.assert_not_called()
        self.patch_probe.assert_not_called()

    def test_downstream_dependencies_and_reg_are_selected(self):
        for path in ("D5/Plain.lean", "D5/Direct.lean"):
            with self.subTest(path=path):
                self.assertEqual(consumer.select(self.graph, self.eligible, [path]),
                                 ["D5.Direct", "D5.Inherited", "Reg.Observation", "Trureturing"])

    def test_host_preflight_follows_consumer_inputs_and_importers(self):
        modules = {name: object() for name in (
            "D5.Pure", "D5.Prerequisite", "D5.Consumer", "Reg.Inherited",
            "D5.Unrelated", "Reg.Pure", "D5.CommandOnly", "LeanInformationAuditInterface.Core")}
        graph = {name: set() for name in modules}
        graph.update({"D5.Consumer": {"D5.Prerequisite"}, "Reg.Inherited": {"D5.Consumer"},
                      "Reg.Pure": {"D5.Pure"}, "D5.Unrelated": {"D5.Pure"}})

        def headers():
            result = {name: deps.copy() for name, deps in graph.items()}
            result["D5.Consumer"].add("OmegaMath.Base")
            result["D5.Pure"].add("Mathlib")
            result["D5.CommandOnly"].add("OmegaBuild.Commands")
            return result

        with patch.object(consumer, "host_header_graph", side_effect=headers), \
             patch.object(consumer, "portable_adapter") as load_adapter:
            for path, hit in (("D5/Pure.lean", False), ("Reg/Pure.lean", False),
                              ("D5/Removed.lean", False), ("D5/Consumer.lean", True),
                              ("D5/Prerequisite.lean", True), ("Reg/Inherited.lean", True),
                              ("D5/CommandOnly.lean", True)):
                with self.subTest(path=path):
                    self.assertEqual(consumer.host_source_impact([path]), hit)
            graph["Reg.Pure"].add("LeanInformationAuditInterface.Core")
            graph["LeanInformationAuditInterface.Core"].add("D5.Consumer")
            self.assertTrue(consumer.host_source_impact(["Reg/Pure.lean"]))
            graph["D5.Consumer"].add("D5.Removed")
            with self.assertRaisesRegex(ValueError, "still imported"):
                consumer.host_source_impact(["D5/Removed.lean"])
            load_adapter.assert_not_called()

    def test_host_preflight_uses_pinned_selector_for_helper_imports(self):
        markers = "OmegaChecks.InitCompiler.CompilerMarkers"
        host = {"D5.Markers": {markers}, "D5.Shared": set(), "Reg.Plan": {"D5.Shared", "OmegaBuild.Plan"}}
        upstream = {markers: {"Lean"}, "OmegaBuild.Plan": {"Lean", "OmegaBuild.Commands"},
                    "OmegaBuild.Commands": {"Lean"}}
        adapter = Mock()
        adapter.upstream_portable.return_value.import_graph.return_value = ({}, upstream)
        adapter.consumers.return_value = ["Reg.Plan"]

        with patch.object(consumer, "host_header_graph", side_effect=lambda: {name: deps.copy() for name, deps in host.items()}), \
             patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")):
            for path, expected in (("D5/Markers.lean", False), ("Reg/Plan.lean", True), ("D5/Shared.lean", True)):
                with self.subTest(path=path):
                    self.assertEqual(consumer.host_source_impact([path]), expected)
                    adapter.upstream_portable.return_value.import_graph.assert_called_with("lean")
                    adapter.consumers.assert_called_with({**host, **upstream})
            del upstream[markers]
            with self.assertRaisesRegex(ValueError, markers):
                consumer.host_source_impact(["D5/Markers.lean"])

    def test_activation_forwards_the_whole_manifest_and_classifier_result(self):
        tests = [".github/scripts/test-omega-ci-workers.py", "src/D5Checks/test_pure_mathlib.py"]
        source = ["Reg/Example.lean", "Blueprint/Example.md", *tests]
        cases = [(tests, "skip"), (source, "headers")]
        cases.extend((source + [path], "run") for path in sorted(consumer.RELEASE_INPUTS | consumer.SHARED))
        for paths, route in cases:
            with self.subTest(paths=paths), patch.object(consumer.subprocess, "run") as run:
                run.return_value.stdout = (route + "\n").encode()
                self.assertEqual(consumer.activation(paths), route)
                run.assert_called_once_with(
                    ["mise", "-C", str(consumer.ROOT / "Meta/ci-path-selection"), "exec",
                     "http:trureturing-ci-detect", "http:chrono-ci", "--", *consumer.ENV_IN_DIRECTORY,
                     str(consumer.ROOT), "trureturing-ci-detect", "--omega-activation"],
                    input=consumer_manifest(paths), stdout=subprocess.PIPE, check=True,
                    env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"})
        failure = subprocess.CalledProcessError(2, "trureturing-ci-detect", stderr=b"invalid manifest")
        with patch.object(consumer.subprocess, "run", side_effect=failure), \
             self.assertRaises(subprocess.CalledProcessError) as caught:
            consumer.activation(source)
        self.assertIs(caught.exception, failure)

    def test_selector_changes_preserve_activation_and_discovery_for_real_inputs(self):
        selector_paths = [consumer.SELECTOR_PATH, ".github/scripts/test-omega-consumer.py"]
        before = Path(consumer.__file__).read_bytes()
        after = before.replace(ACTIVATION_PRINT, b"        print(classify_manifest(manifest))")
        self.assertNotEqual(before, after)
        manifest = Path("changed")
        adapter = Mock()
        adapter.import_graph.return_value = ({}, self.graph)
        adapter.consumers.return_value = self.eligible
        all_consumers = sorted(name for name in self.eligible if consumer.namespace(name) in consumer.CONSUMER_ROOTS)
        for extra, route, selected, verify in (
            ([], "skip", [], False),
            (["D5/Direct.lean"], "headers", ["D5.Direct", "D5.Inherited", "Reg.Observation", "Trureturing"], False),
            (["Meta/omegamath-release.json"], "run", [], True),
            ([".github/scripts/omega_consumer_dag.py"], "run", all_consumers, False),
            (["lake-manifest.json"], "run", all_consumers, True),
        ):
            paths = selector_paths + extra
            # An absent release record makes a pin change use the full scope.
            pin_probe = [b""] if consumer.PIN_FILES.intersection(extra) else []
            with self.subTest(extra=extra), \
                 patch.object(consumer.subprocess, "check_output", side_effect=[before, after] * 2 + pin_probe) as blobs:
                with patch.object(sys, "argv", ["omega-consumer", "--activation", "--changed", str(manifest),
                                                 "--base", BASE]), \
                     patch.object(Path, "read_bytes", return_value=consumer_manifest(paths)), \
                     patch("builtins.print") as output:
                    consumer.main()
                    output.assert_called_once_with(route)
                with patch.object(consumer, "read_changed", return_value=paths), \
                     patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")) as load_adapter:
                    scope, _, _ = consumer.discover(manifest, BASE)
                    self.assertEqual(scope, {"consumers": selected, "verify_release": verify})
                    self.assertEqual(load_adapter.call_count, int(bool(selected)))
                self.assertEqual(blobs.call_count, 4 + len(pin_probe))
                self.assertEqual([hit.args[0][-1] for hit in blobs.call_args_list[:4]],
                                 [f"{BASE}:{consumer.SELECTOR_PATH}", f"HEAD:{consumer.SELECTOR_PATH}"] * 2)
                for hit in blobs.call_args_list[:4]:
                    self.assertEqual(hit.kwargs["env"]["GIT_NO_LAZY_FETCH"], "1")
                    self.assertEqual(hit.kwargs["env"]["GIT_ALLOW_PROTOCOL"], "")

    def test_selector_verification_edits_keep_consumers_active(self):
        before = Path(consumer.__file__).read_bytes()
        paths = [consumer.SELECTOR_PATH, "D5/Direct.lean"]
        self.assertIn(consumer.SELECTOR_PATH, consumer.SHARED)
        for old, new in (
            (b"import tomllib", b"import json as tomllib"),
            (b'"Meta/ci-units.json"', b'"Meta/other-units.json"'),
            (b'"Meta/omegamath-release.json"', b'"Meta/other-release.json"'),
            (b"def pin_delta(paths, base):", b"def pin_delta(paths, base=None):"),
            (b"return collect_reports(args.collect_dag, args.reports, args.output)", b"return None"),
            (b'"http:trureturing-omega-release"', b'"http:trureturing-other-release"'),
            (b"if args.host_impact:", b"if args.write_scope:"),
            (b'if args.activation:', b'if args.activation or args.host_impact:'),
            (b"def classify_manifest(manifest):", b"@decorate\ndef classify_manifest(manifest):"),
            (b"def classify_manifest(manifest):", b"def classify_manifest(manifest=initialize()):"),
        ):
            with self.subTest(old=old):
                after = before.replace(old, new, 1)
                self.assertNotEqual(before, after)
                with patch.object(consumer.subprocess, "check_output", side_effect=[before, after]), \
                     patch.object(consumer, "classify_manifest", return_value="run") as classify:
                    self.assertEqual(consumer.manifest_activation(consumer_manifest(paths), BASE), "run")
                    classify.assert_called_once_with(consumer_manifest(paths))

    def test_selector_refinement_retains_unknown_changes(self):
        paths = [consumer.SELECTOR_PATH]
        with patch.object(consumer.subprocess, "check_output") as blobs:
            for base in (None, "HEAD", "a" * 39):
                self.assertEqual(consumer.effective_paths(paths, base), paths)
            blobs.assert_not_called()
        before = Path(consumer.__file__).read_bytes()
        for failing_blobs in (
            [subprocess.CalledProcessError(1, "git")],
            [before, subprocess.CalledProcessError(1, "git")],
            [before, b"def broken("],
            [b"# coding: ascii\n# \xff", before],
        ):
            with self.subTest(reason=type(failing_blobs[0])), \
                 patch.object(consumer.subprocess, "check_output", side_effect=failing_blobs):
                self.assertEqual(consumer.effective_paths(paths, BASE), paths)

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_workflow_changes_only_trigger_omega_when_its_inputs_change(self):
        base = b"""on: [push]
env: {MODE: current}
jobs:
  detect: {runs-on: ubuntu-latest}
  omega-plan: {needs: detect, runs-on: ubuntu-latest}
  omega-consumer: {needs: [omega-plan], runs-on: ubuntu-latest}
"""
        independent = b"  filemap: {needs: [detect], runs-on: ubuntu-latest}\n"
        variants = (
            (base, base + independent, "skip"),
            (base + independent, (base + independent).replace(b"needs: [detect]", b"needs: detect"), "skip"),
            (base, base.replace(b"MODE: current", b"MODE: next"), "run"),
            (base, base.replace(b"detect: {runs-on: ubuntu-latest}", b"detect: {runs-on: ubuntu-24.04}"), "run"),
            (base, base.replace(b"needs: detect", b"needs: [detect, filemap]") + independent, "run"),
            (base, base.replace(b"needs: [omega-plan]", b"needs: detect"), "run"),
            (base, base.replace(b"needs: detect", b'needs: "${{ inputs.needs }}"'), "run"),
            (base, base.replace(b"omega-consumer:", b"omega-report:"), "run"),
            (base, base + b"  filemap: [\n", "run"),
        )
        paths = [consumer.CURRENT_WORKFLOW, "Meta/FILEMAP.toml"]
        for before, after, expected in variants:
            for old, new in ((before, after), (after, before)):
                with self.subTest(new=new), patch.object(consumer.subprocess, "check_output", side_effect=[old, new]):
                    self.assertEqual(consumer.activation(consumer.effective_paths(paths, "a" * 40)),
                                     expected)

    def test_workflow_refinement_falls_back_when_inputs_are_unavailable(self):
        paths = [consumer.CURRENT_WORKFLOW]
        self.assertEqual(consumer.effective_paths(paths, None), paths)
        with patch.dict(sys.modules, {"yaml": None}):
            self.assertEqual(consumer.effective_paths(paths, "a" * 40), paths)
        with patch.object(consumer.subprocess, "check_output", side_effect=subprocess.CalledProcessError(1, "git")):
            self.assertEqual(consumer.effective_paths(paths, "a" * 40), paths)

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_workflow_operational_edits_preserve_execution_changes_and_uncertainty(self):
        variants = [
            (WORKFLOW, OPERATIONAL_WORKFLOW, False),
            (WORKFLOW, OPERATIONAL_WORKFLOW.replace(b"Check consumers", b"Check strategy"), False),
            (WORKFLOW, WORKFLOW.replace(b"Run checks", b"Check consumers"), False),
            (WORKFLOW, WORKFLOW.replace(b"timeout-minutes: 20", b"timeout-minutes: 360"), False),
            (WORKFLOW, OPERATIONAL_WORKFLOW.replace(b"max-parallel: 2", b"max-parallel: 4"), True),
            (WORKFLOW, WORKFLOW.replace(b"      max-parallel: 2\n", b""), True),
            (OPERATIONAL_WORKFLOW, WORKFLOW, True),
            (WORKFLOW, WORKFLOW.replace(b"timeout-minutes: 20", b"timeout-minutes: 361"), True),
            (WORKFLOW, WORKFLOW.replace(b"timeout-minutes: 20", b"timeout-minutes: ${{ inputs.limit }}"), True),
            (WORKFLOW, WORKFLOW.replace(b"    timeout-minutes: 20\n", b""), True),
            (WORKFLOW, WORKFLOW.replace(b"Run checks", b"${{ matrix.version }}"), True),
            (WORKFLOW, WORKFLOW.replace(b"Omega job", b"Renamed job"), True),
            (WORKFLOW, WORKFLOW.replace(b"version: [a, b]", b"version: [a, c]"), True),
            (WORKFLOW, WORKFLOW.replace(b"make check", b"make test"), True),
            (WORKFLOW, OPERATIONAL_WORKFLOW.replace(b"    steps:", b"    needs: missing\n    steps:"), True),
            (WORKFLOW, WORKFLOW.replace(b"    steps:", b"    needs: omega-consumer\n    steps:"), True),
            (WORKFLOW, OPERATIONAL_WORKFLOW.replace(b"    steps:", b"    steps: []\n    steps:"), True),
            (WORKFLOW, OPERATIONAL_WORKFLOW + b"  broken: [\n", True),
            (WORKFLOW, b"%YAML 1.2\n---\n" + OPERATIONAL_WORKFLOW, True),
            (WORKFLOW.replace(b"    strategy:", b"    strategy: [invalid]\n    unused:"),
             OPERATIONAL_WORKFLOW.replace(b"    strategy:", b"    strategy: [invalid]\n    unused:"), True),
        ]
        # An anchor in a job outside the selected closure can still feed an
        # Omega step. Equal expanded values also cannot prove alias safety.
        aliased = WORKFLOW.replace(b"  omega-consumer:", b"  separate: {name: &label Run checks}\n  omega-consumer:")
        aliased = aliased.replace(b"- name: Run checks", b"- name: *label")
        variants.append((aliased, aliased.replace(b"&label Run checks", b"&label New checks"), True))
        for path in sorted(consumer.OMEGA_WORKFLOWS):
            for old, new, retain in variants:
                with self.subTest(path=path, new=new), \
                     patch.object(consumer.subprocess, "check_output", side_effect=[old, new]) as blobs:
                    self.assertEqual(consumer.effective_paths([path, "other"], BASE),
                                     [path, "other"] if retain else ["other"])
                    revisions = [hit.args[0][-1] for hit in blobs.call_args_list]
                    self.assertEqual(revisions[0], f"{BASE}:{path}")
                    self.assertEqual(revisions[1:], [] if old == aliased or b"strategy: [invalid]" in old
                                     else [f"HEAD:{path}"])

        extra = WORKFLOW + b"  independent: {runs-on: ubuntu-latest, steps: [{run: make check}]}\n"
        changed = extra.replace(b"run: make check}", b"run: make test}")
        for path in sorted(consumer.OMEGA_WORKFLOWS):
            with self.subTest(path=path), \
                 patch.object(consumer.subprocess, "check_output", side_effect=[extra, changed]):
                self.assertEqual(consumer.effective_paths([path], BASE),
                                 [] if path == consumer.CURRENT_WORKFLOW else [path])

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_operational_max_parallel_changes_keep_other_worker_job_shapes(self):
        worker = ".github/workflows/ci-omega-worker.yml"
        for before in (
            WORKER_WORKFLOW.replace(b"ci-omega-batch.yml", b"another.yml"),
            WORKER_WORKFLOW.replace(b"./.github/workflows/ci-omega-batch.yml",
                                    b"owner/repo/.github/workflows/ci-omega-batch.yml@v1"),
            WORKER_WORKFLOW + b"    outputs: {value: result}\n",
            WORKER_WORKFLOW + b"    concurrency: omega\n",
            WORKER_WORKFLOW + b"    steps: [{run: make check}]\n",
            WORKER_WORKFLOW.replace(b"      fail-fast: false\n", b""),
            WORKER_WORKFLOW.replace(b"fail-fast: false", b"fail-fast: true"),
            WORKER_WORKFLOW.replace(b"fail-fast: false", b"fail-fast: 'false'"),
            WORKER_WORKFLOW.replace(b"fail-fast: false", b"fail-fast: ${{ inputs.fail_fast }}"),
            WORKER_WORKFLOW.replace(b"${{ matrix.batch }}", b"${{ strategy.max-parallel }}"),
            WORKER_WORKFLOW.replace(b"${{ matrix.batch }}", b"${{ strategy['max-parallel'] }}"),
            WORKER_WORKFLOW.replace(b"${{ matrix.batch }}", b"${{ toJSON(StRaTeGy) }}"),
            WORKER_WORKFLOW.replace(b"${{ matrix.batch }}", rb'"${{ \u0073trategy.max-parallel }}"'),
            WORKER_WORKFLOW.replace(b"batch: ${{ matrix.batch }}", b"'${{ strategy.job-index }}': batch"),
            WORKER_WORKFLOW + b"    if: StRaTeGy.max-parallel > 1\n",
            WORKFLOW.replace(b"        run: make check", b"        uses: ./.github/actions/check"),
        ):
            after = before.replace(b"max-parallel: 2", b"max-parallel: 1")
            with self.subTest(before=before), \
                 patch.object(consumer.subprocess, "check_output", side_effect=[before, after]):
                self.assertEqual(consumer.effective_paths([worker], BASE), [worker])

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_operational_max_parallel_changes_only_project_static_limits_in_worker(self):
        worker = ".github/workflows/ci-omega-worker.yml"
        for path in sorted(consumer.OMEGA_WORKFLOWS):
            with self.subTest(path=path), patch.object(
                consumer.subprocess, "check_output", side_effect=[WORKER_WORKFLOW, OPERATIONAL_WORKER]
            ):
                self.assertEqual(consumer.effective_paths([path], BASE), [] if path == worker else [path])

        for after, retain in (
            (WORKER_WORKFLOW.replace(b"      max-parallel: 2\n", b""), False),
            (WORKER_WORKFLOW.replace(b"max-parallel: 2", b"max-parallel: 0"), True),
            (WORKER_WORKFLOW.replace(b"max-parallel: 2", b"max-parallel: '4'"), True),
            (WORKER_WORKFLOW.replace(b"max-parallel: 2", b"max-parallel: ${{ inputs.limit }}"), True),
        ):
            with self.subTest(after=after), \
                 patch.object(consumer.subprocess, "check_output", side_effect=[WORKER_WORKFLOW, after]):
                self.assertEqual(consumer.effective_paths([worker], BASE), [worker] if retain else [])

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_activation_refines_validated_workflows_and_preserves_other_paths(self):
        workflows = sorted(consumer.OMEGA_WORKFLOWS)
        raw = consumer_manifest(workflows)
        for remaining, expected in (
            ([], "skip"),
            (["D5/Direct.lean", "Blueprint/with spaces.md"], "headers"),
            (["D5/Direct.lean", "Meta/omegamath-release.json"], "run"),
        ):
            tail = consumer_manifest(remaining)
            with self.subTest(remaining=remaining), \
                 patch.object(consumer, "classify_manifest", side_effect=["run", expected]) as classify, \
                 patch.object(consumer.subprocess, "check_output",
                              side_effect=operational_edits(workflows)) as blobs, \
                 patch.object(sys, "argv", ["omega-consumer", "--activation", "--changed", "changed", "--base", BASE]), \
                 patch.object(Path, "read_bytes", return_value=raw + tail), patch("builtins.print") as output:
                consumer.main()
                output.assert_called_once_with(expected)
                self.assertEqual(classify.call_args_list, [call(raw + tail), call(tail)])
                self.assertEqual(blobs.call_count, 2 * len(workflows))

        with patch.object(consumer, "classify_manifest", side_effect=["run", "run"]) as classify, \
             patch.object(consumer.subprocess, "check_output",
                          side_effect=[WORKFLOW, OPERATIONAL_WORKFLOW, subprocess.CalledProcessError(1, "git"),
                                       WORKER_WORKFLOW, WORKER_WORKFLOW.replace(b"matrix.batch", b"inputs.batch")]):
            retained = consumer_manifest(workflows[1:])
            self.assertEqual(consumer.manifest_activation(raw, BASE), "run")
            self.assertEqual(classify.call_args_list, [call(raw), call(retained)])

        failure = subprocess.CalledProcessError(1, "classifier")
        with patch.object(consumer, "classify_manifest", side_effect=failure), \
             patch.object(consumer, "effective_paths") as refine:
            with self.assertRaises(subprocess.CalledProcessError):
                consumer.manifest_activation(raw + b"invalid", BASE)
            refine.assert_not_called()
        with patch.object(consumer, "classify_manifest", side_effect=["run", failure]), \
             patch.object(consumer, "effective_paths", return_value=[]):
            self.assertEqual(consumer.manifest_activation(raw, BASE), "run")

        source_only = consumer_manifest(["D5/Direct.lean"])
        with patch.object(consumer, "classify_manifest", return_value="headers") as classify, \
             patch.object(consumer.subprocess, "check_output") as blobs:
            self.assertEqual(consumer.manifest_activation(source_only, BASE), "headers")
            classify.assert_called_once_with(source_only)
            blobs.assert_not_called()

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_operational_workflows_skip_adapter_in_preflight_and_refine_host_impact(self):
        workflows = sorted(consumer.OMEGA_WORKFLOWS)
        edits = operational_edits(workflows)
        manifest = Path("changed")
        source = ["D5/Direct.lean"]
        release = ["Meta/omegamath-release.json"]
        with patch.object(consumer, "portable_adapter") as adapter, \
             patch.object(consumer, "read_changed", return_value=workflows) as read, \
             patch.object(consumer.subprocess, "check_output") as blobs, \
             patch.object(consumer, "activation", return_value="headers") as activation, \
             patch.object(consumer, "host_source_impact", return_value=False) as impact:
            for extra in ([], source, release):
                with self.subTest(extra=extra):
                    read.return_value = workflows + extra
                    blobs.side_effect = edits
                    scope, _, _ = consumer.discover(manifest, BASE, preflight=True)
                    self.assertEqual(scope, {"consumers": [], "verify_release": extra == release})
            self.assertEqual(activation.call_args_list, [call(source)])
            impact.assert_called_once_with(source)
            adapter.assert_not_called()

            read.return_value = workflows + source
            blobs.side_effect = edits
            impact.reset_mock()
            with patch.object(sys, "argv", ["omega-consumer", "--host-impact", "--changed", str(manifest),
                                           "--base", BASE]), patch("builtins.print") as output:
                consumer.main()
            activation.assert_called_with(source)
            impact.assert_called_once_with(source)
            output.assert_called_once_with("false")

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is unavailable")
    def test_independent_workflow_changes_leave_lean_and_release_scope(self):
        before = b"jobs: {omega-consumer: {runs-on: ubuntu-latest}}"
        after = b"jobs: {omega-consumer: {runs-on: ubuntu-latest}, independent: {runs-on: ubuntu-latest}}"
        manifest = Path("changed")
        adapter = Mock()
        adapter.import_graph.return_value = ({}, self.graph)
        adapter.consumers.return_value = self.eligible
        all_consumers = sorted(name for name in self.eligible if consumer.namespace(name) in consumer.CONSUMER_ROOTS)
        for extra, route, selected, verify in (
            ([], "skip", [], False),
            (["D5/Unrelated.lean"], "headers", [], False),
            (["D5/Direct.lean"], "headers", ["D5.Direct", "D5.Inherited", "Reg.Observation", "Trureturing"], False),
            (["src/D5Checks/portable.py"], "run", all_consumers, False),
            (["Meta/omegamath-release.json"], "run", [], True),
        ):
            paths = [consumer.CURRENT_WORKFLOW, *extra]
            with self.subTest(extra=extra), patch.object(consumer, "read_changed", return_value=paths), \
                 patch.object(consumer.subprocess, "check_output", side_effect=[before, after] * 2), \
                 patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")):
                self.assertEqual(consumer.activation(consumer.effective_paths(paths, "a" * 40)), route)
                scope, _, _ = consumer.discover(manifest, "a" * 40)
                self.assertEqual(scope, {"consumers": selected, "verify_release": verify})

    def test_scoped_local_unit_does_not_resolve_lake_for_an_unrelated_change(self):
        with tempfile.TemporaryDirectory() as directory:
            changed = Path(directory) / "changed"
            changed.write_bytes(b"D5/Pure.lean\0")
            with patch.object(consumer, "host_source_impact", return_value=False) as impact, \
                 patch.object(consumer, "portable_adapter") as adapter, \
                 patch.object(sys, "argv", ["omega-consumer", "--changed", str(changed)]):
                consumer.main()
                impact.assert_called_once_with(["D5/Pure.lean"])
                adapter.assert_not_called()

    def test_scribe_makefile_changes_skip_omega(self):
        with patch.object(consumer, "portable_adapter") as adapter:
            for paths in (["Makefile"], ["Makefile", ".config/mise/conf.d/scribe.toml", "Meta/FILEMAP.toml"]):
                with self.subTest(paths=paths), patch.object(consumer, "read_changed", return_value=paths), \
                     patch.object(sys, "argv", ["omega-consumer.py", "--changed", "changed"]):
                    for purpose in ("pull-request", "push"):
                        self.assertEqual(selected_hits(consumer.ROOT, paths, purpose),
                                         {"current": True, "filemap": True, "omega-consumer": False})
                    self.assertEqual(consumer.activation(paths), "skip")
                    with patch.object(consumer.subprocess, "run") as run:
                        consumer.main()
                        run.assert_not_called()
                    adapter.assert_not_called()

    def test_only_affected_reg_modules_on_reg_pin_change(self):
        self.assertEqual(consumer.select(self.graph, self.eligible, ["Reg/lake-manifest.json"]),
                         ["Reg.Observation", "Reg.Separate"])

    def test_package_pin_and_adapter_changes_select_all_consumer_roots(self):
        expected = ["D5.Direct", "D5.Independent", "D5.Inherited", "Reg.Observation", "Reg.Separate", "Trureturing"]
        for paths in (None, ["lake-manifest.json"], ["src/D5Checks/portable.py"],
                      ["Meta/analysis-toolchain/mise.toml"]):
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
            manifest.write_bytes(b"D5/Direct.lean\0Makefile\0")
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
            with patch.dict(os.environ, {"CI_CHANGED_PATHS_FILE": str(changed), "GITHUB_OUTPUT": str(output)}):
                os.environ.pop("OMEGA_SCOPE_FILE", None)
                os.environ.pop("CI_EXPECTED_BASE", None)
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

    def assert_required(self, needs, hits, expected):
        result = subprocess.run(
            ["mise", "-C", "Meta/ci-selected-jobs", "exec", "http:chrono-ci", "--", "chrono-ci", "check-selected-jobs"],
            cwd=consumer.ROOT,
            env=os.environ | {
                "MISE_ACTIVATE_AGGRESSIVE": "1",
                "CHRONO_CI_NEEDS": json.dumps(needs),
                "CHRONO_UNIT_SELECTION": json.dumps(hits),
            },
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        self.assertEqual(result.returncode, expected, result.stdout)

    def test_release_and_shared_inputs_are_registered_for_omega(self):
        # Check host data against independent input examples. Chrono owns the classifier.
        registry = json.loads((consumer.ROOT / "Meta/ci-units.json").read_bytes())
        self.assertIn("omega-consumer", registry["units"])
        self.assertNotIn("omega", registry["units"])
        included, excluded = set(), set()
        section = None
        for line in "\n".join(registry["CI_UNITS"]).splitlines():
            rule = line.strip()
            if not rule or rule.startswith("#"):
                continue
            if rule.startswith("["):
                section = rule
            elif section in {"[*]", "[omega-consumer]"}:
                if rule.startswith("!"):
                    excluded.add(rule[1:])
                else:
                    included.add(rule)
        inputs = consumer.RELEASE_INPUTS | consumer.SHARED
        self.assertFalse(inputs - included)
        self.assertTrue({"D5/*.lean", "Reg/*.lean", "Trureturing.lean", "src/D5Checks/*.py"} <= included)
        for path in sorted(inputs | {"D5/Pure.lean", "Reg/Example.lean", "Trureturing.lean",
                                     "src/D5Checks/pure_mathlib.py"}):
            with self.subTest(path=path):
                self.assertFalse([rule for rule in excluded if fnmatchcase(path, rule)])
        self.assertIn("src/D5Checks/test_*.py", excluded)
        for path in (".github/scripts/test-omega-ci-workers.py", "Blueprint/Example.md"):
            with self.subTest(path=path):
                self.assertFalse([rule for rule in included if fnmatchcase(path, rule)])
        self.assertIn("Meta/omega-worker-artifacts/mise.toml", consumer.SHARED)
        for path in sorted(consumer.SHARED):
            with self.subTest(path=path):
                self.assertEqual(consumer.select(self.graph, self.eligible, [path]),
                                 consumer.select(self.graph, self.eligible, None))

    def test_omega_selection_requires_filemap_and_matching_unit_identity(self):
        with (consumer.ROOT / "Meta/ci-selected-jobs/mise.toml").open("rb") as profile:
            policy = json.loads(tomllib.load(profile)["env"]["CHRONO_JOB_POLICY"])
        self.assertEqual(policy["detector"], "detect")
        self.assertEqual(policy["identity_output"], "unit")
        self.assertIn("chrono-filemap", policy["required"])
        self.assertIn("rust-verification", policy["required"])
        self.assertNotIn("omega-consumer", policy["required"])
        self.assertNotIn("omega-consumer", policy["prerequisites"])
        self.assertFalse({"omega-consumer", "chrono-filemap", "rust-verification"} &
                         set(policy.get("excluded", [])))
        self.assertEqual(policy["prerequisites"]["source"], {
            "unit": "current", "outputs": {"source_status": "accepted", "continuation": "true"}})

    def test_required_rejects_failed_source_after_host_only_hit_is_refined_away(self):
        paths = ["D5/Pure.lean"]
        for purpose in ("pull-request", "push"):
            with self.subTest(purpose=purpose):
                hits = selected_hits(consumer.ROOT, paths, purpose)
                self.assertTrue(hits["omega-consumer"])
                self.assertEqual(consumer.activation(paths), "headers")
                hits["omega-consumer"] = False
                needs = {"detect": {"result": "success"}, "chrono-filemap": {"result": "success"}, "omega-consumer": {"result": "skipped"},
                         "rust-verification": {"result": "success"},
                         "source": {"result": "success", "outputs": {"source_status": "accepted", "continuation": "true"}},
                         "current": {"result": "success", "outputs": {"unit": "current"}},
                         "filemap": {"result": "success", "outputs": {"unit": "filemap"}}}
                for source_status, result, required in (("accepted", "success", 0), ("judge-failed", "failure", 1)):
                    needs["source"]["result"] = result
                    needs["source"]["outputs"]["source_status"] = source_status
                    self.assert_required(needs, hits, required)

    def test_required_rejects_missing_or_unsuccessful_rust_verification(self):
        hits = {"current": False, "filemap": False, "omega-consumer": False}
        needs = {name: {"result": "skipped"} for name in (*hits, "source")}
        needs.update({"detect": {"result": "success"}, "chrono-filemap": {"result": "success"}})
        self.assert_required(needs, hits, 1)
        for result in ("success", "failure", "cancelled", "skipped"):
            with self.subTest(result=result):
                needs["rust-verification"] = {"result": result}
                self.assert_required(needs, hits, 0 if result == "success" else 1)

    def test_release_only_paths_run_just_the_release_verifier(self):
        with tempfile.TemporaryDirectory() as temporary, \
             patch.object(consumer, "portable_adapter") as load_adapter, \
             patch.object(consumer.subprocess, "run") as run:
            root = Path(temporary)
            changed, scope, targets, plan = (root / name for name in ("changed", "scope", "targets", "plan"))
            for path in ("Meta/omegamath-release.json", ".github/scripts/verify-omegamath-release.py"):
                with self.subTest(path=path), patch.dict(os.environ, {"CI_CHANGED_PATHS_FILE": str(changed)}, clear=True), \
                     patch.object(consumer, "read_changed", return_value=[path]):
                    changed.write_bytes(path.encode() + b"\0")
                    run.reset_mock()
                    with patch.object(sys, "argv", ["omega-consumer.py", "--write-scope", str(scope),
                                                   "--cache-targets", str(targets), "--dag-plan", str(plan)]):
                        consumer.main()
                    self.assertEqual(json.loads(scope.read_text()), {"consumers": [], "verify_release": True})
                    self.assertEqual(targets.read_text(), "")
                    planned = json.loads(plan.read_text())
                    self.assertTrue(planned["verify_release"])
                    self.assertEqual(planned["compiler_dag"]["units"], {})
                    run.assert_not_called()
                    with patch.dict(os.environ, {"OMEGA_SCOPE_FILE": str(scope)}), patch.object(sys, "argv", ["omega-consumer.py"]):
                        consumer.main()
                    run.assert_called_once_with(
                        release_verifier(), cwd=consumer.ROOT, check=True,
                        env=os.environ | {"OMEGA_SCOPE_FILE": str(scope), "MISE_ACTIVATE_AGGRESSIVE": "1"},
                    )
                    load_adapter.assert_not_called()

    def test_release_and_backend_checks_run_in_order_and_propagate_release_failure(self):
        adapter = Mock()
        verifier = release_verifier()
        with tempfile.TemporaryDirectory() as temporary, \
             patch.object(consumer, "portable_adapter", return_value=(adapter, "lean")) as load_adapter, \
             patch.object(consumer.subprocess, "run") as run:
            scope = Path(temporary) / "scope"
            names = ["D5.Direct", "Reg.Observation"]
            scope.write_text(json.dumps({"consumers": names, "verify_release": True}))
            with patch.dict(os.environ, {"OMEGA_SCOPE_FILE": str(scope)}, clear=True), patch.object(sys, "argv", ["omega-consumer.py"]):
                failure = subprocess.CalledProcessError(1, verifier)
                run.side_effect = failure
                with self.assertRaises(subprocess.CalledProcessError) as error:
                    consumer.main()
                self.assertIs(error.exception, failure)
                load_adapter.assert_not_called()
                adapter.check.assert_not_called()
                run.assert_called_once_with(verifier, cwd=consumer.ROOT, check=True,
                    env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"})
                run.reset_mock()
                run.side_effect = None
                adapter.check.side_effect = lambda *args, **kwargs: run.assert_called_once_with(
                    verifier, cwd=consumer.ROOT, check=True,
                    env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"})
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


class DagTests(unittest.TestCase):
    def audit_unit(self, name):
        import omega_consumer_dag as dag
        source = name.replace(".", "/") + ".lean"
        row, = dag.unit_rows(consumer.ROOT, "lean", [(source, "a" * 64, ["audit", "both", name, None, {}])])
        return row["fingerprint"], {**row, "kind": "audit", "module": name}

    def collect(self, plan, parts, output, *, error=None):
        result = subprocess.run(
            ["mise", "-C", str(consumer.ROOT / "Meta/omega-official-report"), "exec",
             "http:trureturing-omega-audit-profile", "--", "trureturing-omega-audit-profile",
             "collect-reports", str(plan), str(parts), str(output)],
            capture_output=True, text=True, env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"},
        )
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertRegex(result.stderr, error)

    def test_one_module_per_unit_and_actual_backend_dependencies(self):
        import omega_consumer_dag as dag
        with tempfile.TemporaryDirectory() as workspace:
            root = Path(workspace)
            (root / "Meta").mkdir()
            (root / "Meta/omega-plan-units").symlink_to(consumer.ROOT / "Meta/omega-plan-units", target_is_directory=True)
            graph = {"OmegaInit.A": set(), "D5.A": {"OmegaInit.A"}, "Reg.B": {"D5.A", "D5.Parent"},
                     "D5.Leaf": {"Mathlib.Fake"}, "D5.Parent": {"D5.Leaf"},
                     "OmegaChecks.InitPort.Hosted": set(), "OmegaChecks.Certificate": set(),
                     "OmegaChecks.Plugin": {"OmegaChecks.Certificate"}, "OmegaChecks.Audit": {"OmegaChecks.Certificate"}}
            graphs = {backend: dict(graph) for backend in ("product", "strict", "reference")}
            graphs["reference"]["D5.A"] = {"OmegaInit.A", "OmegaChecks.Certificate"}
            sources = {}
            for backend in graphs:
                sources[backend] = {}
                for n in graph:
                    path = root / f"{backend}.{n}.lean"
                    path.write_text(n)
                    sources[backend][n] = path
            for backend in graphs:
                for name in ("OmegaChecks.Certificate", "D5.Leaf", "D5.Parent", "D5.A"):
                    sources[backend][name] = sources["product"][name]
            result = dag.build({"consumers": ["Reg.B"], "verify_release": True}, sources, graphs,
                               mixed={"Reg.B"}, certificates=["OmegaChecks.Certificate"],
                               toolchain="lean", context={}, root=root,
                               strict_needs=[("OmegaChecks.Plugin", "shared")])
            units = result["compiler_dag"]["units"]
            by = {(v["kind"], v["backend"], v["module"]): key for key,v in units.items()}
            self.assertTrue(all(v["members"] == [v["module"]] for v in units.values()))
            self.assertEqual(result["report_modules"], ["D5.A", "D5.Leaf", "D5.Parent", "Reg.B"])
            for backend in ("strict", "reference"):
                for name in ("D5.Leaf", "D5.Parent"):
                    target = units[by["compile", backend, name]]
                    self.assertEqual(target["seed_from"], by["compile", "product", name])
                    self.assertTrue(target["select_backend"])
                self.assertNotIn("seed_from", units[by["compile", backend, "D5.A"]])
            audit = units[by["audit", "both", "Reg.B"]]
            self.assertIn(by["tool", "product", "OmegaChecks.Audit"], audit["deps"])
            self.assertEqual(audit["comparisons"], ["hosted"])
            self.assertEqual(audit["owners"], ["D5.A", "D5.Leaf", "D5.Parent", "Reg.B"])
            self.assertEqual(units[by["audit", "both", "D5.Leaf"]]["owners"], ["D5.Leaf"])
            self.assertEqual(units[by["audit", "both", "OmegaInit.A"]]["owners"], [])
            self.assertEqual(units[by["audit", "both", "D5.A"]]["comparisons"], ["strict", "hosted"])
            self.assertTrue(units[by["audit", "both", "OmegaInit.A"]]["basis_only"])
            self.assertIn(by["compile", "hosted", "Reg.B"], audit["deps"])
            self.assertIn(by["compile", "reference", "OmegaChecks.Certificate"], audit["deps"])
            self.assertNotIn(("compile", "strict", "Reg.B"), by)
            projection = by["projection", "hosted", "OmegaChecks.InitPort.Hosted"]
            self.assertIn(by["compile", "strict", "OmegaInit.A"], units[projection]["deps"])
            self.assertIn(projection, units[by["compile", "hosted", "D5.A"]]["deps"])
            plugin = by["compile", "strict", "OmegaChecks.Plugin"]
            self.assertEqual(units[plugin]["facet"], "shared")
            reference = units[by["compile", "reference", "OmegaChecks.Certificate"]]
            strict = by["compile", "strict", "OmegaChecks.Certificate"]
            self.assertEqual(reference["seed_from"], strict)
            self.assertFalse(reference["select_backend"])
            self.assertNotIn("seed_from", units[strict])
            self.assertNotIn(by["compile", "product", "OmegaChecks.Certificate"], reference["deps"])
            self.assertIn(plugin, units[by["compile", "strict", "OmegaInit.A"]]["deps"])

    def test_collect_keeps_equation_names_emitted_by_different_modules(self):
        import hashlib
        with tempfile.TemporaryDirectory() as workspace:
            root = Path(workspace)
            names = ["D5.A", "D5.B"]
            units, receipts = {}, {}
            part = root / "parts/0"
            (part / "audits").mkdir(parents=True)
            expected = []
            for name in names:
                key, unit = self.audit_unit(name)
                units[key] = unit
                row = {"module": name, "name": "Shared.f.eq_1", "axioms": ["propext"]}
                expected.append(row)
                report = {"backend": "mathlib", "consumerModules": [name], "declarations": [row],
                          "mathlibOnly": {name: [name]}}
                data = json.dumps(report).encode()
                (part / "audits" / (key + ".json")).write_bytes(data)
                receipts[key] = {**unit, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                                 "cache_id": key, "outcome": "audit"}
            plan = root / "plan.json"
            plan.write_text(json.dumps({"selected": names, "report_modules": names,
                                        "compiler_dag": {"units": units}}))
            (part / "result.json").write_text(json.dumps(receipts))
            out = root / "out.json"
            self.collect(plan, root / "parts", out)
            self.assertEqual(json.loads(out.read_bytes())["declarations"], expected)
            report["declarations"].append({**row, "axioms": []})
            data = json.dumps(report).encode()
            (part / "audits" / (key + ".json")).write_bytes(data)
            receipts[key].update(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
            (part / "result.json").write_text(json.dumps(receipts))
            self.collect(plan, root / "parts", out, error="inconsistent official axiom measurement")

    def test_collect_only_verified_complete_unit_reports(self):
        import hashlib
        with tempfile.TemporaryDirectory() as workspace:
            root = Path(workspace)
            key, unit = self.audit_unit("D5.A")
            plan = {"selected": ["D5.A"], "report_modules": ["D5.A"],
                    "compiler_dag": {"units": {key: unit}}}
            (root / "plan.json").write_text(json.dumps(plan))
            part = root / "parts/0"
            (part / "audits").mkdir(parents=True)
            output = root / "out.json"
            report = {"backend": "mathlib", "consumerModules": ["D5.A"], "declarations": [],
                      "mathlibOnly": {"D5.A": ["D5.A"]}}
            data = json.dumps(report).encode()
            (part / "audits" / (key + ".json")).write_bytes(data)
            receipt = {**unit, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                       "cache_id": key, "outcome": "audit"}
            (part / "result.json").write_text(json.dumps({key: receipt}))
            self.collect(root / "plan.json", root / "parts", output)
            self.assertEqual(json.loads(output.read_bytes()), report)
            (part / "audits" / (key + ".json")).write_bytes(data + b" ")
            self.collect(root / "plan.json", root / "parts", output, error="digest")
            (part / "result.json").write_text("{}")
            self.collect(root / "plan.json", root / "parts", output, error="missing")


if __name__ == "__main__":
    unittest.main()
