"""Check cross-runner cuts and scoped producer receipts."""
from collections import Counter
import importlib
import json
import os
import subprocess
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

workers = importlib.import_module("omega-ci-workers")
ROOT = Path(__file__).resolve().parents[2]
from omega_test_selection import selected_hits


def key(index):
    return f"{index:064x}"


def unit(index, parents):
    unit_id = key(index)
    mod = f"D5.Example{index}"
    return unit_id, {"key": unit_id, "kind": "compile", "backend": "product", "deps": list(map(key, parents)), "rank": 1,
                     "asset": f"u-{unit_id}", "fingerprint": unit_id, "artifact_kind": "compiler",
                     "module": mod, "members": [mod]}


class WorkerTests(unittest.TestCase):
    def setUp(self):
        self.dir = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.plan = self.dir / "plan.json"
        self.parts = self.dir / "parts"
        self.parts.mkdir()
        self.enterContext(patch.dict(os.environ, {
            "GITHUB_SHA": "a" * 40, "GITHUB_RUN_ID": "641", "GITHUB_RUN_ATTEMPT": "2",
            "GITHUB_REPOSITORY": "owner/repo", "OMEGA_PLAN_ARTIFACT": "omega-consumer-plan-2", "GITHUB_OUTPUT": str(self.dir / "output"),
        }))

    def write_plan(self, units):
        self.units = dict(units)
        workers.dump(self.plan, {"verify_release": True, "compiler_dag": {"units": self.units}})
        workers.publish_plan(self.plan)
        return workers.compiler.read(self.dir / "workers.json")

    def write_charge(self, batch, limit, left):
        root = self.dir / "usage" / batch
        root.mkdir(parents=True, exist_ok=True)
        budget = self.dir / "timer"
        budget.write_text(str(left))
        allocation = self.dir / "allocation"
        allocation.write_text(str(limit))
        workers.save_usage(self.plan, batch, budget, allocation, root / "usage.json")
        return root / "usage.json"

    def test_charge_forwards_the_worker_and_preserves_failure(self):
        timer, allocation = self.dir / "timer", self.dir / "allocation"
        destination = self.dir / "usage.json"
        destination.write_bytes(b"prior receipt")
        refused = subprocess.CalledProcessError(2, ["charge"], stderr=b"invalid remaining time")
        with (patch.dict(os.environ, {"GITHUB_RUN_ATTEMPT": "3"}, clear=True),
              patch.object(workers.subprocess, "run", side_effect=refused) as charge,
              self.assertRaises(subprocess.CalledProcessError) as failure):
            workers.save_usage(self.plan, "1-2", timer, allocation, destination)
        self.assertIs(failure.exception, refused)
        charge.assert_called_once_with(
            ["mise", "-C", str(ROOT / "Meta/omega-worker-charge"), "exec",
             "http:trureturing-omega-audit-profile", "http:chrono-ci", "--",
             "trureturing-omega-audit-profile", "charge", self.plan.resolve(), "1-2",
             timer.resolve(), allocation.resolve(), destination.resolve()],
            env={"GITHUB_RUN_ATTEMPT": "3", "MISE_ACTIVATE_AGGRESSIVE": "1"}, check=True,
        )
        self.assertEqual(destination.read_bytes(), b"prior receipt")

    def test_refused_allowance_stops_before_assignment(self):
        workers.dump(self.plan, {"compiler_dag": {"units": dict([unit(0, [])])}})
        workers.dump(self.dir / "workers.json", {"2-1": {"keys": [key(0)], "inputs": []}})
        usage, destination = self.dir / "usage", self.dir / "assignment"
        refused = subprocess.CalledProcessError(2, ["prepare-allowance"], stderr=b"missing charges")
        with (patch.dict(os.environ, {"GITHUB_RUN_ATTEMPT": "3"}, clear=True),
              patch.object(workers.subprocess, "check_output", side_effect=refused) as allowance,
              patch.object(workers.subprocess, "run") as environment,
              patch.object(workers, "complete") as receipts,
              self.assertRaises(subprocess.CalledProcessError) as failure):
            workers.prepare(self.plan, "2-1", self.parts, destination, usage=usage)
        self.assertIs(failure.exception, refused)
        allowance.assert_called_once_with(
            ["mise", "-C", str(ROOT / "Meta/omega-prepare-allowance"), "exec",
             "http:trureturing-omega-audit-profile", "http:chrono-ci", "--",
             "trureturing-omega-audit-profile", "prepare-allowance", self.plan.resolve(), "2-1", usage.resolve()],
            env={"GITHUB_RUN_ATTEMPT": "3", "MISE_ACTIVATE_AGGRESSIVE": "1"},
        )
        receipts.assert_not_called()
        environment.assert_not_called()
        self.assertFalse(destination.exists())

    def test_collect_requires_final_balance_before_verifying_nonempty_results(self):
        args = ["workers", "collect", str(self.plan), str(self.parts)]
        workers.dump(self.dir / "workers.json", {"1-2": {"seconds": 61}})
        refused = subprocess.CalledProcessError(2, ["final-balance"], stderr=b"invalid charge")
        with (patch.dict(os.environ, {"GITHUB_RUN_ATTEMPT": "3"}, clear=True),
              patch.object(sys, "argv", args),
              patch.object(workers.subprocess, "check_output", side_effect=refused) as balance,
              patch.object(workers.subprocess, "run") as verify,
              patch("builtins.print") as output):
            with self.assertRaises(subprocess.CalledProcessError) as failure:
                workers.main()
            self.assertIs(failure.exception, refused)
            verify.assert_not_called()
            output.assert_not_called()
            balance.assert_called_once_with(
                ["mise", "-C", str(ROOT / "Meta/omega-final-balance"), "exec",
                 "http:trureturing-omega-audit-profile", "http:chrono-ci", "--",
                 "trureturing-omega-audit-profile", "final-balance", self.plan.resolve(), self.parts.resolve()],
                text=True, env={"GITHUB_RUN_ATTEMPT": "3", "MISE_ACTIVATE_AGGRESSIVE": "1"},
            )
            balance.side_effect = None
            balance.return_value = "0\n"
            workers.main()
            output.assert_called_once_with("Omega compute remaining after all workers: 0s")
            verify.assert_called_once_with(
                ["mise", "-C", str(ROOT / "Meta/omega-result-collection"), "exec",
                 "http:trureturing-omega-audit-profile", "http:chrono-ci", "--",
                 "trureturing-omega-audit-profile", "verify-results", self.plan.resolve(), self.parts.resolve()],
                env={"GITHUB_RUN_ATTEMPT": "3", "MISE_ACTIVATE_AGGRESSIVE": "1"}, check=True,
            )
            balance.return_value = "17\n"
            workers.main()
            output.assert_called_with("Omega compute remaining after all workers: 17s")
            self.assertEqual(output.call_count, 2)
            output.reset_mock()
            workers.dump(self.dir / "workers.json", {})
            workers.main()
            self.assertEqual(balance.call_count, 3)
            self.assertEqual(verify.call_count, 3)
            output.assert_not_called()

    def test_deferred_worker_receives_the_verified_allowance_on_retry(self):
        workers.dump(self.plan, {"compiler_dag": {"units": dict(unit(i, []) for i in range(40))}})
        groups = [[[key(i) for i in range(12)], [key(i) for i in range(12, 24)], [key(24)]],
                  [[key(25)], [key(26)]], [[key(i) for i in range(27, 39)], [key(39)]]]
        allocation = {}
        for wave, limits in enumerate(((1540, 1540, 599), (599, 599), (1540, 600))):
            for slot, seconds in enumerate(limits):
                allocation[f"{wave}-{slot}"] = dict(wave=wave, keys=groups[wave][slot], seconds=seconds)
        allocation["0-0"]["deferred"] = allocation["2-0"]["deferred"] = True
        with (patch.object(workers, "batches", return_value=groups),
              patch.object(workers.subprocess, "check_output", return_value=json.dumps(allocation).encode()) as run):
            workers.publish_plan(self.plan, 7017)
        self.assertEqual(run.call_args.args[0][-3:], ["allocate", str(self.plan.resolve()), "7017"])
        self.assertEqual(json.loads(run.call_args.kwargs["input"]), groups)
        assignments = workers.compiler.read(self.dir / "workers.json")
        fields = dict(line.split("=", 1) for line in (self.dir / "output").read_text().splitlines())
        self.assertEqual(json.loads(fields["wave0"]),
                         {"peers": {"include": [{"batch": "0-1"}, {"batch": "0-2"}]}, "tail": "0-0"})
        self.assertEqual(json.loads(fields["wave1"])["tail"], "")
        with patch.dict(os.environ, GITHUB_RUN_ATTEMPT="3"):
            tail = assignments["0-0"]["keys"]
            responses = [b"6543\n", b"[[]]", json.dumps([["units", tail]]).encode()]
            with (patch.object(workers.compiler, "ready_publisher", return_value="/mock/publisher"),
                  patch.object(workers.subprocess, "check_output", side_effect=responses) as query,
                  patch.object(workers.subprocess, "run") as environment):
                workers.prepare(self.plan, "0-0", self.parts, self.dir / "tail", usage=self.dir / "usage")
            self.assertEqual(query.call_args_list[0].args[0][-4:],
                             ["prepare-allowance", self.plan.resolve(), "0-0", (self.dir / "usage").resolve()])
            self.assertEqual([c.args[0][1] for c in query.call_args_list[1:]],
                             ["compiler-receipt-scopes", "ready-compiler-batches"])
            self.assertEqual(environment.call_args.args[0][-5:],
                             ["worker-environment", self.plan, self.dir / "tail/assignment.json",
                              "6543", self.dir / "tail/targets.txt"])
            self.assertTrue(environment.call_args.kwargs["check"])
            self.assertEqual((self.dir / "tail/allowance").read_text(), "6543")
            self.assertCountEqual(workers.compiler.read(self.dir / "tail/assignment.json"), tail)

    def test_worker_plan_carries_receipt_inputs_and_deferred_stage(self):
        units = dict([unit(0, []), unit(1, []), unit(2, [0]), unit(3, [2, 1])])
        workers.dump(self.plan, {"compiler_dag": {"units": units}})
        groups = [[[key(0)], [key(1)]], [[key(2)]], [[key(3)]]]
        allocation = {
            "0-1": {"wave": 0, "keys": [key(1)]},
            "0-0": {"wave": 0, "keys": [key(0)], "deferred": True},
            "1-0": {"wave": 1, "keys": [key(2)]},
            "2-0": {"wave": 2, "keys": [key(3)], "audit_stage": 1},
        }
        with (patch.object(workers, "batches", return_value=groups),
              patch.object(workers.subprocess, "check_output", return_value=json.dumps(allocation).encode()) as run):
            workers.publish_plan(self.plan)
        self.assertEqual(run.call_args.args[0][-3:], ["allocate", str(self.plan.resolve()), "7200"])
        self.assertEqual(json.loads(run.call_args.kwargs["input"]), groups)
        published = workers.compiler.read(self.dir / "workers.json")
        self.assertEqual(list(published), ["0-0", "0-1", "1-0", "2-0"])
        self.assertEqual([row["inputs"] for row in published.values()], [[], [], ["0-0"], ["0-0", "0-1", "1-0"]])
        self.assertTrue(published["0-0"]["deferred"])
        self.assertEqual(published["2-0"]["audit_stage"], 1)

    def test_allocator_failure_publishes_no_worker_inputs(self):
        workers.dump(self.plan, {"compiler_dag": {"units": {}}})
        error = subprocess.CalledProcessError(1, ["mise"], stderr=b"allocation refused")
        with (patch.object(workers.subprocess, "check_output", side_effect=error),
              self.assertRaises(subprocess.CalledProcessError) as failed):
            workers.publish_plan(self.plan)
        self.assertIs(failed.exception, error)
        for name in ("workers.json", "origin.json", "output"):
            self.assertFalse((self.dir / name).exists(), name)

    def publish_final_wave(self, rows, groups, seconds, allocation):
        units = dict(rows)
        workers.dump(self.plan, {"compiler_dag": {"units": units}})
        waves = [[], [], groups]
        with (patch.object(workers, "batches", return_value=waves) as batches,
              patch.object(workers.subprocess, "check_output", return_value=json.dumps(allocation).encode()) as run):
            workers.publish_plan(self.plan, seconds)
        batches.assert_called_once_with(units)
        run.assert_called_once_with(
            ["mise", "-C", str(ROOT / "Meta/omega-audit-profile"), "exec",
             "http:trureturing-omega-audit-profile", "http:chrono-ci", "--",
             "trureturing-omega-audit-profile", "allocate", str(self.plan.resolve()), str(seconds)],
            input=json.dumps(waves).encode(), env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"})
        published = workers.compiler.read(self.dir / "workers.json")
        self.assertEqual(published, {batch: dict(row, inputs=[], exports=[]) for batch, row in allocation.items()})
        fields = dict(line.split("=", 1) for line in (self.dir / "output").read_text().splitlines())
        self.assertEqual([fields[f"used{i}"] for i in range(3)], ["false", "false", "true"])
        return json.loads(fields["wave2"])

    def test_final_wave_preserves_allocated_seconds_and_peers(self):
        rows = [unit(i, []) for i in range(4)]
        for _, row in rows[2:]:
            row.update(kind="audit", owners=["D5.A", "D5.B"], basis=["OmegaInit.Core"],
                       comparisons=["strict", "hosted"])
        groups = [[key(0), key(1)], [key(2), key(3)]]
        matrix = self.publish_final_wave(rows, groups, 1200, {
            "2-0": dict(wave=2, keys=groups[0], seconds=282),
            "2-1": dict(wave=2, keys=groups[1], seconds=918),
        })
        self.assertEqual(matrix, {"peers": {"include": [{"batch": "2-0"}, {"batch": "2-1"}]}, "tail": ""})

    def test_two_heavy_worker_profiles_take_the_final_surplus(self):
        rows = [unit(i, []) for i in range(13)]
        for i, namespace in [(10, "D5"), (11, "Reg")]:
            rows[i][1].update(kind="audit", backend="both", module=f"{namespace}.Example{i}",
                              owners=[f"{namespace}.Owner{j}" for j in range(65)],
                              basis=[], comparisons=["strict", "hosted"])
        self.write_plan(rows)
        groups = [[key(i) for i in range(10)], [key(10), key(11)], [key(12)]]
        with patch.object(workers, "batches", return_value=[[], [], groups]):
            workers.publish_plan(self.plan, 5000)
            assignments = workers.compiler.read(self.dir / "workers.json")
            self.assertEqual(workers.phase(assignments["2-0"]), (2, 2))
            self.assertEqual(workers.phase(assignments["2-1"]), (2, 3))
            self.assertEqual(sum(group["seconds"] for group in assignments.values()), 5000)
            fields = dict(line.split("=", 1) for line in (self.dir / "output").read_text().splitlines())
            matrix = json.loads(fields["wave2"])
            self.assertEqual(matrix["tail"], "2-1")
            self.assertEqual(matrix["large_audits"]["include"], [{"batch": "2-0"}])
            self.assertEqual(matrix["peers"]["include"], [{"batch": "2-2"}])
            # Both audits now run in a single workspace. The connected group keeps the tail.
            self.units[key(11)]["module"] = "D5.Example11"
            workers.dump(self.plan, {"compiler_dag": {"units": self.units}})
            self.assertEqual(workers.phase(workers.layout(self.plan)["2-0"]), (2, 3))

    def test_hosted_audits_publish_the_allocated_stages(self):
        rows = [unit(i, []) for i in range(4)]
        for slot, size in [(1, 39), (3, 70)]:
            rows[slot][1].update(kind="audit", owners=[f"D5.Owner{i}" for i in range(size)],
                                 basis=[], comparisons=["strict", "hosted"])
        groups = [[key(i)] for i in range(4)]
        matrix = self.publish_final_wave(rows, groups, 7200, {
            "2-0": dict(wave=2, keys=groups[0], seconds=42),
            "2-1": dict(wave=2, keys=groups[1], seconds=2558, audit_stage=1),
            "2-2": dict(wave=2, keys=groups[2], seconds=43),
            "2-3": dict(wave=2, keys=groups[3], seconds=4557, audit_stage=2),
        })
        self.assertEqual(matrix["tail"], "")
        self.assertEqual(matrix["peers"], {"include": [{"batch": "2-0"}, {"batch": "2-2"}]})
        self.assertEqual(matrix["audits"], {"include": [{"batch": "2-1"}]})
        self.assertEqual(matrix["large_audits"], {"include": [{"batch": "2-3"}]})

    def test_empty_plan_schedules_no_worker(self):
        workers.dump(self.plan, {"verify_release": True, "compiler_dag": {"units": {}}})
        with patch.object(sys, "argv", ["workers", "plan", str(self.plan), "--remaining", "0.988"]):
            workers.main()
        self.assertEqual(workers.compiler.read(self.dir / "workers.json"), {})
        fields = dict(line.split("=", 1) for line in (self.dir / "output").read_text().splitlines())
        for wave in range(3):
            self.assertEqual(fields[f"used{wave}"], "false")
            self.assertEqual(json.loads(fields[f"wave{wave}"]), {"peers": {"include": []}, "tail": ""})
        with patch.object(sys, "argv", ["workers", "collect", str(self.plan), str(self.parts)]):
            workers.main()

    def test_empty_plan_still_validates_time_and_workers_need_whole_seconds(self):
        self.write_plan([])
        for seconds in (0, -0.5, 7200.5, float("inf"), float("nan")):
            with self.subTest(seconds=seconds), self.assertRaises(subprocess.CalledProcessError):
                workers.layout(self.plan, seconds)
        self.write_plan([unit(1, [])])
        with self.assertRaises(subprocess.CalledProcessError):
            workers.layout(self.plan, 0.988)
        seconds = workers.layout(self.plan, 1.988)["0-0"]["seconds"]
        self.assertIs(type(seconds), int)
        self.assertEqual(seconds, 1)

    def test_product_and_checkpoint_changes_select_the_required_unit(self):
        paths = {
            "Meta/compiler-ready/mise.toml": True,
            "Meta/omega-product-restore/mise.toml": True,
            ".github/actions/lean-compile-checkpoint/action.yml": True,
            ".github/actions/lean-compile-checkpoint/run.mjs": True,
            ".github/scripts/test-omega-current-products.py": False,
        }
        for purpose in ("pull-request", "push"):
            for path, expected in paths.items():
                with self.subTest(path=path, purpose=purpose):
                    self.assertEqual(selected_hits(ROOT, [path], purpose)["omega-consumer"], expected)

    def test_small_plan_uses_one_runner(self):
        units = [unit(1, []), unit(2, [1])]
        layout = self.write_plan(units)
        self.assertEqual(list(layout), ["0-0"])
        self.assertEqual(layout["0-0"]["seconds"], 7200)
        self.assertEqual(layout["0-0"]["keys"], list(dict(units)))

    def test_reference_worker_with_only_upstream_modules_uses_the_cache(self):
        key_id, row = unit(0, [])
        row.update(backend="reference", module="OmegaInit.Core", members=["OmegaInit.Core"])
        self.write_plan([(key_id, row)])
        workers.prepare(self.plan, "0-0", self.parts, self.dir / "assigned", usage=self.dir / "usage")
        outputs = (self.dir / "output").read_text().splitlines()
        self.assertIn("use-omega-cache=true", outputs)
        self.assertFalse(any(line.startswith("targets-file=") for line in outputs))

    def test_wide_graph_shares_prerequisites_across_real_runners(self):
        leaves = range(1, 130)
        units = [unit(0, []), *(unit(i, [0]) for i in leaves), unit(130, leaves)]
        layout = self.write_plan(units)
        self.assertEqual(sum(item["seconds"] for item in layout.values()), 7200)
        owners = {k: batch for batch, item in layout.items() for k in item["keys"]}
        self.assertEqual(Counter(k for item in layout.values() for k in item["keys"]), Counter(owners.keys()))
        self.assertGreater(len({owners[key(i)] for i in leaves}), 4)
        for i in leaves:
            self.assertLess(layout[owners[key(0)]]["wave"], layout[owners[key(i)]]["wave"])
            self.assertLess(layout[owners[key(i)]]["wave"], layout[owners[key(130)]]["wave"])

    def test_unused_batches_do_not_publish_receipts(self):
        # Two independent fanouts reach independent joins. Their inputs cannot mix.
        groups = [(0, range(1, 130), 130), (131, range(132, 261), 261)]
        units = []
        for source, middle, join in groups:
            units.extend([unit(source, []), *(unit(i, [source]) for i in middle), unit(join, middle)])
        self.write_plan(units)
        layout = workers.layout(self.plan, seconds=6839)
        self.assertEqual(sum(item["seconds"] for item in layout.values()), 6839)
        for batch, item in layout.items():
            for predecessor in item["inputs"]:
                self.assertLess(layout[predecessor]["wave"], item["wave"])
        final = [batch for batch, item in layout.items() if item["wave"] == 2]
        self.assertTrue(final)
        self.assertTrue(all(not layout[batch]["exports"] for batch in final))
        # Every foreign direct dependency and all of its ancestors are exported.
        owner = {key: batch for batch, item in layout.items() for key in item["keys"]}
        needed = set()
        for child, node in dict(units).items():
            needed.update(dep for dep in node["deps"] if owner[child] != owner[dep])
        frontier = list(needed)
        while frontier:
            deps = set(dict(units)[frontier.pop()]["deps"]) - needed
            needed.update(deps)
            frontier.extend(deps)
        self.assertEqual({k for item in layout.values() for k in item["exports"]}, needed)
        self.assertFalse(any(batch in item["inputs"] for batch in final for item in layout.values()))
        with self.assertRaises(subprocess.CalledProcessError):
            workers.layout(self.plan, seconds=0)

    def test_external_linked_tool_keeps_compiler_receipts_without_exporting_unused_blobs(self):
        modules = dict([unit(0, []), unit(1, [0]), unit(2, [1]), unit(3, [2, 0])])
        modules[key(2)]["kind"] = "tool"
        modules[key(3)]["kind"] = "audit"
        self.write_plan(modules.items())
        # Compiler 0 is also imported independently by the audit.
        waves = [[[key(0), key(1), key(2)]], [[key(3)]], []]
        with patch.object(workers, "batches", return_value=waves):
            result = workers.layout(self.plan)
        self.assertEqual(result["1-0"]["inputs"], ["0-0"])
        self.assertEqual(result["0-0"]["exports"], [key(0), key(2)])
        # Linking on a different runner must still receive both compiler inputs.
        waves = [[[key(0), key(1)]], [[key(2)]], [[key(3)]]]
        with patch.object(workers, "batches", return_value=waves):
            result = workers.layout(self.plan)
        self.assertEqual(result["0-0"]["exports"], [key(0), key(1)])
        self.assertEqual(result["1-0"]["exports"], [key(2)])

    def test_sealed_result_still_requires_a_valid_compiler_receipt(self):
        layout = self.write_plan([unit(0, [])])
        first = self.parts / "0-0"
        first.mkdir()
        rows = {key(0): dict(self.units[key(0)], bytes=1 << 64, sha256="7"*64, version="1")}
        workers.dump(first / "result.json", rows)
        workers.seal(self.plan, "0-0", first / "result.json")
        with self.assertRaisesRegex(ValueError, "receipt"):
            workers.complete(self.plan, layout, self.parts, ["0-0"])

    def test_assignment_only_receives_verified_ancestors_and_seals_exact_results(self):
        self.write_plan([unit(0, []), unit(1, []), unit(2, [0]), unit(3, [2])])
        layout = {"0-0": {"wave": 0, "keys": [key(0), key(1)], "inputs": [], "exports": [key(0)], "seconds": 3600},
                  "1-0": {"wave": 1, "keys": [key(2), key(3)], "inputs": ["0-0"], "exports": [], "seconds": 3600}}
        workers.dump(self.dir / "workers.json", layout)
        first = self.parts / "0-0"
        first.mkdir()
        rows = {k: dict(self.units[k], bytes=10, sha256="7"*64, version="1") for k in layout['0-0']['keys']}
        workers.dump(first / "result.json", rows)
        workers.seal(self.plan, "0-0", first / "result.json")
        dest = self.dir / "assignment"
        self.write_charge("0-0", 7200, 6800.7)
        workers.prepare(self.plan, "1-0", self.parts, dest, usage=self.dir / "usage")
        self.assertEqual((dest / "allowance").read_text(), "6800")
        self.assertEqual(workers.compiler.read(dest / "assignment.json"), [key(2), key(3)])
        self.assertEqual(workers.compiler.read(dest / "receipts.json"), {key(0): rows[key(0)]})
        with patch.dict(os.environ, GITHUB_RUN_ATTEMPT="3"):
            self.assertEqual(workers.complete(self.plan, layout, self.parts, ["0-0"]), rows)
            # A completely replanned attempt cannot adopt results from the old plan.
            workers.publish_plan(self.plan)
            with patch.dict(os.environ, OMEGA_PLAN_ARTIFACT="omega-consumer-plan-3"):
                with self.assertRaisesRegex(ValueError, "does not match"):
                    workers.complete(self.plan, layout, self.parts, ["0-0"])
        workers.publish_plan(self.plan)
        workers.dump(self.dir / "workers.json", layout)
        with patch.dict(os.environ, OMEGA_PLAN_ARTIFACT="omega-consumer-plan-1"):
            with self.assertRaisesRegex(ValueError, "selected artifact"):
                workers.complete(self.plan, layout, self.parts, ["0-0"])
        with patch.dict(os.environ, GITHUB_SHA="b" * 40):
            with self.assertRaisesRegex(ValueError, "selected artifact"):
                workers.complete(self.plan, layout, self.parts, ["0-0"])
        with patch.dict(os.environ, GITHUB_RUN_ATTEMPT="3"):
            workers.seal(self.plan, "0-0", first / "result.json")
        with self.assertRaisesRegex(ValueError, "does not match"):
            workers.complete(self.plan, layout, self.parts, ["0-0"])
        workers.seal(self.plan, "0-0", first / "result.json")
        rows[key(0)]["version"] = "different"
        workers.dump(first / "result.json", rows)
        with self.assertRaisesRegex(ValueError, "does not match"):
            workers.complete(self.plan, layout, self.parts, ["0-0"])
        del rows[key(1)]
        workers.dump(first / "result.json", rows)
        with self.assertRaises(subprocess.CalledProcessError):
            workers.seal(self.plan, "0-0", first / "result.json")

    def test_group_order_preserves_alternating_workspace_dependencies(self):
        units = dict([unit(0, []), unit(1, [0]), unit(2, [1]), unit(3, []), unit(4, [3])])
        for index in (1, 4):
            units[key(index)]["backend"] = "reference"
        keys = [key(i) for i in range(5)]
        order = workers.profile_order(units, keys)
        self.assertCountEqual(order, keys)
        for child in order:
            for parent in units[child]["deps"]:
                self.assertLess(order.index(parent), order.index(child))
        units[key(2)]["deps"] = []
        order = workers.profile_order(units, keys)
        self.assertEqual([units[k]["backend"] for k in order], ["product"] * 3 + ["reference"] * 2)

    def test_missing_dependencies_and_incomplete_earlier_waves_fail(self):
        with self.assertRaisesRegex(ValueError, "omits a prerequisite"):
            self.write_plan([unit(1, [0])])
        layout = self.write_plan([unit(1, [])])
        with self.assertRaisesRegex(ValueError, "result group mismatch"):
            workers.complete(self.plan, layout, self.parts, layout)


if __name__ == '__main__':
    unittest.main()
