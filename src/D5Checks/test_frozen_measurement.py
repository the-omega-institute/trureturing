"""Exercise paired frozen dependencies against compiled portable modules.

Run with the project-scoped reportInspector already built:
    python3 -B src/D5Checks/test_frozen_measurement.py
"""
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import portable


GUARDED_WALL = "D5.S0.Computability.GuardedWall"
PURE_MATHLIB = "D5.S0.Automata.FernauRystsovIntermediateReset"
MATHLIB_ONLY = "D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap"
OFFICIAL = "D5.S0.Computability.KernelComponentPayload"
PRIVATE_INDUCTIVE = "D5.S0.Computability.ConditionalComplexityFloor"
TETRAHEDRON = "D5.S3.Quantum.AURICOmega.RationalBlochTetrahedron"


class FrozenMeasurement(unittest.TestCase):
    def test_comparison_groups_keep_raw_omega_separate_from_official_init(self):
        graph = {"OmegaInit.Prelude": set(), "OmegaInit.Unused": {"OmegaInit.Prelude"},
                 "D5.Shared": set(), "D5.Official": {"D5.Shared", "Mathlib.Foo"},
                 "OmegaMath.SnocList": {"OmegaInit.Prelude"},
                 "D5.Mixed": {"D5.Official", "OmegaMath.SnocList"}}
        names = ["D5.Shared", "D5.Official", "OmegaMath.SnocList", "D5.Mixed"]
        ports = ["OmegaInit.Prelude", "OmegaInit.Unused"]
        raw, official, hosted = portable.comparison_groups(graph, names, ports, {"D5.Mixed"})
        self.assertEqual((raw.clients, raw.ports, raw.hosted), (["D5.Shared", "OmegaMath.SnocList"], ports, False))
        self.assertEqual((official.clients, official.ports, official.hosted), (["D5.Shared", "D5.Official"], [], False))
        self.assertEqual((hosted.clients, hosted.ports, hosted.hosted), (names, ["OmegaInit.Prelude"], True))
        self.assertEqual([g.owners for g in (raw, official, hosted)],
                         [{"D5.Shared", "OmegaMath.SnocList"}, {"D5.Official"}, {"D5.Mixed"}])
        standalone, = portable.comparison_groups(graph, [], ports, set())
        self.assertEqual((standalone.clients, standalone.ports, standalone.hosted), ([], ports, False))

    def test_frozen_lake_queries_suppress_replayed_warnings(self):
        command = ["lake", "-d", "Reg"]
        libraries = {"": Path("lib/lean")}
        with patch.object(portable, "lake_layout", return_value=(command, libraries)), \
             patch.object(portable, "upstream_portable") as upstream:
            snapshots = {}
            for frozen, expected in ((False, command), (True, ["lake", "--log-level=error", "-d", "Reg"])):
                portable.backend_artifacts(False, True, {}, "stage", set(), "lean", {},
                                           snapshots=snapshots, quiet=frozen)
                stage = upstream.return_value.stage_artifacts
                self.assertEqual(stage.call_args.args[0], expected)
                self.assertIs(stage.call_args.kwargs["snapshots"], snapshots)

    def test_compiled_pair(self):
        inspector = portable.ROOT / ".lake/build/lean-inspector/producer/bin/reportInspector"
        self.assertTrue(inspector.is_file(), "prepare reportInspector before running this test")
        names = [OFFICIAL, GUARDED_WALL, TETRAHEDRON, PRIVATE_INDUCTIVE, PURE_MATHLIB, MATHLIB_ONLY]
        subprocess.run(["lake", "build", *("+" + name for name in names)],
                       cwd=portable.ROOT, check=True)
        with tempfile.TemporaryDirectory(prefix="omega-frozen-test-") as temporary:
            tmp = Path(temporary)
            request, official, result = (tmp / name for name in ("request", "official", "result"))
            request.write_text(json.dumps(names))
            subprocess.run(["lake", "env", inspector, "--frozen-dependencies-v1", request, official],
                           cwd=portable.ROOT, check=True)
            portable.frozen_measurement(request, official, inspector, result)
            published = result.read_bytes()
            ordinary, guarded_wall, tetrahedron, private_inductive, pure_mathlib, mathlib_only = json.loads(published)
            self.assertFalse(pure_mathlib["strictEligible"])
            self.assertNotIn("mathlibOnly", pure_mathlib)
            self.assertTrue(any("Threshold" in row["nameKey"] and "Mathlib" in row["libraries"]
                                for row in pure_mathlib["declarations"] if row["includeInStatement"]))
            self.assertFalse(mathlib_only["strictEligible"])
            self.assertEqual(mathlib_only["mathlibOnly"], [MATHLIB_ONLY])
            self.assertTrue(any(row["nameKey"].endswith(",11:switchValue)")
                                and {"Mathlib", "OmegaMath"}.issubset(row["libraries"])
                                for row in mathlib_only["declarations"] if row["includeInStatement"]))
            for module in (pure_mathlib, mathlib_only):
                self.assertTrue(all("strict_omega" not in row for row in module["declarations"]))
            self.assertFalse(ordinary["strictEligible"])
            self.assertNotIn("mathlibOnly", ordinary)
            self.assertTrue(guarded_wall["strictEligible"])
            self.assertTrue(tetrahedron["strictEligible"])
            self.assertTrue(all("strict_omega" not in row for row in ordinary["declarations"]))
            rows = [row for row in guarded_wall["declarations"] if row["includeInStatement"]]
            self.assertEqual(len(rows), 2)
            for row in rows:
                self.assertEqual(row["axioms"], [])
                self.assertEqual(row["strict_omega"]["axioms"], [])
                self.assertEqual(row["strict_omega"]["libraries"], ["OmegaInit"])
            row, = tetrahedron["declarations"]
            self.assertEqual(row["axioms"], ["propext"])
            self.assertEqual(row["strict_omega"]["axioms"], [])
            self.assertEqual(row["strict_omega"]["libraries"], ["OmegaInit", "OmegaMath"])
            self.assertNotEqual(row["strict_omega"]["statement_type_address"], row["statementTypeAddress"])
            generated = [row for row in private_inductive["declarations"] if row.get("officialDerivedOnly")]
            self.assertTrue(any(row["nameKey"].endswith(",11:sizeOf_spec)") for row in generated))
            no_confusion, = (row for row in private_inductive["declarations"]
                             if row["nameKey"].endswith(",11:noConfusion)"))
            self.assertIn("strict_omega", no_confusion)
            self.assertNotIn("officialDerivedOnly", no_confusion)
            self.assertTrue(all(row["includeInStatement"] and "strict_omega" not in row for row in generated))
            self.assertTrue(all("strict_omega" in row for row in private_inductive["declarations"]
                                if row["includeInStatement"] and row not in generated))

            # A stale canonical measurement must never replace an existing response.
            stale = json.loads(official.read_text())
            stale[1]["declarations"][0]["statementTypeAddress"] = "sha256:" + "0" * 64
            stale_file = tmp / "stale"
            stale_file.write_text(json.dumps(stale))
            with self.assertRaisesRegex(RuntimeError, "staged official measurement differs"):
                portable.frozen_measurement(request, stale_file, inspector, result)
            self.assertEqual(result.read_bytes(), published)

            self.check_crossed_artifacts(tmp)
            self.check_source_mutation(request, official, inspector, result, published)
            portable.frozen_measurement(request, official, inspector, result)
            self.assertEqual(result.read_bytes(), published)

    def check_source_mutation(self, request, official, inspector, result, published):
        source = portable.ROOT / (GUARDED_WALL.replace(".", "/") + ".lean")
        original_fingerprint = portable.source_fingerprint
        # Change a private copy between measurements. Concurrent Lake builds can
        # continue to use the actual source and its compiled artifacts.
        with tempfile.TemporaryDirectory() as directory:
            copy_path = Path(directory) / source.name
            copy_path.write_bytes(source.read_bytes())

            def fingerprint(path):
                return original_fingerprint(copy_path if path == source else path)

            real_measure = portable.measure_staged

            def changed_source(*args, **kwargs):
                measured = real_measure(*args, **kwargs)
                with copy_path.open("ab") as stream:
                    stream.write(b"\n")
                return measured

            with patch.object(portable, "source_fingerprint", side_effect=fingerprint), \
                 patch.object(portable, "measure_staged", side_effect=changed_source):
                with self.assertRaisesRegex(RuntimeError, "source changed during the backend check"):
                    portable.frozen_measurement(request, official, inspector, result)
            self.assertEqual(result.read_bytes(), published)

    def check_crossed_artifacts(self, tmp):
        name = GUARDED_WALL
        relative = Path(name.replace(".", "/") + ".olean")
        source = portable.ROOT / relative.with_suffix(".lean")
        official = portable.ROOT / ".lake/build/lib/lean" / relative
        packages = portable.dependency_paths()
        lean = portable.output("lake", "env", "printenv", "LEAN").strip()
        environment = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
        upstream = portable.upstream_portable()
        real_output = upstream.output

        def crossed_path(*args, **kwargs):
            result = real_output(*args, **kwargs)
            if "query" in args:
                lines = result.splitlines()
                lines[-1] = str(official)
                return "\n".join(lines)
            return result

        with patch.object(upstream, "output", side_effect=crossed_path):
            with self.assertRaisesRegex(RuntimeError, "unexpected source file or artifact"):
                portable.backend_artifacts(True, False, {name: source}, tmp / "wrong-path",
                                           packages, lean, environment)

        real_copy = portable.shutil.copyfile

        def crossed_bytes(source_path, destination):
            if source_path.name == relative.name:
                source_path = official
            return real_copy(source_path, destination)

        with patch.object(portable.shutil, "copyfile", side_effect=crossed_bytes):
            with self.assertRaisesRegex(RuntimeError, "artifact differs from its Lake trace"):
                portable.backend_artifacts(True, False, {name: source}, tmp / "wrong-bytes",
                                           packages, lean, environment)

    def test_inventory_mismatch(self):
        row = {"nameKey": "name", "kind": "theorem", "statementTypeAddress": "sha256:" + "a" * 64,
               "includeInStatement": True, "axioms": [], "libraries": []}
        official = [{"module": "D5.Fixture", "declarations": [row]}]
        def inventory(*declarations):
            return portable.paired_inventory(official, copy.deepcopy(official),
                [{"module": "D5.Fixture", "declarations": declarations}], {"D5.Fixture"})

        with self.assertRaisesRegex(RuntimeError, "kind differs"):
            inventory({**row, "kind": "def"})
        with self.assertRaisesRegex(RuntimeError, "did not certify"):
            portable.attach_strict_measurement(copy.deepcopy(official), [], inventory(), [])
        for axiom in ("sorryAx", "Fixture.unauthorized"):
            for included in (True, False):
                with self.subTest(axiom=axiom, included=included):
                    with self.assertRaisesRegex(RuntimeError, "inadmissible strict axioms"):
                        inventory({**row, "nameKey": "strictOnly", "includeInStatement": included, "axioms": [axiom]})

    def test_reference_comparison_uses_statement_identity_not_reference_dependencies(self):
        row = {"nameKey": "lemma", "kind": "theorem", "statementTypeAddress": "sha256:" + "a" * 64,
               "includeInStatement": True, "axioms": [], "libraries": ["OmegaMathlib"]}
        product = [{"module": "D5.Fixture", "declarations": [row]}]
        reference = copy.deepcopy(product)
        reference_row = reference[0]["declarations"][0]
        reference_row.update(axioms=["propext"], libraries=["Mathlib"])
        portable.verify_reference_statements(product, reference)
        reference_row["statementTypeAddress"] = "sha256:" + "b" * 64
        with self.assertRaisesRegex(RuntimeError, "product and Mathlib reference statements differ: D5.Fixture"):
            portable.verify_reference_statements(product, reference)

    def test_rejects_unmatched_private_source_declaration(self):
        inspector = portable.ROOT / ".lake/build/lean-inspector/producer/bin/reportInspector"
        portable.build_audit()
        lean = portable.output("lake", "env", "printenv", "LEAN").strip()
        reference, _ = portable.lake_layout(False, False, reference=True)
        subprocess.run([*reference, "build", "+OmegaChecks.Interface.Equations:olean"],
                       cwd=portable.ROOT, check=True)
        reference_path = portable.output(*reference, "env", "printenv", "LEAN_PATH").strip()
        name = "FrozenProvenanceProbe"
        with tempfile.TemporaryDirectory(prefix="omega-frozen-private-") as directory:
            tmp = Path(directory)
            request, inventory = (tmp / path for path in ("request.json", "inventory.json"))
            request.write_text(json.dumps([name]))
            artifacts, measurements = [], []
            for private in (False, True):
                stage = tmp / str(private)
                stage.mkdir()
                source = stage / (name + ".lean")
                source.write_text("module\npublic theorem common {p : Prop} (h : p) : p := h\n"
                                  + ("private theorem Choice.ctorIdx {p : Prop} (h : p) : p := h\n"
                                     if private else ""))
                search = os.pathsep.join([str(stage), reference_path])
                subprocess.run([lean, "-R", stage, "-o", source.with_suffix(".olean"), source],
                               env={**os.environ, "LEAN_PATH": search}, check=True)
                artifacts.append(search)
                measurements.append(portable.measure_staged(inspector, request, [name], search,
                                                            stage / "measurement.json", os.environ))
            for strict, official in ((0, 1), (1, 0)):
                rows = measurements[official]
                inventory.write_text(json.dumps(portable.paired_inventory(rows, rows, measurements[strict], {name})))
                result = subprocess.run([portable.AUDIT, "--consumer", artifacts[strict], artifacts[official], name],
                                        env={**os.environ, "OMEGA_FROZEN_INVENTORY": str(inventory)},
                                        capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("one-sided frozen declaration", result.stderr)
                self.assertIn("Choice.ctorIdx", result.stderr)


if __name__ == "__main__":
    unittest.main()
