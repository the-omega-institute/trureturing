import importlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch


products = importlib.import_module("omega-current-products")
from lean_artifact_inventory import compiler_path
import lean_module_cache as published
import lean_module_shards as shards


def compiler_outputs(root, name, module, contents, *, missing_ir=False):
    build = root / products.PROJECT_BUILD
    digest = "0123456789abcdef"
    outputs = {"o": [digest + ".olean"], "i": digest + ".ilean", "c": digest + ".c"}
    if missing_ir:
        outputs["r"] = digest + ".ir"
    for location, suffix in (("lib/lean", "olean"), ("lib/lean", "ilean"), ("ir", "c")):
        path = build / compiler_path(name, module, location, suffix)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(contents)
        path.with_name(path.name + ".hash").write_text(digest)
    trace = build / compiler_path(name, module, "lib/lean", "trace")
    trace.write_text(json.dumps({"outputs": outputs}))


class CurrentProductsTests(unittest.TestCase):
    def setUp(self):
        self.units = {
            "a": {"kind": "compile", "backend": "product", "module": "D5.A",
                  "source": "D5/A.lean", "facet": "olean"},
            "b": {"kind": "compile", "backend": "product", "module": "Reg.B",
                  "source": "Reg/B.lean"},
            "strict": {"kind": "compile", "backend": "strict", "module": "D5.A",
                       "source": "D5/A.lean"},
            "upstream": {"kind": "compile", "backend": "product", "module": "OmegaMath.A",
                         "source": ".lake/packages/omegamath/src/OmegaMath/A.lean"},
        }

    def test_eligible_build_paths_and_wave_zero(self):
        self.assertEqual(
            [(name, str(module.build)) for name, module in
             products.modules(self.units, list(self.units)).items()],
            [("D5.A", "."), ("Reg.B", "reg")],
        )
        batches = {
            "0-0": {"wave": 0, "keys": ["strict", "upstream"]},
            "0-1": {"wave": 0, "keys": ["a"]},
            "0-2": {"wave": 0, "keys": ["b"], "deferred": True},
            "1-0": {"wave": 1, "keys": ["b"]},
        }
        self.assertEqual(products.wave_zero(self.units, batches), {
            "wave0-independent": {"peers": {"include": [{"batch": "0-0"}]}, "tail": ""},
            "wave0-products": {"peers": {"include": [{"batch": "0-1"}]}, "tail": ""},
            "wave0-tail": {"peers": {"include": []}, "tail": "0-2"},
        })

    def test_reject_wrong_identity_or_other_assignment_before_install(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            descriptor = {"members": ["D5.A"], "sha256": "0" * 64, "bytes": 5,
                          "artifact_kind": "compiler"}
            expected = {"sha": "a" * 40, "batch": "0-1"}
            manifest = path / "manifest.json"
            assigned = products.modules(self.units, ["a"])
            with patch.object(products, "restore_shard") as restore:
                for identity, members in ((dict(expected, sha="b" * 40), ["D5.A"]),
                                          (expected, ["Reg.B"])):
                    manifest.write_text(json.dumps({
                        "identity": identity, "shard": dict(descriptor, members=members),
                    }))
                    with self.assertRaises(ValueError):
                        products.restore(path, assigned, expected)
                restore.assert_not_called()
                manifest.write_text(json.dumps({"identity": expected, "shard": descriptor}))
                products.restore(path, assigned, expected)
                self.assertEqual(restore.call_args.kwargs["lake_seeds"], ["D5.A"])

    def test_missing_artifact_falls_back_without_touching_build(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(products, "restore_shard") as restore:
            products.restore(Path(directory), {}, {})
            restore.assert_not_called()

    def test_partial_current_keeps_the_complete_sibling_in_the_same_batch(self):
        assigned = products.modules(self.units, ["a", "b"])
        with tempfile.TemporaryDirectory() as directory, patch.object(products, "ROOT", Path(directory)):
            root = Path(directory)
            compiler_outputs(root, "D5.A", assigned["D5.A"], b"incomplete", missing_ir=True)
            compiler_outputs(root, "Reg.B", assigned["Reg.B"], b"complete")
            self.assertTrue(products.pack(root / "seed", assigned, {}))
            manifest = json.loads((root / "seed/manifest.json").read_text())
            self.assertEqual(manifest["shard"]["members"], ["Reg.B"])

    def test_same_run_seed_survives_a_conflicting_published_shard(self):
        assigned = products.modules(self.units, ["a", "b"])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            producer = root / "current"
            release = root / "published"
            compiler_outputs(producer, "D5.A", assigned["D5.A"], b"current result")
            compiler_outputs(release, "D5.A", assigned["D5.A"], b"published result")
            compiler_outputs(release, "Reg.B", assigned["Reg.B"], b"published fallback")
            seed = root / "seed"
            with patch.object(products, "ROOT", producer):
                self.assertTrue(products.pack(seed, {"D5.A": assigned["D5.A"]}, {}))
            artifact = root / "published.tar.gz"
            descriptor = shards.pack_shard(release, assigned, assigned, artifact,
                                           "a" * 64, kind="compiler")
            index = {"schema": published.SCHEMA, "kind": "compiler",
                     "targets": {name: {"key": "old", "shard": "published"} for name in assigned},
                     "shards": {"published": descriptor}}

            class PublishedArtifact:
                def download(self, row, path):
                    shutil.copyfile(artifact, path)

            def artifact_hashes(command, *, input, **options):
                files = json.loads(input)["files"]
                return shards.subprocess.CompletedProcess(command, 0, "0123456789abcdef\n" * len(files))

            for key in ("old", "new"):
                worker = root / key
                destination = worker / products.PROJECT_BUILD
                targets = {name: {"key": key} for name in assigned}
                with self.subTest(key=key), patch.object(products, "ROOT", worker), patch.object(
                    shards.subprocess, "run", artifact_hashes
                ):
                    products.restore(seed, assigned, {})
                    seeded = set()
                    exact = published.restore_artifacts(worker, assigned, targets, index, assigned.keys(),
                                                        PublishedArtifact(), destination, "compiler", seeded=seeded)
                    self.assertEqual(seeded | exact, {"Reg.B"})
                    for name, expected in (("D5.A", b"current result"), ("Reg.B", b"published fallback")):
                        result = destination / compiler_path(name, assigned[name], "lib/lean", "olean")
                        self.assertEqual(result.read_bytes(), expected)

    def test_only_matching_producer_attempts_can_seed_a_rerun(self):
        commit = "a" * 40
        env = {"GITHUB_REPOSITORY": "example/repo", "GITHUB_SHA": commit, "GITHUB_RUN_ID": "123",
               "GITHUB_RUN_ATTEMPT": "2", "OMEGA_PLAN_ARTIFACT": "omega-consumer-plan-2"}
        with tempfile.TemporaryDirectory() as directory, patch.dict(os.environ, env):
            root = Path(directory)
            plan = root / "plan.json"
            products.workers.dump(plan, {"compiler_dag": {"units": self.units}})
            products.workers.dump(root / "workers.json", {"0-1": {"keys": ["a"]}})
            origin = products.workers.current_identity(plan)
            products.workers.dump(root / "origin.json", origin)
            command = ["omega-current-products.py", "restore", str(plan), str(root), "--batch", "0-1", "--prefix"]
            with patch.dict(os.environ, {"GITHUB_RUN_ATTEMPT": "3"}), patch.object(
                products.subprocess, "check_output", return_value=commit + "\n"
            ), patch.object(products, "restore") as restore:
                for attempt in (1, 4):
                    with patch.object(sys, "argv", [*command, products.PREFIX + str(attempt)]):
                        with self.assertRaisesRegex(ValueError, "artifact attempt"):
                            products.main()
                restore.assert_not_called()
                with patch.object(sys, "argv", [*command, products.PREFIX + "2"]):
                    products.main()
                self.assertEqual(restore.call_args.args[2],
                                 dict(origin, plan_attempt=2, producer_attempt=2,
                                      platform=list(products.binary_platform()), batch="0-1"))


if __name__ == "__main__":
    unittest.main()
