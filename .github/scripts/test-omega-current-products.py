"""Exercise the same-run Lake compiler products through the worker's released commands."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PREFIX = "current-omega-product-"
BATCH = "0-1"


def dump(path, value):
    path.write_text(json.dumps(value, sort_keys=True) + "\n")


def run_profile(profile, cwd, env, *args):
    return subprocess.run(
        ["mise", "-C", str(ROOT / "Meta" / profile), "exec", "http:trureturing-omega-audit-profile",
         "http:chrono-cache", "--", "/usr/bin/env", "-C", str(cwd), "trureturing-omega-audit-profile", *args],
        cwd=cwd, env=env, capture_output=True, text=True,
    )


class CurrentProductsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.fixture = Path(cls.tmp.name)
        cls.env = os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1", "GITHUB_REPOSITORY": "example/repo",
                                "GITHUB_RUN_ID": "123", "GITHUB_RUN_ATTEMPT": "2",
                                "OMEGA_PLAN_ARTIFACT": "omega-consumer-plan-2"}
        cls.source = cls.fixture / "producer"
        cls.source.mkdir()
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=cls.source, text=True).strip()
        git("init", "--quiet")
        git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.test",
            "commit", "--quiet", "--allow-empty", "-m", "Omega compiler fixture")
        cls.env["GITHUB_SHA"] = git("rev-parse", "HEAD")
        shutil.copyfile(ROOT / "lean-toolchain", cls.source / "lean-toolchain")
        cls.plan = cls.source / "plan.json"
        units = {}
        for key, module, backend in [("a", "D5.A", "product"), ("b", "Reg.B", "product"),
                                     ("strict", "D5.Other", "strict"), ("upstream", "OmegaMath.A", "product")]:
            units[key] = {"kind": "compile", "backend": backend, "module": module,
                          "source": module.replace(".", "/") + ".lean", "facet": "olean"}
        dump(cls.plan, {"compiler_dag": {"units": units}})
        dump(cls.source / "workers.json", {BATCH: {"keys": list(units)}})
        dump(cls.source / "origin.json", {"repository": cls.env["GITHUB_REPOSITORY"], "sha": cls.env["GITHUB_SHA"],
                                           "run": 123, "attempt": 2, "plan": hashlib.sha256(cls.plan.read_bytes()).hexdigest()})
        cls.product = cls.fixture / "products"
        cls.product.mkdir()
        for namespace, leaf, code in [("D5", "A", 7), ("Reg", "B", 9)]:
            checkout = cls.fixture / namespace
            checkout.mkdir()
            shutil.copyfile(ROOT / "lean-toolchain", checkout / "lean-toolchain")
            (checkout / "lakefile.toml").write_text(f'name = "fixture"\n[[lean_lib]]\nname = "{namespace}"\n')
            (checkout / namespace).mkdir()
            (checkout / namespace / (leaf + ".lean")).write_text(f"def fixtureValue : Nat := {code}\n")
            subprocess.run(["lake", "build", namespace + "." + leaf], cwd=checkout, env=cls.env,
                           check=True, capture_output=True)
            destination = cls.source / ".lake/build"
            if namespace == "Reg":
                destination /= "reg"
            shutil.copytree(checkout / ".lake/build", destination, dirs_exist_ok=True)
        packed = run_profile("omega-product-pack", cls.source, cls.env, "pack-current-products",
                             cls.plan, cls.product)
        if packed.returncode:
            raise RuntimeError(packed.stderr)
        cls.archive = cls.product / (PREFIX + "2-" + BATCH)

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(dir=self.fixture)
        self.addCleanup(self.temp.cleanup)
        self.worker = Path(self.temp.name) / "worker"
        subprocess.run(["git", "clone", "-q", "--local", str(self.source), str(self.worker)], check=True)
        shutil.copyfile(ROOT / "lean-toolchain", self.worker / "lean-toolchain")
        self.archive_copy = Path(self.temp.name) / "archive"
        shutil.copytree(self.archive, self.archive_copy)

    def restore(self, attempt=2, directory=None):
        return run_profile("omega-product-restore", self.worker, self.env | {"GITHUB_RUN_ATTEMPT": "3"},
                           "restore-current-products", self.plan, directory or self.archive_copy, BATCH,
                           PREFIX + str(attempt))

    def test_eligible_build_paths(self):
        self.assertEqual(json.loads((self.archive / "manifest.json").read_bytes())["shard"]["members"], ["D5.A", "Reg.B"])
        result = self.restore()
        self.assertEqual(result.returncode, 0, result.stderr)
        for relative in ("lib/lean/D5/A.olean", "reg/lib/lean/Reg/B.olean"):
            self.assertEqual((self.worker / ".lake/build" / relative).read_bytes(),
                             (self.source / ".lake/build" / relative).read_bytes())

    def test_reject_wrong_identity_or_other_assignment_before_install(self):
        manifest = self.archive_copy / "manifest.json"
        original = manifest.read_text()
        for field in ("candidate", "assignment"):
            record = json.loads(original)
            if field == "candidate":
                record["identity"]["sha"] = "b" * 40
            else:
                record["shard"]["members"] = ["Reg.Other"]
            dump(manifest, record)
            with self.subTest(field=field):
                result = self.restore()
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn("differs from the candidate or Omega assignment", result.stderr)
                self.assertFalse((self.worker / ".lake/build").exists())
        manifest.write_text(original)
        result = self.restore()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("restored=2 selected=2", result.stdout)

    def test_missing_artifact_falls_back_without_touching_build(self):
        result = self.restore(directory=self.worker / "missing")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse((self.worker / ".lake/build").exists())

    def test_same_run_seed_survives_a_conflicting_published_shard(self):
        reader = subprocess.check_output(
            ["mise", "-C", str(ROOT / "Meta/lean-cache-ensure"), "exec", "http:trureturing-compiled-judge-runtime",
             "--", "/usr/bin/which", "trureturing-compiled-judge-runtime"], env=self.env, text=True,
        ).strip()
        packaged = Path(reader).resolve().parent / "tools/scripts/worktree"
        sys.path.insert(0, str(packaged))
        self.addCleanup(sys.path.remove, str(packaged))
        import lean_artifact_inventory as inventory
        import lean_module_cache as published
        import lean_module_shards as shards
        self.assertEqual(Path(published.__file__).resolve().parent, packaged)
        locations = {"D5.A": Path("."), "Reg.B": Path("reg")}
        modules = {name: inventory.Module("trureturing" if name == "D5.A" else "reg",
                                           Path(*name.split(".")).with_suffix(".lean"), build)
                   for name, build in locations.items()}
        scratch = Path(self.temp.name)
        publisher = scratch / "published"
        shutil.copytree(self.fixture / "D5", publisher)
        (publisher / "D5/A.lean").write_text("def fixtureValue : Nat := 23\n")
        subprocess.run(["lake", "build", "D5.A"], cwd=publisher, env=self.env, check=True, capture_output=True)
        shutil.copytree(self.source / ".lake/build/reg", publisher / ".lake/build/reg")
        artifact = scratch / "published.tar.gz"
        descriptor = shards.pack_shard(publisher, modules, modules, artifact, "a" * 64, kind="compiler")
        index = {"schema": published.SCHEMA, "kind": "compiler",
                 "targets": {name: {"key": "old", "shard": "published"} for name in modules},
                 "shards": {"published": descriptor}}

        class PublishedArtifact:
            def download(self, row, filename):
                shutil.copyfile(artifact, filename)

        # Bind the current job to D5.A only. The published reader must supply Reg.B.
        current_plan = scratch / "plan.json"
        shutil.copyfile(self.plan, current_plan)
        shutil.copyfile(self.plan.parent / "origin.json", current_plan.parent / "origin.json")
        dump(scratch / "workers.json", {BATCH: {"keys": ["a"]}})
        current = scratch / "current"
        result = run_profile("omega-product-pack", self.source, self.env, "pack-current-products", current_plan, current)
        self.assertEqual(result.returncode, 0, result.stderr)
        seed = current / (PREFIX + "2-" + BATCH)
        self.assertEqual(json.loads((seed / "manifest.json").read_bytes())["shard"]["members"], ["D5.A"])
        relative = Path("lib/lean/D5/A.olean")
        current_bytes = (self.source / ".lake/build" / relative).read_bytes()
        self.assertNotEqual(current_bytes, (publisher / ".lake/build" / relative).read_bytes())
        for key in ("old", "new"):
            with self.subTest(key=key):
                worker = scratch / key
                subprocess.run(["git", "clone", "-q", "--local", str(self.source), str(worker)], check=True)
                shutil.copyfile(ROOT / "lean-toolchain", worker / "lean-toolchain")
                first = run_profile("omega-product-restore", worker, self.env, "restore-current-products",
                                    current_plan, seed, BATCH, PREFIX + "2")
                self.assertEqual(first.returncode, 0, first.stderr)
                destination = worker / ".lake/build"
                targets = {name: {"key": key} for name in modules}
                seeded = set()
                exact = published.restore_artifacts(worker, modules, targets, index, modules.keys(),
                                                    PublishedArtifact(), destination, "compiler", seeded=seeded)
                self.assertEqual(exact, {"Reg.B"} if key == "old" else set())
                self.assertEqual(seeded, {"Reg.B"} if key == "new" else set())
                self.assertEqual((destination / relative).read_bytes(), current_bytes)
                reg = Path("reg/lib/lean/Reg/B.olean")
                self.assertEqual((destination / reg).read_bytes(), (publisher / ".lake/build" / reg).read_bytes())

    def test_only_matching_producer_attempts_can_seed_a_rerun(self):
        for attempt in (1, 4):
            with self.subTest(attempt=attempt):
                result = self.restore(attempt)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn("invalid current compiler artifact attempt", result.stderr)
                self.assertFalse((self.worker / ".lake/build").exists())
        result = self.restore(2)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("restored=2", result.stdout)


if __name__ == "__main__":
    unittest.main()
