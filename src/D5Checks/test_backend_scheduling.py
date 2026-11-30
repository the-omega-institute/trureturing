"""Exercise the production Lake scheduler with cold and changing module artifacts."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib
from types import ModuleType
import unittest
from unittest.mock import Mock, patch

import host_lake
from host_lake import ROOT


class BackendScheduling(unittest.TestCase):
    def test_native_overlays_use_pinned_descriptors_and_their_build_directory(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            package = root / ".lake/packages/omegamath"
            package.mkdir(parents=True)
            (root / "lakefile.toml").write_text('name = "trureturing"\n')
            pin = {"name": "omegamath", "rev": "a" * 40, "configFile": "lakefile.toml"}
            (root / "lake-manifest.json").write_text(json.dumps({"version": "1.3.0", "packages": [pin]}))
            donor = Mock()
            donor.strict_config.side_effect = AssertionError("the hosted projection is not the strict build")
            common = root / "common"
            with patch.multiple(host_lake, ROOT=root, UPSTREAM=package), \
                 patch.object(host_lake, "foundation", return_value=donor):
                for label, fn, args, options in (
                    ("reference", donor.reference_config, (), {"reference": True}),
                    ("strict", donor.isolated_config, (), {"strict": True}),
                    ("common", donor.foundation_config, (str(common), ".lake/build/omega-common", "common"),
                     {"common_dir": common}),
                ):
                    with self.subTest(label=label):
                        descriptor = package / (label + ".toml")
                        donor_build = package / "artifacts" / label
                        descriptor.write_text(f'buildDir = {json.dumps(str(donor_build))}\n')
                        fn.return_value = descriptor
                        command, libraries = host_lake.lake_layout(**({"strict": False, "with_reg": False} | options))
                        fn.assert_called_once_with(*args)
                        overrides = json.loads(Path(command[command.index("--packages") + 1]).read_text())
                        self.assertEqual(overrides["packages"], [pin | {"configFile": str(descriptor)}])
                        self.assertEqual(libraries["OmegaInit"], donor_build / "lib/lean")
                        self.assertEqual(libraries[""], root / f".lake/build/omega-{label}/lib/lean")

                view = root / "projection"
                key = "c" * 64
                descriptor = package / "hosted.toml"
                descriptor.write_text(f'buildDir = "build"\nleanLibDir = {json.dumps(str(view))}\n')
                donor.lake_layout.return_value = (["lake", "-f", descriptor], view)
                command, libraries = host_lake.lake_layout(True, False, hosted=(view, key))
                donor.lake_layout.assert_called_once_with(True, hosted=(view, key))
                self.assertEqual(libraries["OmegaInit"], view)
                root_config = tomllib.loads(Path(command[command.index("-f") + 1]).read_text())
                self.assertIn("-Dweak.omegaHostedBasis=" + key, root_config["moreLeanArgs"])

    def test_pinned_sibling_wins_and_import_state_survives_failure(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            source = root / "src"
            checks = source / "OmegaChecks"
            checks.mkdir(parents=True)
            (checks / "strict_lake.py").write_text("owner = 'pinned strict'\n")
            (checks / "hosted.py").write_text("owner = 'pinned hosted'\n")
            script = ("import hosted, strict_lake\n"
                      "owners = (hosted.owner, strict_lake.owner)\n"
                      "assert owners == ('pinned hosted', 'pinned strict')\n")
            (checks / "portable.py").write_text(script)
            collision = ModuleType("hosted")
            collision.owner = "host"
            original_path = sys.path
            path_entries = original_path[:]
            self.addCleanup(host_lake.foundation.cache_clear)
            self.addCleanup(host_lake.upstream_portable.cache_clear)
            with patch.multiple(host_lake, ROOT=root, UPSTREAM_SRC=source), \
                 patch.dict(sys.modules, {"strict_lake": None, "hosted": collision}):
                host_lake.foundation.cache_clear()
                host_lake.upstream_portable.cache_clear()
                self.assertEqual(host_lake.upstream_portable().owners, ("pinned hosted", "pinned strict"))
                self.assertIs(sys.path, original_path)
                self.assertEqual(sys.path, path_entries)
                self.assertIs(sys.modules["hosted"], collision)
                self.assertIsNone(sys.modules["strict_lake"])
                host_lake.upstream_portable.cache_clear()
                (checks / "portable.py").write_text(script + "import sys\nsys.path.clear()\n"
                                                    "raise RuntimeError('failed after sibling imports')\n")
                with self.assertRaisesRegex(RuntimeError, "failed after sibling imports"):
                    host_lake.upstream_portable()
                self.assertIs(sys.path, original_path)
                self.assertEqual(sys.path, path_entries)
                self.assertIs(sys.modules["hosted"], collision)
                self.assertIn("strict_lake", sys.modules)
                self.assertIsNone(sys.modules["strict_lake"])

    def test_marker_changes_and_transitive_targets(self):
        with tempfile.TemporaryDirectory(prefix="omega-scheduling-") as directory:
            project = Path(directory)
            for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                shutil.copyfile(ROOT / filename, project / filename)
            checks = project / "src/D5Checks"
            checks.mkdir(parents=True)
            for filename in ("portable.py", "host_lake.py"):
                shutil.copyfile(ROOT / "src/D5Checks" / filename, checks / filename)
            subprocess.run(["git", "init", "--quiet"], cwd=project, check=True)
            (project / ".lake").mkdir()
            (project / ".lake/packages").symlink_to((ROOT / ".lake/packages").resolve(), target_is_directory=True)
            directory = project / "D5"
            directory.mkdir()
            (directory / "A.lean").write_text(
                "import OmegaMath.Data.Nat\n"
                "opaque keptByBothBackends : Nat := 7\n"
            )
            (directory / "C.lean").write_text("import D5.B\n")
            (directory / "D.lean").write_text("import D5.A\n")
            (directory / "All.lean").write_text("import D5.C\nimport D5.D\n")
            b = directory / "B.lean"
            header = "import D5.A\nimport OmegaBuild.Commands\nimport Mathlib.Data.Nat.Factorial.Basic\n"
            marker = "compile_only_with_mathlib\n"
            use_factorial = "def answer (n : Omega.Nat) : Nat := Nat.factorial n\n"
            # The official facade exports Exists. The strict foundation defines Omega.Exists.
            official_exists = "theorem unwrap {p : Nat → Prop} (h : Omega.Exists p) : Exists p := h\n"
            b.write_text(header + marker + use_factorial + official_exists)
            (project / "Trureturing.lean").write_text("import D5.All\n")
            (directory / "ReviewBridge.lean").write_text(
                "import Trureturing\nexample (n : Nat) : answer n = Nat.factorial n := rfl\n")

            supplemental = "D5.Supplemental"
            (directory / "Supplemental.lean").write_text(
                header + marker + use_factorial.replace("answer", "supplementalAnswer"))
            scope = {"shared": [], "library": [], "basis": [], "common": [supplemental, "D5.D"], "consumers": ["D5.All"]}

            def check(expected_error=None):
                script = (
                    "import subprocess, sys\n"
                    "sys.path.insert(0, 'src/D5Checks')\n"
                    "import portable\n"
                    "try:\n"
                    f"    portable.check({scope['consumers']!r}, 'both', basis_roots={scope['basis']!r}, "
                    f"common_roots={scope['common']!r})\n"
                    "except subprocess.CalledProcessError as error:\n"
                    "    print(error.stdout or '', end='', flush=True)\n"
                    "    raise\n"
                )
                result = subprocess.run([sys.executable, "-B", "-c", script],
                                        cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if expected_error:
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertIn(expected_error, result.stdout, result.stdout)
                else:
                    self.assertEqual(result.returncode, 0, result.stdout)
            check()
            strict_artifacts = project / ".lake/build/omega-strict/lib/lean/D5"
            report_file = project / ".lake/build/omega-checks/selected-official-axioms.json"
            reported = json.loads(report_file.read_text())
            self.assertEqual(reported["mathlibOnly"], {"D5.B": ["D5.B"], "D5.C": ["D5.C", "D5.B"],
                                                        "D5.All": ["D5.All", "D5.C", "D5.B"]})
            self.assertIn("answer", [row["name"] for row in reported["declarations"]])
            self.assertNotIn(supplemental, reported["consumerModules"])
            self.assertNotIn(supplemental, {row["module"] for row in reported["declarations"]})
            self.assertEqual({p.stem for p in strict_artifacts.glob("*.olean")}, {"A", "D"})
            self.assertTrue((project / ".lake/build/omega-common/lib/lean/D5/D.olean").is_file())

            # Every supported entry must also build the portable sibling from a cold overlay.
            for cmd in ([sys.executable, "-B", "src/D5Checks/host_lake.py", "build", "+D5.ReviewBridge"],
                        [sys.executable, "-B", "src/D5Checks/host_lake.py", "build", "+Trureturing",
                         "@trureturing/+D5.B:olean", "D5/C.lean:olean"],
                        [sys.executable, "-B", "src/D5Checks/host_lake.py", "build"]):
                shutil.rmtree(strict_artifacts.parent.parent.parent)
                result = subprocess.run(cmd, cwd=project, capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual({p.stem for p in strict_artifacts.glob("*.olean")}, {"A", "D"})
                for skipped in ("Trureturing.olean", "D5/ReviewBridge.olean"):
                    self.assertFalse((strict_artifacts.parent / skipped).exists())

            # A previous official success must not bypass the next strict build.
            b.write_text(header + use_factorial + official_exists)
            check("Omega.Exists p\nbut is expected to have type\n  Exists p")
            # Repeat from a cold strict build directory.
            shutil.rmtree(project / ".lake/build/omega-strict")
            check("Omega.Exists p\nbut is expected to have type\n  Exists p")
            b.write_text(header + marker + "def answer : Nat := false\n")
            check("Type mismatch")
            b.write_text("import D5.A\ndef answer (n : Omega.Nat) : Omega.Nat := n\n")
            check()
            self.assertEqual(json.loads(report_file.read_text())["mathlibOnly"], {})
            self.assertEqual({p.stem for p in strict_artifacts.glob("*.olean")}, {"A", "B", "C", "D", "All"})


if __name__ == "__main__":
    unittest.main()
