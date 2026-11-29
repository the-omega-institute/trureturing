"""Exercise the removal check with the pinned command, aliases and compiled declarations."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from pure_mathlib import MARKER, ROOT, candidates, check_private_imports, lake_environment, official_imports, probe


class PureMathlibTests(unittest.TestCase):
    def test_scope_keeps_indirect_omega_and_skips_library_implementations(self):
        graph = {"OmegaMath.Base": set(), "D5.Mixed": {"OmegaMath.Base"},
                 "D5.Plain": {"Mathlib"}, "Reg.UsesPlain": {"D5.Plain", "OmegaMath.Base"},
                 "Reg.UsesMixed": {"D5.Mixed", "OmegaMath.Base"},
                 "OmegaChecks.Test": {"D5.Plain", "OmegaMath.Base"}}
        self.assertEqual(candidates(graph, set(graph)), ["D5.Mixed", "Reg.UsesPlain"])

    def test_pure_consumers_omit_orphan_command_imports(self):
        graph = {"OmegaBuild.Plan": {"OmegaBuild.Commands"},
                 "D5.Symbols": {"Mathlib", "OmegaBuild.Commands"}}
        self.assertEqual(candidates(graph, {"OmegaBuild.Plan"}), [])
        with self.assertRaisesRegex(ValueError, "Pure Mathlib modules must omit"):
            candidates(graph, {"D5.Symbols"})

    def test_native_upstream_can_replace_omega_facade(self):
        graph = {"OmegaMath.Fib": {"OmegaMathlib.Fib"},
                 "OmegaMathlib.Fib": {"OmegaInit.Core", "Mathlib.Fib"},
                 "OmegaInit.Core": {"Init.Core"}}
        self.assertEqual(official_imports(graph, "OmegaMath.Fib"), {"Init.Core", "Mathlib.Fib"})

    def test_reg_private_import_uses_its_lake_module_setup(self):
        with tempfile.TemporaryDirectory(prefix="Probe", dir=ROOT / "Reg") as directory:
            path = Path(directory) / "Mixed.lean"
            name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            library = "OmegaMath.Data.Nat"
            header = f"module\nimport {library}\nimport OmegaBuild.Commands\n{MARKER}\n"
            path.write_text(header + "private def ident (n : Omega.Nat) := n\n")
            check_private_imports("lean", {name: path}, {name: {library}, library: set()}, [name])
            path.write_text(header)
            with self.assertRaisesRegex(ValueError, "remove unnecessary Omega imports"):
                check_private_imports("lean", {name: path}, {name: {library}, library: set()}, [name])

    def test_real_lean_artifacts(self):
        # Build the same imports the fixtures use, including the production marker elaborator.
        subprocess.run(["lake", "build", "+OmegaBuild.Commands", "+OmegaMath.Data.Nat.Fib.Basic"],
                       cwd=ROOT, check=True)
        environment = lake_environment(["lake"])
        declarations = "private def value (x : Nat) : Nat := x\n"
        with tempfile.TemporaryDirectory(prefix="omega-probe-test-") as temp:
            path = Path(temp) / "Client.lean"
            original = path.with_suffix(".olean")
            fib = "OmegaMath.Data.Nat.Fib.Basic"
            commands = "import OmegaBuild.Commands\n"
            fallback = "private def value : Bool := by first | exact Omega.Bool.true | exact false\n"
            export_alias = "namespace Client\nexport Omega (Nat)\nend Client\n"
            for dependency, extra, body, unnecessary in [
                (fib, "", declarations, True),
                (fib, "public import " + fib + "\n", declarations, False),
                (fib, commands, MARKER + "\n" + declarations, True),
                (fib, "import Mathlib.Data.Nat.Fib.Basic\n", "private def value : Nat := Nat.fib 2\n", True),
                (fib, "", "private def value (x : Omega.Nat) : Nat := x\n", False),
                (fib, "", fallback, False),
                ("OmegaInit.Core", commands, MARKER + "\n" + declarations, True),
                (fib, "", export_alias + declarations, False),
                (fib, "", "/-! Documentation can mention `example`. -/\n", True),
                (fib, "", "example : Nat := 2\nexample : True := trivial\n", True),
                (fib, commands, MARKER + "\nexample : True := trivial\n", True),
                (fib, "", "example (n : Omega.Nat) : Nat := n\n", False),
                (fib, "", "", True),
                (fib, commands, MARKER + "\n", True),
            ]:
                with self.subTest(dependency=dependency, body=body, extra=extra):
                    path.write_text(f"module\nimport {dependency}\n" + extra + "\n" + body)
                    setup = {"name": "Client", "isModule": True, "importArts": {},
                             "options": {}, "plugins": [], "dynlibs": []}
                    setup_file = path.with_suffix(".json")
                    setup_file.write_text(json.dumps(setup))
                    subprocess.run([environment["LEAN"], "--setup", setup_file, "-o", original,
                                    "-i", path.with_suffix(".ilean"), path],
                                   cwd=ROOT, env=environment, check=True)
                    row = json.loads(subprocess.check_output(
                        ["lean", "--deps-json", str(path)], cwd=ROOT))["imports"][0]
                    self.assertFalse(row["errors"])
                    self.assertEqual(probe("Client", path, original, setup, row["result"]["imports"],
                                           environment, ROOT, {dependency: {"Mathlib.Data.Nat.Fib.Basic"}
                                                        if dependency.startswith("OmegaMath.") else {"Init.Core"}}),
                                     unnecessary)
            with self.assertRaisesRegex(ValueError, "missing official artifact"):
                probe("Client", path, path.with_suffix(".missing"), setup, [], environment, ROOT, {})


if __name__ == "__main__":
    unittest.main()
