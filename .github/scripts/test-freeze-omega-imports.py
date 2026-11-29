import runpy
import subprocess
import unittest
from pathlib import Path
from unittest.mock import Mock, patch


checker = runpy.run_path(str(Path(__file__).with_name("freeze-omega-imports.py")))
imports = checker["omega_imports"]
additions = checker["additions"]
read_blob = checker["read_blob"]


class FreezeOmegaImportsTests(unittest.TestCase):
    def test_header(self):
        source = """/- comment /- import OmegaInit.Wrong -/ -/
module
prelude
public meta import all «OmegaMath».A
import -- an inline comment
  OmegaBuild.Commands
import A.«OmegaInit.Example»
import Ω.«a.b»
meta import OmegaInit
def text := "import OmegaMath.Wrong"
"""
        self.assertEqual(imports(source), {("OmegaMath", "A"), ("OmegaBuild", "Commands"), ("OmegaInit",)})

    def test_comments_and_similar_names(self):
        self.assertEqual(imports("-- import OmegaInit\nimport OmegaMathExtra\n/-! import OmegaBuild -/"), set())
        self.assertEqual(imports("import «OmegaMath.A»"), set())

    def test_delta(self):
        raw = (b":100644 100644 a b M\0Existing.lean\0"
               b":100644 100644 b b R100\0Old.lean\0Renamed.lean\0"
               b":000000 100644 0 b A\0Copied file.lean\0"
               b":100644 100644 b a M\0RemovedImport.lean\0")
        outputs = {b"a": b"import OmegaInit.A", b"b": b"import OmegaInit.A\nimport OmegaMath.B"}
        def git(*args):
            if args[0] == "ls-tree":
                return b"vendored Omega tree"
            if args[0] == "diff":
                return raw
            self.assertEqual(args[:2], ("cat-file", "blob"))
            return outputs[args[2]]
        with patch.dict(additions.__globals__, git=git):
            self.assertEqual(list(additions("base", "head")), [
                ("Existing.lean", "OmegaMath.B"), ("Copied file.lean", "OmegaInit.A"),
                ("Copied file.lean", "OmegaMath.B")])

    def test_extraction(self):
        with patch.dict(additions.__globals__, git=lambda *args: b""):
            self.assertEqual(list(additions("base", "head")), [])

    def test_reads_missing_blob_from_actions_repository(self):
        failure = subprocess.CalledProcessError(128, ["git", "cat-file"])
        with patch.dict("os.environ", GITHUB_REPOSITORY="owner/project"), \
                patch.dict(read_blob.__globals__, git=Mock(side_effect=failure)), \
                patch.object(subprocess, "check_output", return_value=(
                    b'{"sha":"abc","encoding":"base64","content":"aW1wb3J0IE9tZWdhTWF0aC5B"}'
                )) as api:
            self.assertEqual(read_blob(b"abc"), b"import OmegaMath.A")
            api.assert_called_once_with(["gh", "api", "repos/owner/project/git/blobs/abc"])

if __name__ == "__main__":
    unittest.main()
