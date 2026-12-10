"""Exercise the source owner's portable Inspector tests from the selected host."""
from pathlib import Path
import json
import os
import sys
import unittest

directory = Path(sys.argv[1]).resolve(strict=True)
destination = Path(sys.argv[2])
sys.path.insert(0, str(directory))
os.environ["STRATALINT_NATIVE_SOURCE_ROOT"] = str(Path.cwd())
modules = ["test_guarded_command", "test_streaming", "test_reuse"]
suite = unittest.defaultTestLoader.loadTestsFromNames(modules)
class Result(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.passed = []
    def addSuccess(self,test):
        self.passed.append(test.id())
        super().addSuccess(test)
result = unittest.TextTestRunner(resultclass=Result).run(suite)
destination.write_text(json.dumps(sorted(result.passed),indent=2)+"\n")
assert result.wasSuccessful() and len(set(result.passed))==len(result.passed)==result.testsRun
assert all(Path(sys.modules[n].__file__).resolve().parent==directory for n in [*modules,"test_native_support"])
