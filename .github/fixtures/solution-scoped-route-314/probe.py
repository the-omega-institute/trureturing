"""Reproduce both original assertions, recording the private fixture's actual phase logs."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import tarfile
import xml.etree.ElementTree as ET

lane, route = sys.argv[1:]
assert lane == "ordinary" and route in ("default-make", "source-script")
cfg = json.loads(Path(__file__).with_name("scope.json").read_bytes())
root = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "native-fixture-output"
out.mkdir()
assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == cfg["host"]
assert json.loads(Path("Meta/tools-release.json").read_bytes()) == cfg["archive"]
subprocess.run(["make", "install-tools"], check=True)
assert Path("tools/.release-sha256").read_text().strip() == cfg["archive"]["sha256"]
pin = cfg["tested"]
archive = out.parent / "scoped-fixture.tar.gz"
subprocess.run(["gh", "release", "download", pin["version"], "-R", "the-omega-institute/trureturing-tools",
                "-p", "trureturing-tools.tar.gz", "-O", archive], check=True)
with archive.open("rb") as f:
    assert hashlib.file_digest(f, "sha256").hexdigest() == pin["sha256"]
helper = Path("tools/lean-inspector/tests/test_native_support.py")
with tarfile.open(archive) as tar:
    raw = tar.extractfile(str(helper)).read()
assert hashlib.sha256(raw).hexdigest() == cfg["helper"]
helper.write_bytes(raw)

scenario = Path(cfg["scenario"])
assert subprocess.check_output(["git", "hash-object", scenario], text=True).strip() == cfg["scenario_blob"]
code = scenario.read_text()
original = "['make', 'lean-report-scoped', 'LEAN_TARGETS=' + targets]"
assert code.count(original) == 1
if route == "source-script":
    code = code.replace(original, "['tools/scripts/report/lean-report-scoped.sh', '--targets', targets]")

# Save the actual subprocess result before the fixture's existing assertions and cleanup.
start = code.index("    def scoped(self, targets,")
point = code.index("        if success:", start)
observations = """
        import tempfile
        observation = Path(tempfile.mkdtemp(prefix=self._testMethodName + '.', dir=os.environ['SCOPED_ROUTE_LOGS']))
        (observation / 'exit.txt').write_text(str(result.returncode))
        (observation / 'stdout').write_text(result.stdout)
        (observation / 'stderr').write_text(result.stderr)
        (observation / 'targets.txt').write_text(targets)
        if self.logs.is_dir():
            for log in self.logs.glob('*.log'):
                shutil.copyfile(log, observation / log.name)
"""
code = code[:point] + observations + code[point:]
compile(code, str(scenario), "exec")
scenario.write_text(code)
logs = out / "commands"
logs.mkdir()
results = out / "results"
results.mkdir()
selection = "FullyQualifiedName=" + cfg["method"] + "&(DisplayName~test_native_default_make_reuses|DisplayName~test_native_scoped_retry_after_contention)"
project = root / "tools/tests/StrataLint.Lean.Tests/StrataLint.Lean.Tests.csproj"
command = ["make", "-C", "tools", "test", "TEST_PROJECT=" + str(project), "TEST_FILTER=" + selection]
with (out / "stdout").open("wb") as stdout, (out / "stderr").open("wb") as stderr:
    proc = subprocess.run(command, env=os.environ | {"SCOPED_ROUTE_LOGS": str(logs), "TEST_RESULTS_DIRECTORY": str(results)},
                          stdout=stdout, stderr=stderr, timeout=16200)
rows = {}
for trx in results.rglob("*.trx"):
    for row in ET.parse(trx).findall(".//{*}UnitTestResult"):
        key = row.attrib["testId"]
        assert key not in rows
        rows[key] = {"name": row.attrib["testName"], "outcome": row.attrib["outcome"],
                     "duration": row.attrib.get("duration"), "message": row.findtext("./{*}Output/{*}ErrorInfo/{*}Message") or ""}
receipt = {"route": route, "host": cfg["host"], "tested": pin, "archive": cfg["archive"],
           "helper": cfg["helper"], "original_fixture": cfg["scenario_blob"], "command": command,
           "exit": proc.returncode, "tests": rows}
(out / "result.json").write_text(json.dumps(receipt, indent=2) + "\n")
assert {key: row["name"] for key, row in rows.items()} == cfg["cases"]
print(route, {key: row["outcome"] for key, row in rows.items()}, flush=True)
