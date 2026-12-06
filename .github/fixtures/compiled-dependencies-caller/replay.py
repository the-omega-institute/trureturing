"""Compare the public compiled-dependencies Make entry in the same two-module native fixture."""
from pathlib import Path
import json
import os
import subprocess
import sys

root = Path.cwd()
area = Path(os.environ["RUNNER_TEMP"]) / "compiled-caller"
area.mkdir()
new_pin = Path(sys.argv[1]).resolve()
host_pin = root / "Meta/tools-release.json"
baseline_pin = host_pin.read_bytes()
expected_blob = subprocess.check_output(["git", "rev-parse", "HEAD:Meta/tools-release.json"], text=True).strip()
assert json.loads(new_pin.read_bytes())["previous_pin"] == expected_blob
assert json.loads(new_pin.read_bytes())["version"].startswith("v0.1.1-pr.136.")
component = Path(".config/mise/conf.d/compiled-dependencies.toml")
profile = component.read_bytes()
callers = {}
for label, pin in [("original", baseline_pin), ("candidate", new_pin.read_bytes())]:
    host_pin.write_bytes(pin)
    subprocess.run(["make", "install-tools"], check=True)
    callers[label] = (root / "tools/Makefile").read_bytes()
assert callers["original"] != callers["candidate"]
subprocess.run(["make", "-C", "tools", "dotnet", "DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj"], check=True)
sys.path.insert(0, str(root / "tools/scripts/agent/research_readouts"))
from test_compiled_dependencies import DependencyEntryTests

DependencyEntryTests.setUpClass()
os.environ["TRURETURING_REG_CONFIG_DIR"] = str(root / ".config/mise/conf.d")
native = DependencyEntryTests("test_production_entry_reads_value_users_separately_from_types_and_imports")
native.setUp()
try:
    instance, revision = native.fixture, native.revision
    config = instance.root / component
    config.parent.mkdir(exist_ok=True, parents=True)
    config.write_bytes(profile)
    subprocess.run(["mise", "trust", str(config)], check=True)
    modules = ["LeanInformationAuditRegTests.DependencyFixtures.Base", "LeanInformationAuditRegTests.DependencyFixtures.Users"]
    targets = ["DependencyFixture.seed", "DependencyFixture.Token"]
    previous = {}
    for lab in ["original", "candidate", "rollback"]:
        entry = callers["original" if lab == "original" else "candidate"]
        (instance.root / "tools/Makefile").write_bytes(entry)
        if lab == "rollback":
            config.unlink()
        for case, rev, selected, no_build, expected in [
            ("positive", revision, targets, "0", 0),
            ("repeat", revision, targets, "0", 0),
            ("unknown", revision, ["DependencyFixture.missingDeclaration"], "0", 2),
            ("no-build", revision, targets, "1", 2),
            ("wrong-revision", "0" * 40, targets, "0", 2),
        ]:
            label = lab + "-" + case
            request = dict(revision=rev, domain=dict(modules=modules, complete=True), targets=selected)
            command = ["make", "-s", "--no-print-directory", "-C", "tools", "compiled-dependencies", "DEPENDENCY_NO_BUILD=" + no_build]
            trace = area / (label + ".execve")
            if case == "positive":
                command = ["strace", "-f", "-qq", "-e", "trace=execve", "-s", "280", "-o", str(trace), *command]
            with (area / (label + ".stderr")).open("wb") as stderr:
                result = subprocess.run(command, cwd=instance.root, env={**instance.env, "MISE_ACTIVATE_AGGRESSIVE":"1"},
                                        input=json.dumps(request).encode(), stdout=subprocess.PIPE, stderr=stderr)
            (area / (label + ".json")).write_bytes(result.stdout)
            assert result.returncode == expected, (label, result.returncode)
            observed = json.loads(result.stdout)
            counts = [q["external_value_user_count"] for q in observed["queries"]]
            if expected == 0:
                assert observed["complete"] and len(observed["declarations"]) == 22 and counts == [3, 0], label
            else:
                assert not observed["complete"] and all(c is None for c in counts), label
            if lab == "original":
                previous[case] = observed
            else:
                assert observed == previous[case], label
            if case == "repeat":
                assert observed == previous["positive"]
            if case == "positive":
                calls = []
                waiting = set()
                for line in trace.read_text().splitlines():
                    pid = line.split()[0]
                    if '/trureturing-compiled-dependencies",' in line or (pid in waiting and "<... execve resumed>" in line):
                        if "<unfinished ...>" in line:
                            waiting.add(pid)
                        else:
                            waiting.discard(pid)
                            if line.rstrip().endswith("= 0"):
                                calls.append(line)
                trace.unlink()
                (area / (label + ".native-calls")).write_text("\n".join(calls))
                assert len(calls) == int(lab == "candidate"), (lab, calls)
            print(label, result.returncode, len(observed["declarations"]), counts, flush=True)
finally:
    native.doCleanups()
    host_pin.write_bytes(baseline_pin)
print("COMPILED_CALLER_COMPARISON_OK", flush=True)
