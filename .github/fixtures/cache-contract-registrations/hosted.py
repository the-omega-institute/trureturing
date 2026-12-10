"""Measure the Lean project's producer inputs on the historical ordinary host."""
from pathlib import Path
from xml.etree import ElementTree
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess

host = Path.cwd()
producer = host.parent / "tools-source"
controls = host.parent / "controls/.github/fixtures/cache-contract-registrations"
spec = json.loads((controls / "lean-test-inputs.json").read_bytes())
system = {"Linux": "ubuntu-24.04-arm", "Darwin": "macos-26"}[platform.system()]
scratch = Path(os.environ["RUNNER_TEMP"])
output = scratch / "cache-contract-registrations"
output.mkdir()
project = "tools/tests/StrataLint.Lean.Tests"
suite = "StrataLint.Lean.Tests"
history = spec["history"][system]

def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args])

def save(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n")

def identity(directory):
    return git(directory, "rev-parse", "HEAD").decode().strip()

assert identity(host) == spec["host"] and identity(producer) == spec["producer"]
assert shutil.which("lake") and shutil.which("elan")
assert not (host / "tools").exists()
(host / "Meta/tools-release.json").unlink()
git(host, "fetch", "--no-tags", "--depth=1", str(producer), spec["producer"])
git(host, "restore", "--staged", "--worktree", "--source=" + spec["producer"], "--", "tools")
subprocess.run(["dotnet", "build", f"{project}/{suite}.csproj", "-c", "Release",
                "-p:RestoreLockedMode=true", "-nr:false"], cwd=producer, check=True)
binary = host / "build/detached-lean-tests"
shutil.copytree(producer / project / "bin/Release/net10.0", binary, symlinks=True)
dll = binary / (suite + ".dll")
cli = binary / "StrataLint.Lean.dll"
assert dll.is_file() and cli.is_file() and cli.with_suffix(".runtimeconfig.json").is_file()
assets = json.loads((producer / project / "obj/project.assets.json").read_bytes())
environment = os.environ | {"NUGET_PACKAGES": assets["project"]["restore"]["packagesPath"],
                            "STRATALINT_NATIVE_DOTNET_CLI": str(cli), "TRURETURING_TEST_CHECKOUT": str(host),
                            "PYTHONDONTWRITEBYTECODE": "1"}
assert Path(environment["NUGET_PACKAGES"]).is_dir()
def measure(label, expression=None):
    dest = output / label
    dest.mkdir()
    command = ["dotnet", "vstest", str(dll), "--Logger:trx;LogFileName=observed.trx",
               f"--ResultsDirectory:{dest}"]
    if expression:
        command.append("--TestCaseFilter:" + expression)
    with (dest / "console").open("wb") as log:
        result = subprocess.run(command, cwd=host, env=environment, stdout=log, stderr=subprocess.STDOUT)
    trx = dest / "observed.trx"
    if not trx.is_file():
        raise RuntimeError(f"{label} produced no TRX, exit {result.returncode}: " +
                           (dest / "console").read_text(errors="replace")[-3500:])
    document = ElementTree.parse(trx)
    methods = {t.attrib["id"]: Path(t.find("{*}TestMethod").attrib["codeBase"])
               for t in document.findall(".//{*}UnitTest")}
    rows = {}
    for case in document.findall(".//{*}UnitTestResult"):
        key = case.attrib["testId"]
        assert key not in rows and methods[key] == dll
        rows[key] = [case.attrib["testName"], case.attrib["outcome"]]
    save(dest / "cases.json", {"exit": result.returncode, "tests": rows})
    return rows

tracked = [name for name in git(producer, "ls-files", "-z", "--", "tools").decode().split("\0")
           if name and not (host / name).is_symlink() and (host / name).is_file()]
old_time = 946684800_000000000
def reset_access(path):
    os.utime(path, ns=(old_time, path.stat().st_mtime_ns))
probe = output / "atime-control"
probe.write_text("read")
reset_access(probe)
assert probe.read_text() == "read" and probe.stat().st_atime_ns != old_time
for name in tracked:
    reset_access(host / name)
original = measure("all-producer-inputs")
read_paths = {name for name in tracked if (host / name).stat().st_atime_ns != old_time}
literal = set()
for path in (producer / project).rglob("*.cs"):
    if "obj" in path.parts or "bin" in path.parts:
        continue
    literal.update(name for name in re.findall(r'"(tools/[a-zA-Z0-9_./-]+)"', path.read_text())
                   if name in tracked)
materials = sorted(read_paths | literal)
assert materials and len(materials) < len(tracked)
files = {name: {"sha256": hashlib.sha256((producer/name).read_bytes()).hexdigest(),
                "executable": os.access(producer/name, os.X_OK)} for name in materials}
save(output / "input-files.json", {"producer": spec["producer"], "files": files,
                                   "read": sorted(read_paths), "literal": sorted(literal)})
(host / "tools").rename(scratch / "original-lean-test-sources")
for name, manifest in files.items():
    target = host / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(producer / name, target)
    assert os.access(target, os.X_OK) == manifest["executable"]
    assert hashlib.sha256(target.read_bytes()).hexdigest() == manifest["sha256"]
reduced = measure("selected-inputs")
assert {k:v[0] for k,v in original.items()} == {k:v[0] for k,v in history.items()}
assert {k:v[0] for k,v in reduced.items()} == {k:v[0] for k,v in history.items()}

selected = spec["selected"]
condition = "FullyQualifiedName=" + history[selected][0]
filtered = measure("filtered", condition)
empty = measure("no-match", "FullyQualifiedName=Documented.Missing.Scenario")
assert selected in reduced and filtered == {selected: history[selected]} and not empty
def differences(expected, actual):
    return {key: [expected.get(key), actual.get(key)] for key in expected.keys() | actual.keys()
            if expected.get(key) != actual.get(key)}
save(output / "measured.json", {"host": spec["host"], "producer": spec["producer"],
     "historical": len(history), "all": len(original), "selected": len(reduced),
     "files": len(files), "full_vs_history": differences(history,original),
     "selected_vs_full": differences(original,reduced), "filtered": selected,
     "assembly": hashlib.sha256(dll.read_bytes()).hexdigest()})
