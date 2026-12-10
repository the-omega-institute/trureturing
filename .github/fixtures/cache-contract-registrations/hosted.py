"""Verify the Lean project from its 70 inputs, checkout and installed runtime."""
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
spec = json.loads((controls / "lean-runtime.json").read_bytes())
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

assert identity(host) == spec["host"] and identity(producer) == spec["source"]
assert shutil.which("lake") and shutil.which("elan")
assert not (host / "tools").exists()
(host / "Meta/tools-release.json").unlink()
subprocess.run(["dotnet", "build", f"{project}/{suite}.csproj", "-c", "Release",
                "-p:RestoreLockedMode=true", "-nr:false"], cwd=producer, check=True)
binary = scratch / "detached-lean-tests"
shutil.copytree(producer / project / "bin/Release/net10.0", binary, symlinks=True)
dll = binary / (suite + ".dll")
cli = binary / "StrataLint.Lean.dll"
assert dll.is_file() and cli.is_file() and cli.with_suffix(".runtimeconfig.json").is_file()
assets = json.loads((producer / project / "obj/project.assets.json").read_bytes())
view = scratch / "Lean installed consumer"
view.mkdir()
for entry in host.iterdir():
    if entry.name not in ("tools", "build"):
        (view / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())
for name, material in spec["files"].items():
    path = producer/name
    assert not path.is_symlink() and path.is_file()
    assert hashlib.sha256(path.read_bytes()).hexdigest() == material["sha256"]
    target = view/name
    target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(path,target)
    assert os.access(target,os.X_OK) == material["executable"]
cli_directory = view/"tools/StrataLint.Lean/bin/Release/net10.0"
cli_directory.parent.mkdir(parents=True,exist_ok=True)
cli_directory.symlink_to(binary,target_is_directory=True)
environment = os.environ | {"NUGET_PACKAGES": assets["project"]["restore"]["packagesPath"],
                            "TRURETURING_TEST_CHECKOUT": str(view),
                            "PYTHONDONTWRITEBYTECODE": "1"}
environment.pop("STRATALINT_NATIVE_SOURCE_ROOT",None)
environment.pop("STRATALINT_NATIVE_DOTNET_CLI",None)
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
    return result.returncode, rows

full_exit, full = measure("installed")
differences = {k:[history.get(k),full.get(k)] for k in history.keys() | full.keys() if history.get(k)!=full.get(k)}
save(output/"full-differences.json", differences)
assert len(full)==111 and full_exit==1 and not differences, differences
key = spec["affected"]
selected = {key:history[key]}
condition = "DisplayName~test_selected_utility_discovery_uses_production_re"
assert measure("filtered", condition)==(0,selected)
assert measure("empty", "FullyQualifiedName=Documented.Missing.Scenario")==(0,{})
cli_directory.unlink()
try:
    assert measure("withdrawn", condition)==(1,{key:[history[key][0],"Failed"]})
    assert b"StrataLint.Lean.dll" in (output/"withdrawn/observed.trx").read_bytes()
finally:
    cli_directory.symlink_to(binary,target_is_directory=True)
assert measure("restored", condition)==(0,selected)
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
save(output/"measured.json",dict(source=spec["source"], host=spec["host"], files=len(spec["files"]),
     tests=full, exit=full_exit, selected=key, withdrawn=True, restored=True))
