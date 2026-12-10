"""Run the same published architecture assembly against three real source inventories."""
from pathlib import Path
from xml.etree import ElementTree
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tarfile

host = Path.cwd()
producer = host.parent/"tools-source"
fixture = host.parent/"controls/.github/fixtures/cache-contract-registrations"
spec = json.loads((fixture/"architecture-inputs.json").read_bytes())
scratch = Path(os.environ["RUNNER_TEMP"])
output = scratch/"cache-contract-registrations"
output.mkdir()
system = {"Darwin": "macos-26", "Linux": "ubuntu-24.04-arm"}[platform.system()]

def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()

assert git(host, "rev-parse", "HEAD") == spec["host"]
assert git(producer, "rev-parse", "HEAD") == spec["managed"]
asset = spec["assets"][system]
subprocess.run(["gh", "release", "download", spec["tag"], "-R", spec["owner"], "-p", asset["name"],
                "--dir", scratch], check=True)
archive = scratch/asset["name"]
with archive.open("rb") as stream:
    assert hashlib.file_digest(stream, "sha256").hexdigest() == asset["sha256"]
owner = "StrataLint.ArchitectureTests"
binaries = host/"build"/"issued-architecture-tests"
binaries.mkdir(parents=True)
with tarfile.open(archive) as package:
    for folder in ("check-fast/assemblies", "managed"):
        for item in package:
            path = Path(item.name)
            if item.isfile() and path.parent.as_posix()==folder and (folder != "managed" or path.suffix==".dll"):
                dest = binaries/path.name
                if not dest.exists():
                    with dest.open("wb") as out:
                        shutil.copyfileobj(package.extractfile(item), out)
dll = binaries/(owner+".dll")
assert dll.is_file()
history = spec["history"][system]
selected = spec["selected"]
def measure(label, expression=None):
    area = output/label
    area.mkdir()
    command = ["dotnet","vstest", dll, "--Logger:trx;LogFileName=result.trx", f"--ResultsDirectory:{area}"]
    if expression:
        command.append("--TestCaseFilter:"+expression)
    with (area/"console").open("wb") as log:
        result=subprocess.run(command,cwd=host,stdout=log,stderr=subprocess.STDOUT)
    doc=ElementTree.parse(area/"result.trx")
    routes={t.attrib["id"]:Path(t.find("{*}TestMethod").attrib["codeBase"]) for t in doc.findall(".//{*}UnitTest")}
    tests={}
    for t in doc.findall(".//{*}UnitTestResult"):
        key=t.attrib["testId"]
        assert key not in tests and routes[key]==dll
        tests[key]=[t.attrib["testName"],t.attrib["outcome"]]
    row={"exit":result.returncode,"tests":tests}
    (area/"measured.json").write_text(json.dumps(row,indent=2))
    return row

aggregate_pin = host / "Meta/tools-release.json"
original = json.loads(aggregate_pin.read_bytes())
assert original["source_sha"] == spec["managed"]
aggregate_pin.unlink()
assert not (host / "tools").exists()
git(host, "fetch", "--no-tags", "--depth=1", str(producer), spec["managed"])
git(host, "restore", "--source=" + spec["managed"], "--staged", "--worktree", "--", "tools")
tree = git(host, "write-tree")
assert git(host, "rev-parse", tree + ":tools") == git(producer, "rev-parse", "HEAD:tools")
registered = measure("matched-index")
assert registered["tests"] == history and registered["exit"] == 0
expression = "FullyQualifiedName=" + history[selected][0]
exact = measure("matched-filter", expression)
assert exact == {"exit": 0, "tests": {selected: history[selected]}}
empty = measure("empty-filter", "FullyQualifiedName=Documented.Missing.Scenario")
assert not empty["tests"]
solution = "tools/StrataLint.sln"
(host / solution).unlink()
withdrawn = measure("no-solution", expression)
assert withdrawn["exit"] != 0 and withdrawn["tests"] == {selected: [history[selected][0], "Failed"]}
git(host, "restore", "--worktree", "--", solution)
restored = measure("restored-solution", expression)
assert restored == exact and git(host, "write-tree") == tree
(output/"measured.json").write_text(json.dumps({
    "host": spec["host"], "managed": spec["managed"], "assembly_source": spec["assembly_source"],
    "tree": tree, "tools_tree": git(producer, "rev-parse", "HEAD:tools"),
    "archive_sha256": asset["sha256"], "assembly_sha256": hashlib.sha256(dll.read_bytes()).hexdigest(),
    "full": len(registered["tests"]), "filtered": selected, "empty_exit": empty["exit"],
    "missing_solution_exit": withdrawn["exit"], "restored": restored == exact
}, indent=2))
