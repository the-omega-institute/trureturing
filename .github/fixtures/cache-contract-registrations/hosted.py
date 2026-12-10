"""Run the issued WorkflowScript assembly against the historical consumer before and after restoring its producer sources."""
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
spec = json.loads((fixture/"workflow-script-inputs.json").read_bytes())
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
owner = "StrataLint.WorkflowScript.Tests"
binaries = host/"build"/"issued-workflow-script-tests"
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

# Measure the released suite from the same host against the exact fixed producer files.
lock=host/"Meta/tools-release.json"
lock.unlink()
assert not (host/"tools").exists()
git(host,"fetch","--no-tags","--depth=1",str(producer),spec["managed"])
git(host,"restore","--source="+spec["managed"],"--staged","--worktree","--","tools")
paths=git(host,"ls-files","-z","--","tools").strip("\0").split("\0")
tracked=[host/p for p in paths if (host/p).is_file() and not (host/p).is_symlink()]
old_time=946684800_000000000
def mark(p):
    os.utime(p,ns=(old_time,p.stat().st_mtime_ns))
probe=output/"atime-read"
probe.write_bytes(b"probe")
mark(probe)
probe.read_bytes()
atime_usable=probe.stat().st_atime_ns!=old_time
for path in tracked: mark(path)
original=measure("with-producer-sources")
assert original["tests"]==history and original["exit"]==1
used={p.relative_to(host).as_posix() for p in tracked if p.stat().st_atime_ns!=old_time}
# Existence checks do not open files. Include concrete repository paths from the suite.
import re
project=producer/"tools/tests/StrataLint.WorkflowScript.Tests"
literal=set()
for path in project.glob("*.cs"):
    for value in re.findall(r'"(tools/[A-Za-z0-9./_-]+)"',path.read_text()):
        if (producer/value).is_file(): literal.add(value)
materials=sorted(used|literal)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
files={p:dict(sha256=digest(producer/p),executable=os.access(producer/p,os.X_OK)) for p in materials}
(output/"input-files.json").write_text(json.dumps(dict(managed=spec["managed"],host=spec["host"],
    usable_atime=atime_usable,read=sorted(used),literal=sorted(literal),files=files),indent=2))
assert 0<len(files)<len(tracked), (len(files),len(tracked))
# Exercise the selected files at their original relative paths without an aggregate installation.
(host/"tools").rename(scratch/"all-workflow-source-files")
for name,expected in files.items():
    destination=host/name
    destination.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(producer/name,destination)
    assert digest(destination)==expected["sha256"]
reduced=measure("selected-inputs")
filtered=measure("filtered","FullyQualifiedName="+history[selected][0])
empty=measure("no-match","FullyQualifiedName=Documented.Missing.Scenario")
assert set(filtered["tests"])=={selected} and not empty["tests"]
summary=dict(managed=spec["managed"],host=spec["host"],archive=asset["sha256"],assembly=digest(dll),platform=system,
             selected_files=len(files),tracked_files=len(tracked),measured_access=atime_usable,
             historical=len(history),counts={s:sum(v[1]==s for v in reduced["tests"].values()) for s in ("Passed","Failed","NotExecuted")},
             missing=sorted(history.keys()-reduced["tests"].keys()),added=sorted(reduced["tests"].keys()-history.keys()),
             changed={k:[history[k],reduced["tests"][k]] for k in history.keys()&reduced["tests"].keys() if history[k]!=reduced["tests"][k]},
             filtered=filtered,empty=empty)
(output/"measured.json").write_text(json.dumps(summary,indent=2))
