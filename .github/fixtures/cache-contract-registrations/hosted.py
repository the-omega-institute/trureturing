"""Run the issued check-fast StrataLint.Tests assembly against the historical consumer before and after restoring its producer sources."""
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
spec = json.loads((fixture/"core-test-inputs.json").read_bytes())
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
owner = "StrataLint.Tests"
binaries = host/"build"/"issued-core-tests"
binaries.mkdir(parents=True)
with tarfile.open(archive) as package:
    for folder in ("check-fast/assemblies", "managed"):
        for item in package:
            path = Path(item.name)
            if item.isfile() and path.parent.as_posix()==folder and (folder != "managed" or path.suffix==".dll" or path.name == "StrataLint.Lean.runtimeconfig.json"):
                dest = binaries/path.name
                if not dest.exists():
                    with dest.open("wb") as out:
                        shutil.copyfileobj(package.extractfile(item), out)
    direct = {"StrataLint", "StrataLint.runtimeconfig.json", "StrataLint.deps.json"}
    supplied = {}
    for item in package:
        name = item.name.removeprefix("project-tests/assemblies/")
        if name == item.name or not item.isfile():
            continue
        if name not in direct and not name.startswith("Scripting/"):
            continue
        assert not Path(name).is_absolute() and ".." not in Path(name).parts
        dest = binaries/name
        dest.parent.mkdir(exist_ok=True, parents=True)
        content = package.extractfile(item).read()
        dest.write_bytes(content)
        dest.chmod(item.mode & 0o777)
        supplied[name] = hashlib.sha256(content).hexdigest()
    assert direct <= supplied.keys() and "Scripting/Analyzers/Dunet/Dunet.Generator.dll" in supplied
(output/"runtime-files.json").write_text(json.dumps(supplied,indent=2))
assert (binaries/"StrataLint.Lean.runtimeconfig.json").is_file()
assert (binaries/"Scripting/Microsoft.CodeAnalysis.CSharp.BannedApiAnalyzers.dll").is_file()
assert shutil.which("lake") and shutil.which("elan")
print(subprocess.check_output(["lake","--version"],cwd=host,text=True).strip(),flush=True)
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
    print("Running", label, flush=True)
    with (area/"console").open("wb") as log:
        result=subprocess.run(command,cwd=host,stdout=log,stderr=subprocess.STDOUT)
    print(label, result.returncode, flush=True)
    if not (area/"result.trx").is_file():
        raise RuntimeError(f"{label} produced no TRX, exit {result.returncode}: " + (area/"console").read_text(errors="replace")[-6000:])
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

# The archive supplies compiled tests only. Keep the original Git index and the host's source bytes visible.
aggregate_pin = host/"Meta/tools-release.json"
aggregate_pin.unlink()
assert not (host/"tools").exists()
clean=measure("withdrawn")
git(host, "fetch", "--no-tags", "--depth=1", str(producer), spec["managed"])
git(host,"restore","--source="+spec["managed"],"--staged","--worktree","--","tools")
# The archived CLI is also invoked at the build path fixed by ArchiveInEnsureChainTests.
def bind_cli():
    path = host / "tools/StrataLint.Cli/bin/Release/net10.0"
    assert not path.exists()
    path.parent.mkdir(parents=True,exist_ok=True)
    path.symlink_to(binaries,target_is_directory=True)
bind_cli()
tracked = [p for p in git(host,"ls-files","-z","--","tools").strip("\0").split("\0")
           if p and not (host/p).is_symlink() and (host/p).is_file()]
epoch = 946684800_000000000
for name in tracked:
    path=host/name
    os.utime(path,ns=(epoch,path.stat().st_mtime_ns))
registered=measure("with-producer-sources")
opened={name for name in tracked if (host/name).stat().st_atime_ns != epoch}
import re
literal=set()
for code in (producer/"tools/tests/StrataLint.Tests").rglob("*.cs"):
    literal.update(name for name in re.findall(r'"(tools/[a-zA-Z0-9_./-]+)"',code.read_text()) if name in tracked)
files=sorted(opened|literal)
manifest={name:{"sha256":hashlib.sha256((producer/name).read_bytes()).hexdigest(),
                "executable":os.access(producer/name,os.X_OK)} for name in files}
(output/"materials.json").write_text(json.dumps({"files":manifest,"read":sorted(opened),"literal":sorted(literal)},indent=2))
(host/"tools").rename(scratch/"complete-core-inputs")
for name in files:
    dest=host/name
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(producer/name,dest)
bind_cli()
reduced=measure("reduced-producer-sources")
exact=measure("filtered","FullyQualifiedName="+history[selected][0])
empty=measure("no-match","FullyQualifiedName=Documented.Missing.Scenario")
assert exact["tests"] == {selected: reduced["tests"][selected]} and empty["tests"]=={}
assert selected in registered["tests"] and selected in clean["tests"]
summary={"source":spec["managed"],"host":spec["host"],"archive_sha256":asset["sha256"],
         "assembly_sha256":hashlib.sha256(dll.read_bytes()).hexdigest(),"historical":len(history)}
for label,row in (("withdrawn",clean),("with_producer",registered),("reduced",reduced)):
    summary[label]={"exit":row["exit"],"counts":{v:sum(y[1]==v for y in row["tests"].values())
                                                 for v in {x[1] for x in row["tests"].values()}},
                    "added":sorted(row["tests"].keys()-history.keys()),
                    "removed":sorted(history.keys()-row["tests"].keys()),
                    "changes":{k:[history[k],row["tests"][k]] for k in row["tests"].keys() & history.keys()
                               if history[k]!=row["tests"][k]}}
summary["files"]=len(files)
assert len(history) == 1717
(output/"measured.json").write_text(json.dumps(summary,indent=2))
