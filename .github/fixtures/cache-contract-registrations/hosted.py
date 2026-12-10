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
    allowlist = binaries/"Scripting/ScribeScriptAllowlist.txt"
    content = package.extractfile("managed/Scripting/ScribeScriptAllowlist.txt").read()
    assert content == (producer/"tools/Architecture/ScribeScriptAllowlist.txt").read_bytes()
    allowlist.write_bytes(content)
    supplied["Scripting/ScribeScriptAllowlist.txt"] = hashlib.sha256(content).hexdigest()
    for member, digest in {'managed/Scripting/BannedSymbols.txt': '4a7f8b5a7fd72830d798d1f7b4fdeb010ea1be0d089e68e96a6a495451ea646b', 'managed/Scripting/BannedSymbols.Determinism.txt': 'a19be5fdae27542b99514374fa5bb59ae33d66ec0ca956e0e98b0d7afc3056d7', 'managed/Scripting/BannedSymbols.Guid.txt': '2fb1c322931e81e2c258e90468bed4c781adcd900a2fe89bc51478875c34e390'}.items():
        path = member.removeprefix("managed/")
        policy = package.extractfile(member).read()
        assert hashlib.sha256(policy).hexdigest() == digest
        assert policy == (producer/"tools/Architecture"/Path(path).name).read_bytes()
        (binaries/path).write_bytes(policy)
        supplied[path] = digest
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


(host/"Meta/tools-release.json").unlink()
assert not (host/"tools").exists()
inputs = json.loads((fixture/"core-materials.json").read_bytes())
assert len(inputs) == 90
for name, props in inputs.items():
    assert name.startswith("tools/") and all(part not in ("", ".", "..") for part in name.split("/"))
    source = producer/name
    assert not source.is_symlink() and source.is_file()
    assert hashlib.sha256(source.read_bytes()).hexdigest() == props["sha256"]
    dest = host/name
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(source,dest)
    assert os.access(dest,os.X_OK) == props["executable"]
cli_path = host/"tools/StrataLint.Cli/bin/Release/net10.0"
cli_path.parent.mkdir(parents=True,exist_ok=True)
cli_path.symlink_to(binaries,target_is_directory=True)
full = measure("registered-inputs")
assert len(full["tests"]) == 1737
control = json.loads((fixture/"core-source-make.json").read_bytes())[system]
assert control["source"] == spec["managed"] and control["host"] == spec["host"]
different = {k:[control["tests"].get(k),v] for k,v in full["tests"].items() if control["tests"].get(k) != v}
assert full["tests"] == control["tests"], different
key = "f2d9ef86-c809-b9a0-ad39-a346e6a08150"
case = full["tests"][key]
expression = "FullyQualifiedName=" + case[0]
selected = measure("allowlist-selected",expression)
assert selected == {"exit":0,"tests":{key:[case[0],"Passed"]}} and case[1] == "Passed", selected
allowlist.unlink()
try:
    missing = measure("allowlist-withdrawn",expression)
    assert missing == {"exit":1,"tests":{key:[case[0],"Failed"]}} and b"ScribeScriptAllowlist.txt" in (output/"allowlist-withdrawn/result.trx").read_bytes()
finally:
    allowlist.write_bytes(content)
assert measure("allowlist-restored",expression) == selected
counts = {s:sum(x[1]==s for x in full["tests"].values()) for s in {x[1] for x in full["tests"].values()}}
assert full["exit"] == (1 if counts.get("Failed") else 0)
report = {"host":spec["host"], "source":spec["managed"], "files":len(inputs), "archive_sha256":asset["sha256"],
          "assembly_sha256":hashlib.sha256(dll.read_bytes()).hexdigest(), "counts":counts, "full_exit":full["exit"],
          "selected":key, "restored":True}
(output/"measured.json").write_text(json.dumps(report,indent=2)+"\n")
