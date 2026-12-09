"""Exercise #209's active Tools Make entry with its currently pinned #188 managed verifier."""
from pathlib import Path
from xml.etree import ElementTree
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tarfile
import tomllib

root=Path.cwd()
tmp=Path(os.environ["RUNNER_TEMP"])
probe=Path(__file__).resolve().parent
out=tmp/"test-evidence-results";out.mkdir()
file="tools/StrataLint.Engineering/EngineeringTestIdentity.cs"
project="tools/tests/StrataLint.Runtime.Tests/StrataLint.Runtime.Tests.csproj"
isolate="StrataLint.Runtime.Tests.BoundedProcessRunnerTests.StreamingOutputDoesNotApplyStderrLimitToStdout"
expected_id="5766e384-4770-949a-9769-1fbdc451bccb"
profile=root/"Meta/admission-test-project"

def sha(raw):return hashlib.sha256(raw).hexdigest()

def capture(label,command,env):
    p=subprocess.run(command,cwd=root,env=env,capture_output=True)
    (out/(label+".stdout")).write_bytes(p.stdout);(out/(label+".stderr")).write_bytes(p.stderr)
    return p

def store():
    (out/"result.json").write_text(json.dumps(result,indent=2)+"\n")

selection=json.loads((probe/"selection.json").read_bytes())
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==selection["host"]
pin=json.loads((root/"Meta/tools-release.json").read_bytes())
assert pin==selection["original"]["pin"] and not (root/"tools").exists()
subprocess.run(["gh","release","download",pin["version"],"-R","the-omega-institute/trureturing-tools","-p","trureturing-tools.tar.gz","-D",tmp],check=True)
archive=tmp/"trureturing-tools.tar.gz";assert sha(archive.read_bytes())==pin["sha256"]
with tarfile.open(archive) as z:z.extractall(root,filter="data")
profile_meta=tomllib.loads((profile/"mise.toml").read_text())["tools"]["http:trureturing-admission"]
assert profile_meta["version"]=="0.1.0-alpha.40.pr.188"
store_root=tmp/"test-evidence-mise";store_root.mkdir()
env=os.environ|{"MISE_CEILING_PATHS":str(profile.parent),"MISE_DATA_DIR":str(store_root/"data"),
                "MISE_CACHE_DIR":str(store_root/"cache"),"MISE_STATE_DIR":str(store_root/"state"),
                "DOTNET_CLI_TELEMETRY_OPTOUT":"1","MSBUILDDISABLENODEREUSE":"1"}
selector=["mise","--quiet","-C",str(profile)]
proof=capture("install",selector+["install","http:trureturing-admission"],env);proof.check_returncode()
program=Path(subprocess.check_output(selector+["which","trureturing-admission","--tool","http:trureturing-admission"],
                                     cwd=root,env=env,text=True).strip())
dll=program.parent/"managed/StrataLint.TestEvidence.dll"
assert dll.is_file()
original=(root/"tools/scripts/dotnet-test.sh").read_bytes()
assert sha(original)==selection["original"]["driver"]
replacement=(probe/"candidate-dotnet-test.sh").read_bytes()
public=json.loads((probe/"public.json").read_bytes())["current-admission-v0.1.0-alpha.40.pr.188"]
assert sha(dll.read_bytes())==public["dll_sha256"]
result={"head":selection["host"],"release":pin,"system":platform.system(),"machine":platform.machine(),
        "published_profile":sha((profile/"mise.toml").read_bytes()),"published_dll":sha(dll.read_bytes()),"phases":{}}
store()
for phase in ("original","adopted","rollback","restored"):
    if phase=="adopted":
        (root/file).unlink()
    current=phase in ("adopted","restored")
    (root/"tools/scripts/dotnet-test.sh").write_bytes(replacement if current else original)
    environment=env|{"TEST_RESULTS_DIRECTORY":str(out/phase)}
    if current:environment["TRURETURING_TEST_EVIDENCE_DLL"]=str(dll)
    command=["make","-C","tools","test","TEST_PROJECT="+project,"TEST_FILTER=FullyQualifiedName="+isolate]
    process=capture(phase,command,environment)
    row={"raw_exit":process.returncode,"argv":command,"identity_source":(root/file).exists(),"script":sha(replacement if current else original),
         "stdout_sha256":sha(process.stdout),"stderr_sha256":sha(process.stderr)}
    result["phases"][phase]=row;store()
    trx,=(out/phase).rglob("*.trx")
    case,=ElementTree.fromstring(trx.read_bytes()).findall(".//{*}UnitTestResult")
    row.update(test_id=case.get("testId"),outcome=case.get("outcome"),trx=str(trx.relative_to(out)),trx_sha256=sha(trx.read_bytes()))
    store()
    assert (case.get("testId"),case.get("testName"),case.get("outcome"))==(expected_id,isolate,"Passed")
    if phase=="rollback":
        assert process.returncode==2 and b"CS0103" in process.stdout and b"EngineeringTestIdentity" in process.stdout
    else:assert process.returncode==0
