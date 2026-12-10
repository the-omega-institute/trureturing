from pathlib import Path
from xml.etree import ElementTree as ET
import hashlib
import json
import os
import platform
import shutil
import subprocess

host=Path.cwd()
producer=host.parent/"tools-source"
fixture=host.parent/"controls/.github/fixtures/cache-contract-registrations"
data=json.loads((fixture/"workflow-materials.json").read_bytes())
system={"Darwin":"macos-26","Linux":"ubuntu-24.04-arm"}[platform.system()]
runner=Path(os.environ["RUNNER_TEMP"])
results=runner/"cache-contract-registrations"
results.mkdir()
owner="StrataLint.WorkflowScript.Tests"
binary=runner/"managed-workflow-tests"
assert subprocess.check_output(["git","-C",producer,"rev-parse","HEAD"],text=True).strip()==data["source"]
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==data["host"]
subprocess.run(["dotnet","build",f"tools/tests/{owner}/{owner}.csproj","-c","Release","-p:RestoreLockedMode=true",
                "-p:SatelliteResourceLanguages=en","-p:UseAppHost=false",f"-p:OutDir={binary}/","-nr:false"],cwd=producer,check=True)
(host/"Meta/tools-release.json").unlink()
assert not (host/"tools").exists()
view=runner/"workflow consumer"
view.mkdir()
for path in host.iterdir():
    if path.name not in ("tools","build"):
        (view/path.name).symlink_to(path,target_is_directory=path.is_dir())
for logical,item in data["files"].items():
    source=producer/logical
    assert hashlib.sha256(source.read_bytes()).hexdigest()==item["sha256"]
    dest=view/logical
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(source,dest)
    assert os.access(dest,os.X_OK) == item["executable"]
dll=binary/(owner+".dll")
expected=data["cases"][system]
def measure(label, expression=None):
    out=results/label
    out.mkdir()
    args=["dotnet","vstest",dll,"--logger:trx;LogFileName=result.trx",f"--ResultsDirectory:{out}"]
    if expression: args.append("--TestCaseFilter:"+expression)
    with (out/"console").open("wb") as output:
        run=subprocess.run(args,cwd=host,env=os.environ|{"TRURETURING_WORKFLOW_SCRIPT_TEST_CHECKOUT":str(view)},
                           stdout=output,stderr=subprocess.STDOUT)
    doc=ET.parse(out/"result.trx")
    methods={v.attrib["id"]:v.find("{*}TestMethod").attrib["codeBase"] for v in doc.findall(".//{*}UnitTest")}
    rows={}
    for v in doc.findall(".//{*}UnitTestResult"):
        key=v.attrib["testId"]
        assert key not in rows and Path(methods[key])==dll
        rows[key]=[v.attrib["testName"],v.attrib["outcome"]]
    (out/"measured.json").write_text(json.dumps(dict(exit=run.returncode,tests=rows),indent=2))
    return run.returncode,rows

status,cases=measure("full")
assert status==1 and cases==expected,(len(cases),{k:v for k,v in cases.items() if expected.get(k)!=v},sorted(expected.keys()-cases.keys()))
key="87ce106b-45fb-e1ff-c8ab-de82b53a6129"
condition="FullyQualifiedName="+expected[key][0]
assert measure("filtered",condition)==(0,{key:expected[key]})
assert measure("empty","FullyQualifiedName=Documented.Missing.Scenario")== (0,{})
path=view/"tools/scripts/agent/test_xi_quantization.py"
source=producer/path.relative_to(view)
path.unlink()
assert measure("missing",condition)==(1,{key:[expected[key][0],"Failed"]})
shutil.copy2(source,path)
assert measure("restored",condition)==(0,{key:expected[key]})
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
(results/"measured.json").write_text(json.dumps(dict(source=data["source"],host=data["host"],files=len(data["files"]),
            tests=len(cases),passed=sum(x[1]=="Passed" for x in cases.values()),filtered=key,restored=True),indent=2))
