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
data=json.loads((fixture/"script-project-inputs.json").read_bytes())
system={"Darwin":"macos-26","Linux":"ubuntu-24.04-arm"}[platform.system()]
runner=Path(os.environ["RUNNER_TEMP"])
results=runner/"cache-contract-registrations"
results.mkdir()
owner="StrataLint.ScriptTests"
binary=runner/"managed-script-tests"
assert subprocess.check_output(["git","-C",producer,"rev-parse","HEAD"],text=True).strip()==data["source"]
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==data["host"]
subprocess.run(["dotnet","build",f"tools/tests/{owner}/{owner}.csproj","-c","Release","-p:RestoreLockedMode=true",
                "-p:SatelliteResourceLanguages=en",f"-p:OutDir={binary}/","-nr:false"],cwd=producer,check=True)
(host/"Meta/tools-release.json").unlink()
assert not (host/"tools").exists()
view=runner/"ScriptTests consumer"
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
assets=json.loads((producer / ("tools/tests/" + owner) / "obj/project.assets.json").read_bytes())
packages = assets["project"]["restore"]["packagesPath"]
assert Path(packages).is_dir() and os.access(binary/"StrataLint",os.X_OK)
def measure(label, expression=None):
    out=results/label
    out.mkdir()
    args=["dotnet","vstest",dll,"--logger:trx;LogFileName=result.trx",f"--ResultsDirectory:{out}"]
    if expression: args.append("--TestCaseFilter:"+expression)
    with (out/"console").open("wb") as output:
        run=subprocess.run(args,cwd=host,env=os.environ|{"TRURETURING_TEST_CHECKOUT":str(view),"NUGET_PACKAGES":packages,"PYTHONDONTWRITEBYTECODE":"1"},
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
assert cases.keys()==expected.keys() and all(v[0]==expected[k][0] for k,v in cases.items())
differences = {k:[expected[k],v] for k,v in cases.items() if expected[k]!=v}
key="0c2c7710-c605-7c9b-dc0d-6ea26f5212df"
condition="FullyQualifiedName="+expected[key][0]
assert measure("filtered",condition)==(0,{key:expected[key]})
assert measure("empty","FullyQualifiedName=Documented.Missing.Scenario")== (0,{})
path=view/"tools/tests/StrataLint.ScriptTests/Fixtures/contribution_queue_contract.py"
source=producer/path.relative_to(view)
path.unlink()
assert measure("missing",condition)==(1,{key:[expected[key][0],"Failed"]})
shutil.copy2(source,path)
assert measure("restored",condition)==(0,{key:expected[key]})
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
(results/"measured.json").write_text(json.dumps(dict(source=data["source"],host=data["host"],files=len(data["files"]),
            tests=len(cases),differences=differences,exit=status,passed=sum(x[1]=="Passed" for x in cases.values()),filtered=key,restored=True),indent=2))

assert not differences and status==1, "Detached ScriptTests outcomes differ from the original project"
