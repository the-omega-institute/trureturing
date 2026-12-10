"""Compare the released build-lock provider and the historical Lean cache project."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess
from xml.etree import ElementTree

host = Path.cwd()
producer = host.parent / "tools-source"
fixture = host.parent / "controls/.github/fixtures/cache-contract-registrations"
inputs = json.loads((fixture/"lean-cache-inputs.json").read_bytes())
system = {"Linux":"ubuntu-24.04-arm","Darwin":"macos-26"}[platform.system()]
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=host,text=True).strip() == inputs["host"]
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=producer,text=True).strip() == inputs["source"]
scratch = Path(os.environ["RUNNER_TEMP"])
out = scratch/"cache-contract-registrations"
out.mkdir()
work = scratch/"lean-cache-fixture"
work.mkdir()
assembly = "StrataLint.LeanCacheScript.Tests"
binaries = scratch/"issued-lean-cache-project"
project = producer/"tools/tests"/assembly/(assembly+".csproj")
subprocess.run(["dotnet","build",project,"-c","Release","-p:RestoreLockedMode=true",
                "-p:SatelliteResourceLanguages=en",f"-p:OutDir={binaries}/","-nr:false"],cwd=producer,check=True)
profile = work/"Meta/cache-publish-contracts"
profile.mkdir(parents=True)
shutil.copy2(fixture/"build-lock-mise.toml", profile/"mise.toml")
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS":str(profile), "TRURETURING_LEAN_CACHE_SCRIPT_INPUTS":str(work)}
mise = ["mise","--quiet","-C",str(profile)]
subprocess.run([*mise,"install","http:trureturing-cache-publish-contracts"],env=env,check=True)
command = subprocess.check_output([*mise,"which","trureturing-cache-publish-contracts","--tool","http:trureturing-cache-publish-contracts"],env=env,text=True).strip()
assert Path(command).is_absolute() and Path(command).is_file()
env["TRURETURING_CACHE_TEST_CONTRACTS"] = command
shutil.copy2(host/"Makefile",work/"Makefile")
for name, expected in inputs["materials"].items():
    source = producer/name
    assert hashlib.sha256(source.read_bytes()).hexdigest() == expected
    destination = work/name
    destination.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(source,destination)
assert not (work/"tools/tests").exists() and not (work/"Meta/tools-release.json").exists()
history = inputs["history"][system]
key = inputs["selection"]
def run(label, expression=None):
    dest = out/label
    dest.mkdir()
    args = ["dotnet","vstest",binaries/(assembly+".dll"),f"--ResultsDirectory:{dest}","--Logger:trx;LogFileName=project.trx"]
    if expression:
        args.append("--TestCaseFilter:"+expression)
    with (dest/"console").open("wb") as log:
        result = subprocess.run(args,cwd=work,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=1200)
    doc = ElementTree.parse(dest/"project.trx")
    owners = {row.attrib["id"]:Path(row.find("{*}TestMethod").attrib["codeBase"])
              for row in doc.findall(".//{*}UnitTest")}
    rows = {}
    for row in doc.findall(".//{*}UnitTestResult"):
        identity = row.attrib["testId"]
        assert identity not in rows and owners[identity] == binaries/(assembly+".dll")
        rows[identity] = [row.attrib["testName"],row.attrib["outcome"]]
    (dest/"measured.json").write_text(json.dumps({"exit":result.returncode,"tests":rows},indent=2))
    return result.returncode,rows

assert run("historical-inputs") == (1,history)
interface = ".config/mise/conf.d/reg-interface.toml"
live = work/interface
live.parent.mkdir(parents=True)
shutil.copy2(host/interface,live)
full = {i:[row[0],"Passed"] for i,row in history.items()}
assert run("registered-inputs") == (0,full)
expression = "FullyQualifiedName="+history[key][0]
assert run("filtered",expression) == (0,{key:full[key]})
assert run("no-match","FullyQualifiedName=Documented.Missing.Scenario") == (0,{})
live.unlink()
assert run("rollback") == (1,history)
shutil.copy2(host/interface,live)
assert run("restored") == (0,full)
(out/"measured.json").write_text(json.dumps({"source":inputs["source"],"host":inputs["host"],
    "release":inputs["release"],"selected":key,"historical":len(history),"passes_with_profile":len(full),
    "restored":True,"interface_sha256":hashlib.sha256(live.read_bytes()).hexdigest()},indent=2))
