"""Run the three registered report-program cases with the issued and repaired assembly."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
import base64
import json
import os
import subprocess

host=Path.cwd()
fx=Path(__file__).resolve().parent
producer=host.parent/"policy-source"
scratch=Path(os.environ["RUNNER_TEMP"])
out=scratch/"cache-contract-registrations"
out.mkdir()
spec=json.loads((fx/"fixture-policy.json").read_bytes())
def git(*args,cwd=host):
    return subprocess.check_output(["git",*args],cwd=cwd,text=True).strip()
assert git("rev-parse","HEAD")==spec["original"] and git("rev-parse","HEAD",cwd=producer)==spec["producer"]
patch=scratch/"candidate.patch"
patch.write_bytes(base64.b64decode((fx/"fixture-policy-host.b64").read_bytes(),validate=True))
git("apply","--index","--",str(patch))
assert git("write-tree")==spec["tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Restore the retired consumer")
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),PYTHONDONTWRITEBYTECODE="1")
suite="StrataLint.RepositoryFileMap.Tests"
project=f"tools/tests/{suite}/{suite}.csproj"
subprocess.run(["mise","--quiet","-C","Meta/admission-test-project","install","http:trureturing-admission"],cwd=host,env=env,check=True)
program=Path(subprocess.check_output(["mise","-C","Meta/admission-test-project","which","trureturing-admission","--tool","http:trureturing-admission"],cwd=host,env=env,text=True).strip()).resolve(strict=True)
fixture=program.parent/"project-tests/lean"/spec["path"]
assert sha256(fixture.read_bytes()).hexdigest()==spec["digest"]
dll=program.parent/"project-tests/assemblies"/(suite+".dll")
selection="FullyQualifiedName~ScopedReportProgramsHaveCanonicalFileMapEntries"
results={}
def invoke(label,assembly,fail):
    folder=out/label;folder.mkdir()
    if assembly==dll:
        args=["make","test-project","TEST_PROJECT="+project,"TEST_FILTER="+selection]
    else:
        args=["dotnet","vstest",assembly,"--TestCaseFilter:"+selection,"--ResultsDirectory:"+str(folder),"--logger:trx;LogFileName=original.trx"]
    with (folder/"test.log").open("wb") as log:
        obs=subprocess.run(args,cwd=host,env=env|dict(TEST_RESULTS_DIRECTORY=str(folder),TRURETURING_FILEMAP_TEST_CHECKOUT=str(host)),stdout=log,stderr=log)
    trx,=folder.rglob("*.trx");raw=trx.read_bytes();xml=ElementTree.fromstring(raw)
    entries={r.get("testId"):[r.get("testName"),r.get("outcome")] for r in xml.findall(".//{*}UnitTestResult")}
    assert len(entries)==3 and all(Path(r.get("codeBase")).resolve()==assembly.resolve() for r in xml.findall(".//{*}TestMethod"))
    assert {key for key,(_,status) in entries.items() if status!="Passed"}==({spec["id"]} if fail else set()),(label,entries)
    assert bool(obs.returncode)==fail
    results[label]=dict(tests=entries,exit=obs.returncode,trx=sha256(raw).hexdigest())
invoke("issued",dll,True)
products=scratch/"new-policy-assemblies"
with (out/"build.log").open("wb") as log:
    subprocess.run(["dotnet","build",producer/project,"-c","Release","--artifacts-path",scratch/"policy-obj","-p:RestoreLockedMode=true","-p:UseAppHost=false",f"-p:OutDir={products}/","-nr:false"],cwd=producer,check=True,stdout=log,stderr=log)
selected=products/(suite+".dll")
invoke("repaired",selected,False)
fixture.rename(scratch/"withheld-fixture")
try:invoke("without-fixture",selected,True)
finally:(scratch/"withheld-fixture").rename(fixture)
manifest=host/"Meta/FILEMAP.toml";body=manifest.read_bytes()
profile='Meta/admission-test-project/mise.toml'
assert sum(('pattern = "'+profile+'"').encode() in line for line in body.splitlines())==1
manifest.write_bytes(b''.join(line for line in body.splitlines(keepends=True) if ('pattern = "'+profile+'"').encode() not in line))
try:invoke("without-registration",selected,True)
finally:manifest.write_bytes(body)
invoke("restored",selected,False)
assert not git("status","--porcelain") and not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
(out/"measured.json").write_text(json.dumps(dict(source=spec["producer"],tree=spec["tree"],fixture=sha256(fixture.read_bytes()).hexdigest(),assembly=sha256(selected.read_bytes()).hexdigest(),results=results),indent=2))
