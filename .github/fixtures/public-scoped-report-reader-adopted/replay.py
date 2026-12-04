"""Run the prebuilt report target against the aggregate and released workspace."""
from contextlib import ExitStack
from pathlib import Path
import fcntl
import hashlib
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile

if len(sys.argv)>1:
    host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();base,head,back=sys.argv[3:]
    lock=(host.parent/"make-host.lock").open("a");fcntl.flock(lock,fcntl.LOCK_EX)
else:
    host=Path.cwd();out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay";base,head,back=[os.environ[k] for k in ("TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK")]
out.mkdir(exist_ok=True,parents=True)
root1="D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena"
def git(*args):return subprocess.check_output(["git",*args],cwd=host,text=True).strip()
def sha(raw):return hashlib.sha256(raw).hexdigest()
def mv(path,to):
    if path.exists() or path.is_symlink():path.rename(to)
def restore(path,to):
    mv(path,to.with_name(to.name+".generated"));mv(to,path)
def park(stack,path,to):mv(path,to);stack.callback(restore,path,to)
def save(path,obj):
    tmp=path.with_suffix(".part");tmp.write_text(json.dumps(obj,indent=2)+"\n");tmp.replace(path)
profile="Meta/scoped-report-workspace/mise.toml"
assert git("diff","--name-only",head,back)==profile
original=git("rev-parse","HEAD");assert not git("status","--porcelain")
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),STRATALINT_ACCEPT_COLD_BUILD="1",STRATALINT_CACHE_WRITES="false",
                    MSBUILDDISABLENODEREUSE="1",UseSharedCompilation="false",DOTNET_CLI_USE_MSBUILD_SERVER="0")
for key in ["STRATALINT_LEAN_PRODUCER_DLL","STRATALINT_REPORT_FACT_SELECTION","STRATALINT_SCOPED_REPORT_DRIVER"]:
    env.pop(key,None)
if len(sys.argv)>1:
    for k,leaf in [("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")]:env[k]=str(host.parent.parent/"frozen-retirement"/leaf)
rows=[]
with tempfile.TemporaryDirectory(dir=out.parent,prefix="scoped-report-workspace-") as scratch, ExitStack() as stack:
    tmp=Path(scratch);stack.callback(git,"switch","--quiet","--detach",original)
    git("switch","--quiet","--detach",base)
    for path,leaf in [(host/"tools","tools"),(host/"build/tools-releases","archive"),(host/".lake/build/lean-inspector/modules","reports")]:
        park(stack,path,tmp/leaf)
    env.update(LAKE_CACHE_DIR=str(tmp/"lake-cache"),LAKE_ARTIFACT_CACHE="false",LAKE_RESTORE_ARTIFACTS="false")
    def report(name,rev,expected,needle="",targets=root1,**extra):
        git("switch","--quiet","--detach",rev)
        folder=out/name;folder.mkdir(exist_ok=True);dest=folder/"result with spaces.json";logs=folder/"log directory"
        mode=env|dict(LEAN_REPORT=str(dest),STRATALINT_LEAN_REPORT_LOG_DIR=str(logs))|extra
        args=["make","lean-report-scoped","LEAN_TARGETS="+targets]
        plan=subprocess.check_output(["make","-n",*args[1:]],cwd=host,env=mode,text=True)
        (folder/"plan.txt").write_text(plan)
        with (folder/"make.log").open("wb") as stream:
            code=subprocess.run(args,cwd=host,env=mode,stdout=stream,stderr=subprocess.STDOUT).returncode
        message=(folder/"make.log").read_text(errors="replace")
        assert code==expected and needle in message,(name,code,message[-1600:])
        row=dict(case=name,revision=rev,exit=code,aggregate=(host/"Meta/tools-release.json").exists(),
                 installer=".github/scripts/install-tools.py" in plan,workspace=profile.rsplit("/",1)[0]+" exec" in plan)
        if code==0:
            row["report"]=sha(dest.read_bytes());assert row["report"]=="0ae06a59f71a60cc05c14fdcc57da98b7d000ade6d92801919928711b8bc4543"
            row["attestation"]=sha(Path(str(dest)+".input.attestation").read_bytes())
            prov=json.loads(Path(str(dest)+".provenance.json").read_bytes())
            assert prov["report_sha256"]==row["report"] and len(prov["module_origins"])==7
            assert logs.exists() and list(logs.iterdir())
            work,=[json.loads(v.split(" ",1)[1]) for v in message.splitlines() if v.startswith("LEAN_INSPECTOR_SCOPED_WORK ")]
            assert work["selected_modules"]==7
            row["work"]=work
            if name=="standalone-cold":
                assert work["extracted_modules"]==7
                reader=runpy.run_path(str(host/"tools/scripts/report/lean-report-selection.py"))
                selection=reader["Selection"](host)
                inputs={n:sha(selection.projection("lean-report").encode("ascii") if n==reader["MANIFEST"] else selection.safe_file(n).read_bytes()) for n in selection.producer_paths("lean-report")}
                computed=sha(b"".join(k.encode()+b"\0"+v.encode()+b"\n" for k,v in inputs.items()))
                inspector=sha((host/".lake/build/lean-inspector/producer/bin/reportInspector").read_bytes())
                assert all(v["producer_sources_sha256"]==computed and v["inspector_executable_sha256"]==inspector for v in prov["module_origins"].values())
                row["sources"]=len(inputs);row["producer_hash"]=computed
        if not row["aggregate"]:
            assert not list((host/"build/tools-releases").glob("*.tar.gz")) and not (host/"tools/StrataLint.Cli/StrataLint.Cli.csproj").exists()
        save(folder/"receipt.json",row);rows.append(row);print(name,code,flush=True)
    def prepare(name):
        folder=out/name;folder.mkdir(exist_ok=True)
        with (folder/"make.log").open("wb") as log:
            subprocess.run(["make","lean-report-prepare","LEAN_TARGETS="+root1],cwd=host,env=env,stdout=log,stderr=log,check=True)
    prepare("aggregate-prepare")
    for name,rev in [("aggregate-original",base),("aggregate-candidate",head),("aggregate-rollback",back)]:
        report(name,rev,0)
    report("aggregate-invalid-root",base,2,"registered report modules",targets="D5.AbsentReportRoot")
    # Remove only the artifact producer used by the report reader. Observe the actual historical response.
    binary=host/".lake/build/lean-inspector/producer/bin/reportInspector"
    def missing_binary(name,rev):
        git("switch","--quiet","--detach",rev)
        folder=out/name;folder.mkdir(exist_ok=True)
        with ExitStack() as context:
            park(context,binary,tmp/name)
            with (folder/"make.log").open("wb") as log:
                code=subprocess.run(["make","lean-report-scoped","LEAN_TARGETS="+root1],cwd=host,env=env|dict(LEAN_REPORT=str(folder/"report.json")),stdout=log,stderr=log).returncode
            row=dict(case=name,revision=rev,exit=code,recreated=binary.is_file(),report=sha((folder/"report.json").read_bytes()) if (folder/"report.json").is_file() else None)
            save(folder/"receipt.json",row);return row
    old_observation=missing_binary("aggregate-missing-inspector",base)
    for name,leaf in [("tools","historical-tools"),("build/tools-releases","historical-cache"),("Meta/tools-release.json","pin"),(".lake/build/lean-inspector/modules","historical-reports")]:
        park(stack,host/name,tmp/leaf)
    report("original-no-aggregate",base,2,"Meta/tools-release.json")
    git("switch","--quiet","--detach",head)
    conflict=host/"tools/Trureturing.Truth/Trureturing.Truth.csproj";conflict.parent.mkdir(parents=True,exist_ok=True);conflict.write_bytes(b"local project")
    report("collision",head,2,"runtime file collision")
    assert conflict.read_bytes()==b"local project" and not (host/"tools/StrataLint.Engine/StrataLint.Engine.csproj").exists()
    conflict.unlink()
    # Moving tools also removes Lake's prepared package configuration. Use
    # the public preparer in the same layout as the reader under test.
    prepare("standalone-prepare")
    report("standalone-cold",head,0)
    report("standalone-repeat",head,0);assert rows[-1]["work"]["extracted_modules"]==0
    new_observation=missing_binary("standalone-missing-inspector",head)
    assert all(old_observation[k]==new_observation[k] for k in ["exit","recreated","report"])
    report("invalid-root",head,2,"registered report modules",targets="D5.AbsentReportRoot")
    report("invalid-producer",head,2,"missing prebuilt producer",STRATALINT_LEAN_PRODUCER_DLL=str(tmp/"absent.dll"))
    report("fact-selection",head,2,"Meta/tools-release.json",STRATALINT_REPORT_FACT_SELECTION="sample")
    report("rollback-warm",back,2,"Meta/tools-release.json")
    (host/"tools").rename(tmp/"hydrated")
    report("rollback-cold",back,2,"Meta/tools-release.json")
assert original==git("rev-parse","HEAD") and not git("status","--porcelain")
assert len({r["attestation"] for r in rows if r["exit"]==0})==1
save(out/"results.json",rows)
