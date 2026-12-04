"""Replay the published frozen ledger on a host with only independent workspace bindings."""
from contextlib import ExitStack
from pathlib import Path
import fcntl
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

if len(sys.argv)==1:
    host=Path.cwd(); out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
    base,head,back=(os.environ[key] for key in ("TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK"))
else:
    host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
    base,head,back=sys.argv[3:]
    lock=(host.parent/"make-host.lock").open("a")
    fcntl.flock(lock,fcntl.LOCK_EX)
out.mkdir(exist_ok=True,parents=True)
def git(*args):
    return subprocess.check_output(["git",*args],cwd=host).decode().strip()
def sha(buf):
    return hashlib.sha256(buf).hexdigest()
def encode(data):
    return (json.dumps(data,ensure_ascii=False,separators=(",",":"))+"\n").encode()
def write(path,value):
    partial=path.with_suffix(".part")
    partial.write_text(json.dumps(value,indent=2)+"\n")
    partial.replace(path)
def park(path,stash):
    if path.is_symlink() or path.exists():
        path.rename(stash)
def restore(path,stash):
    if path.is_symlink() or path.exists():
        path.rename(stash.with_name(stash.name+".generated"))
    if stash.exists() or stash.is_symlink():
        stash.rename(path)
def isolated(stack,scratch,relative,short):
    path=host/relative;stash=scratch/short
    park(path,stash)
    stack.callback(restore,path,stash)
assert git("rev-parse",back+"^{tree}")==git("rev-parse",base+"^{tree}")
assert git("diff","--name-only",base,head)=="Meta/frozen-refresh/mise.toml"
original=git("rev-parse","HEAD")
assert not git("status","--porcelain")
rows=[]
module="D5/S3/ConceptDynamics/InformationEscapeHierarchy/StructuralArena.lean.json"
record=host/"Golden/Frozen/state"/module
old=json.loads(record.read_bytes())
seed={**old,"declarations":[{k:v for k,v in item.items() if k not in ("libraries","axioms","strict_omega")}
                           for item in old["declarations"]]}
assert set(seed)=={"statement_id","declarations"} and len(seed["declarations"])==76
initial=encode(seed)
expected="546f265cd128706b75ab3f508439e8ccb6e5640b09a8a9d4d157a1446cc61670"
expected_report="0ae06a59f71a60cc05c14fdcc57da98b7d000ade6d92801919928711b8bc4543"
scratch=Path(tempfile.mkdtemp(prefix="frozen-compare-",dir=out.parent))
with ExitStack() as stack:
    git("switch","--quiet","--detach",head)
    stack.callback(git,"switch","--quiet","--detach",original)
    for relative,short in [("tools","tools"),("Meta/tools-release.json","aggregate-pin"),("build/tools-releases","archive"),
                           ("Golden/Frozen/state","state"),(".lake/build/lean-inspector/modules","module-reports")]:
        isolated(stack,scratch,relative,short)
    record.parent.mkdir(parents=True)
    record.write_bytes(initial)
    shim=scratch/"bin";shim.mkdir()
    observe=shim/"dotnet"
    observe.write_text("""#!/usr/bin/env python3
import json,os,shutil,sys
from pathlib import Path
args=sys.argv[1:]
capture=Path(os.environ['FROZEN_CAPTURE'])
with (capture/'dotnet.jsonl').open('a') as stream:
    print(json.dumps(args),file=stream)
if 'ledger-align' in args:
    src=Path(args[args.index('--candidate-lean-report')+1])
    for suffix in ('','.input.attestation','.provenance.json'):
        shutil.copyfile(str(src)+suffix,capture/('report.json'+suffix))
os.execv(os.environ['FROZEN_REAL_DOTNET'],[os.environ['FROZEN_REAL_DOTNET'],*args])
""")
    observe.chmod(0o755)
    env=os.environ|dict(PATH=str(shim)+os.pathsep+os.environ["PATH"],FROZEN_REAL_DOTNET=str(Path(shutil.which("dotnet")).resolve()),
            MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MSBUILDDISABLENODEREUSE="1",
            UseSharedCompilation="false",STRATALINT_CACHE_WRITES="false",STRATALINT_ACCEPT_COLD_BUILD="1",
            LAKE_CACHE_DIR=str(scratch/"lake-cache"),LAKE_ARTIFACT_CACHE="false",LAKE_RESTORE_ARTIFACTS="false")
    if len(sys.argv)>1:
        for key,suffix in [("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")]:
            env[key]=str(host.parent.parent/"frozen-retirement"/suffix)
    for key in ("STRATALINT_LEAN_PRODUCER_DLL","STRATALINT_FROZEN_REFRESH_MEASURER","TRURETURING_FROZEN_INTERFACE_INVENTORY",
                "STRATALINT_SCOPED_REPORT_DRIVER","STRATALINT_REPORT_FACT_SELECTION"):
        env.pop(key,None)
    def run(name,rev,code,signature):
        folder=out/name;folder.mkdir(exist_ok=True)
        before=(record.read_bytes(),record.stat().st_mtime_ns) if record.exists() else None
        logs=folder/"make.log"
        with logs.open("wb") as stream:
            ret=subprocess.run(["make","frozen-refresh"],cwd=host,env=env|{"FROZEN_CAPTURE":str(folder)},stdout=stream,stderr=subprocess.STDOUT).returncode
        message=logs.read_text(errors="replace")
        assert ret==code and signature in message,(name,ret,message[-1600:])
        for missing in ("Meta/tools-release.json","tools/scripts/agent/frozen-dependencies.sh","tools/StrataLint.Cli/StrataLint.Cli.csproj",
                        "tools/StrataLint.Engine","tools/Trureturing.Truth"):
            assert not (host/missing).exists(),missing
        assert not list((host/"build/tools-releases").glob("*.tar.gz"))
        row=dict(case=name,revision=rev,exit=ret,state=sha(record.read_bytes()) if record.exists() else None)
        if (folder/"report.json").exists():
            row["report"]=sha((folder/"report.json").read_bytes()); assert row["report"]==expected_report
            provenance=json.loads((folder/"report.json.provenance.json").read_bytes())
            assert len(provenance["module_origins"])==7 and provenance["report_sha256"]==row["report"]
            calls=[json.loads(line) for line in (folder/"dotnet.jsonl").read_text().splitlines()]
            assert not any(call[:1]==["build"] for call in calls)
            (align,)=[call for call in calls if "ledger-align" in call]
            assert not Path(align[0]).is_relative_to(host) and Path(align[0]).parts[-2:]==("managed","StrataLint.dll")
            work,=[json.loads(line.split(" ",1)[1]) for line in message.splitlines() if line.startswith("LEAN_INSPECTOR_SCOPED_WORK ")]
            assert work["selected_modules"]==7
            row["work"]=work
        if name=="cold":
            assert row["state"]==expected and row["work"]["extracted_modules"]==7,row
        elif before:
            assert before==(record.read_bytes(),record.stat().st_mtime_ns),name
        print(row,flush=True);rows.append(row)
    run("cold",head,0,"FROZEN_REFRESH_OK selectors=1")
    run("repeat",head,0,"FROZEN_REFRESH_OK selectors=1")
    assert rows[-1]["work"]["extracted_modules"]==0
    record.write_bytes(encode(seed|dict(statement_id="sha256:"+"0"*64)))
    run("wrong-pin",head,2,"pin or declaration inventory does not match")
    record.write_bytes(initial)
    bad=host/"Golden/Frozen/state/Bad.lean.json";bad.symlink_to(record)
    run("invalid-member",head,2,"FROZEN_REFRESH_INVALID state path")
    bad.unlink();record.unlink()
    run("empty",head,0,"FROZEN_REFRESH_OK selectors=0")
    record.write_bytes(initial)
    for name,rev in [("original",base),("single-pin-rollback",back)]:
        git("switch","--quiet","--detach",rev)
        run(name,rev,2,"compiled declaration measurement exited 127")
assert git("rev-parse","HEAD")==original and not git("status","--porcelain")
shutil.rmtree(scratch)
write(out/"results.json",rows)
