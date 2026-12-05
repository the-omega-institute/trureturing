"""Exercise the released research compiler on real finite Lean modules."""
from contextlib import ExitStack
from pathlib import Path
import fcntl
import hashlib
import json
import os
import subprocess
import sys
import tempfile

local=len(sys.argv)>1
if local:
    d=Path(__file__).resolve().parent
    root=d.parents[2]/"root"
    host=root/"cache-prepare-workspace/mac-host"
    area=d/("host-"+sys.argv[1]);record=json.loads((area/"candidate.json").read_bytes());out=area/"mac"
else:
    host=Path.cwd();out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay";record=json.loads(os.environ["BUILD_REVISIONS"])
out.mkdir(parents=True,exist_ok=True)
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),STRATALINT_CACHE_WRITES="false",STRATALINT_ACCEPT_COLD_BUILD="1",MSBUILDDISABLENODEREUSE="1",DOTNET_CLI_USE_MSBUILD_SERVER="0",PYTHONDONTWRITEBYTECODE="1")
for key in ["STRATALINT_LEAN_PRODUCER_DLL","STRATALINT_NATIVE_DOTNET_CLI","TRURETURING_COMPILED_JUDGE_RUNTIME","LEAN_SKIP_LOCK","FULL_BUILD","MISE_ACTIVATE_AGGRESSIVE"]:env.pop(key,None)
if local:
    env["PATH"]=str(root/"lean-workspace-runtime/aggregate-bin")+":"+env["PATH"]
    for key,x in [("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")]:env[key]=str(root/"frozen-retirement"/x)
platform=subprocess.check_output(["uname","-sm"],text=True).strip()
assert platform in ["Darwin arm64","Linux aarch64"]
(out/"platform").write_text(platform+"\n")
def git(*args):return subprocess.check_output(["git",*args],cwd=host,text=True).strip()
def parked(stack,path,saved):
    if path.exists() or path.is_symlink():path.rename(saved)
    def restore():
        if path.exists() or path.is_symlink():path.rename(saved.with_name(saved.name+"-generated"))
        if saved.exists() or saved.is_symlink():saved.rename(path)
    stack.callback(restore)
def measure(label,state,aggregate,mode="known"):
    sha=record["states"][state]
    git("switch","-q","--detach",sha)
    assert not (host/"tools").exists() and not (host/"build/tools-releases").exists()
    assert (host/"Meta/tools-release.json").exists()==(state!="cold")
    if aggregate:
        with (out/(label+"-install.log")).open("wb") as log:
            subprocess.run(["make","--no-print-directory","install-tools"],cwd=host,env=env,stdout=log,stderr=log,check=True)
        assert (host/"tools/.release-sha256").is_file()
    targets=["D5.S0.Carrier.GoldenInt.mk","D5.S0.Carrier.conj"]
    if mode=="unknown":targets=["D5.S0.Carrier.MissingResearchReadout"]
    query=dict(revision=sha,domain=dict(modules=["D5.S0.Carrier.Ring","D5.S0.Carrier.Conj"],complete=True),targets=targets)
    command=["mise","exec","http:trureturing-compiled-dependencies","--","trureturing-compiled-dependencies","."]
    run=subprocess.run(command,cwd=host,env=env,input=json.dumps(query).encode(),capture_output=True)
    (out/(label+".stdout")).write_bytes(run.stdout);(out/(label+".stderr")).write_bytes(run.stderr)
    assert run.stdout,(label,run.returncode,run.stderr[-1100:])
    report=json.loads(run.stdout)
    act=report["acquisition"]
    assert act["head"]==report["revision"]==sha
    assert aggregate==(host/"tools/.release-sha256").is_file()
    if not aggregate:assert not list((host/"build/tools-releases").glob("*.tar.gz"))
    status=act["status"];counts=[r["external_value_user_count"] for r in report["queries"]]
    if state in ["original","rollback","rollback_runtime"] and not aggregate:
        assert run.returncode==2 and status=="build_failed" and b"DependencyReadoutMain.lean" in run.stderr and counts==[None,None],(label,status,run.stderr[-1500:])
    elif state=="rollback_reader":
        assert run.returncode==2 and act["build_exit"]==0 and status=="reader_failed" and b"StrataLint.Lean.csproj" in run.stderr and counts==[None,None],(label,status,run.stderr[-1500:])
    elif mode=="unknown":
        assert run.returncode==2 and status=="built" and counts==[None] and report["gaps"]==[{"code":"UNKNOWN_DECLARATION","subject":targets[0]}]
    else:
        assert run.returncode==0 and status=="built" and report["complete"] and len(report["declarations"])==106 and counts==[12,0],(label,status,counts,run.stderr[-1200:])
    semantic=json.loads(run.stdout);semantic.pop("revision");semantic["acquisition"].pop("head")
    digest=hashlib.sha256(json.dumps(semantic,sort_keys=True,ensure_ascii=False).encode()).hexdigest()
    result=dict(case=label,exit=run.returncode,status=status,counts=counts,decls=len(report["declarations"]),normalized_sha=digest)
    print(result,flush=True)
    return result
rows=[]
with tempfile.TemporaryDirectory(dir=out.parent) as scratch,ExitStack() as outer:
    folder=Path(scratch)
    if local:
        lock=outer.enter_context((host.parent/"make-host.lock").open("a"));fcntl.flock(lock,fcntl.LOCK_EX)
        assert not git("status","--porcelain")
        git("fetch","--no-tags","--no-write-fetch-head","--refmap=",str(d.parents[1]/"next-entry/host"),*record["states"].values())
    original=git("rev-parse","HEAD");outer.callback(git,"switch","-q","--detach",original)
    for path in ["tools","build/tools-releases"]:
        parked(outer,host/path,folder/Path(path).name)
    for label,state,aggregate,mode in [
        ("original-full","original",True,"known"),
        ("original-clean","original",False,"known"),
        ("candidate","candidate",False,"known"),
        ("candidate-full","candidate",True,"known"),
        ("candidate-without-aggregate-declaration","cold",False,"known"),
        ("candidate-unknown-declaration","candidate",False,"unknown"),
        ("only-reader-rolled-back","rollback_reader",False,"known"),
        ("only-workspace-rolled-back","rollback_runtime",False,"known"),
        ("full-rollback","rollback",True,"known")]:
        with tempfile.TemporaryDirectory(dir=folder) as attempt,ExitStack() as restore:
            for path in ["tools","build/tools-releases"]:
                parked(restore,host/path,Path(attempt)/Path(path).name)
            rows.append(measure(label,state,aggregate,mode))
    complete=[r["normalized_sha"] for r in rows if r["exit"]==0];assert len(complete)==5 and len(set(complete))==1
    result=out/"results.json";part=result.with_suffix(".part")
    part.write_text(json.dumps(dict(base=record["base"],head=record["head"],rows=rows),indent=2)+"\n");part.replace(result)
