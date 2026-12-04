"""Exercise explicit preparation with identical roots on the aggregate and standalone paths."""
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

if len(sys.argv)>1:
    host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
    base,head,back=sys.argv[3:]
    lock=(host.parent/"make-host.lock").open("a");fcntl.flock(lock,fcntl.LOCK_EX)
else:
    host=Path.cwd();out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
    base,head,back=(os.environ[k] for k in ("TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK"))
out.mkdir(parents=True,exist_ok=True)
profile="Meta/report-prepare-workspace/mise.toml"
root1="D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena"
root2="D5.S3.ConceptDynamics.InformationEscape.Arena"
def git(*args):return subprocess.check_output(["git",*args],cwd=host,text=True).strip()
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def move(path,dest):
    if path.exists() or path.is_symlink():path.rename(dest)
def restore(path,dest):
    move(path,dest.with_name(dest.name+".generated"))
    move(dest,path)
def park(stack,path,dest):
    move(path,dest);stack.callback(restore,path,dest)
def atomic(path,data):
    tmp=path.with_suffix(".part");tmp.write_text(json.dumps(data,indent=2)+"\n");tmp.replace(path)
assert git("diff","--name-only",head,back)==profile and git("rev-parse",head+"^")==base
original=git("rev-parse","HEAD")
assert not git("status","--porcelain")
env=os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),STRATALINT_CACHE_WRITES="false",
                      STRATALINT_ACCEPT_COLD_BUILD="1",MSBUILDDISABLENODEREUSE="1",DOTNET_CLI_USE_MSBUILD_SERVER="0",UseSharedCompilation="false")
for key in ("STRATALINT_LEAN_PRODUCER_DLL","STRATALINT_LEAN_SCOPE_SELECTOR","FULL_BUILD","LEAN_TARGETS"):
    env.pop(key,None)
if len(sys.argv)>1:
    for key,leaf in [("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")]:
        env[key]=str(host.parent.parent/"frozen-retirement"/leaf)
objects={name:host/".lake/build/lib/lean"/(name.replace(".","/")+".olean") for name in [root1,root2]}
pin=host/"Meta/tools-release.json"
rows=[]
with tempfile.TemporaryDirectory(dir=out.parent,prefix="report-prepare-check-") as tmp, ExitStack() as stack:
    temp=Path(tmp)
    stack.callback(git,"switch","--quiet","--detach",original)
    git("switch","--quiet","--detach",base)
    for path,name in [(host/"tools","tools"),(host/"build/tools-releases","cache"),(objects[root1],"first-object")]:
        park(stack,path,temp/name)
    env.update(LAKE_CACHE_DIR=str(temp/"isolated-lake-cache"),LAKE_ARTIFACT_CACHE="false",LAKE_RESTORE_ARTIFACTS="false")
    observe=temp/"bin";observe.mkdir()
    env["PREPARE_REAL_DOTNET"]=str(Path(shutil.which("dotnet")).resolve())
    env["PATH"]=str(observe)+os.pathsep+env["PATH"]
    trace=observe/"dotnet"
    trace.write_text("""#!/usr/bin/env python3
import json,os,sys
with open(os.environ['PREPARE_DOTNET_LOG'],'a') as out:print(json.dumps(sys.argv[1:]),file=out)
os.execv(os.environ['PREPARE_REAL_DOTNET'],[os.environ['PREPARE_REAL_DOTNET'],*sys.argv[1:]])
""")
    trace.chmod(0o755)
    def run(name,rev,targets,code,needle="",override=None):
        folder=out/name;folder.mkdir(exist_ok=True)
        git("switch","--quiet","--detach",rev)
        args=["make","lean-report-prepare"]
        if targets is not None:args.append("LEAN_TARGETS="+targets)
        log=folder/"make.log";calls=folder/"dotnet.jsonl";calls.unlink(missing_ok=True)
        mode=env|{"PREPARE_DOTNET_LOG":str(calls)}
        if override is not None:mode["STRATALINT_LEAN_PRODUCER_DLL"]=str(override)
        plan=subprocess.check_output(["make","-n",*args[1:]],cwd=host,env=mode,text=True)
        (folder/"plan.txt").write_text(plan)
        with log.open("wb") as stream:
            ret=subprocess.run(args,cwd=host,env=mode,stdout=stream,stderr=subprocess.STDOUT).returncode
        detail=log.read_text(errors="replace");assert ret==code and needle in detail,(name,ret,detail[-1500:])
        clients=[json.loads(line) for line in calls.read_text().splitlines()] if calls.is_file() else []
        row=dict(case=name,revision=rev,exit=ret,aggregate=pin.exists(),installer=".github/scripts/install-tools.py" in plan,
                 workspace="Meta/report-prepare-workspace exec" in plan)
        if ret==0:
            row["objects"]={k:sha(v) for k,v in objects.items()}
            producer=host/".lake/build/lean-inspector/producer"
            memo=json.loads((producer/"report-program-hashes.json").read_bytes())
            assert {"reportInspector","inputDiscovery"}<=memo.keys()
            row["executables"]={k:sha(producer/"bin"/k) for k in ("reportInspector","inputDiscovery")}
            row["producer_builds"]=sum(a[:2]==["build","tools/StrataLint.Lean/StrataLint.Lean.csproj"] for a in clients)
            if row["aggregate"]:
                assert row["installer"] and not row["workspace"] and row["producer_builds"]==1
            else:
                assert row["workspace"] and not row["installer"] and row["producer_builds"]==0
                (dll,)={a[0] for a in clients if len(a)>1 and a[0].endswith("StrataLint.Lean.dll") and "lean-utility-input" in a}
                assert not Path(dll).is_relative_to(host) and Path(dll).name=="StrataLint.Lean.dll"
                if override:assert dll==str(override)
                row["producer"]=dll
        if not row["aggregate"]:
            assert not list((host/"build/tools-releases").glob("*.tar.gz")) and not (host/"tools/StrataLint.Cli/StrataLint.Cli.csproj").exists()
        rows.append(row);atomic(folder/"receipt.json",row);print(name,ret,flush=True)
    roots=root1+" "+root2
    for name,rev in [("aggregate-original",base),("aggregate-candidate",head),("aggregate-rollback",back)]:
        run(name,rev,roots,0)
    before=rows[0]["objects"]
    assert all(v["objects"]==before for v in rows)
    for path,leaf in [(pin,"pin"),(host/"tools","installed-tools"),(host/"build/tools-releases","installed-cache")]:
        park(stack,path,temp/leaf)
    run("original-missing-pin",base,roots,2,"Meta/tools-release.json")
    run("full-build-guard",head,None,2,"full build requires explicit FULL_BUILD=1")
    git("switch","--quiet","--detach",head)
    conflict=host/"tools/Trureturing.Truth/Trureturing.Truth.csproj";conflict.parent.mkdir(parents=True,exist_ok=True)
    conflict.write_bytes(b"independent project")
    run("collision",head,roots,2,"runtime file collision")
    assert conflict.read_bytes()==b"independent project" and not (host/"tools/StrataLint.Engine/StrataLint.Engine.csproj").exists()
    conflict.unlink()
    objects[root1].unlink()
    run("standalone-cold",head,roots,0)
    assert rows[-1]["objects"]==before
    inode=objects[root1].stat().st_ino;mtime=objects[root1].stat().st_mtime_ns
    published=Path(rows[-1]["producer"])
    run("standalone-repeat",head,root1,0)
    assert rows[-1]["objects"]==before and (objects[root1].stat().st_ino,objects[root1].stat().st_mtime_ns)==(inode,mtime)
    run("override",head,roots,0,override=published)
    run("invalid-producer",head,roots,2,"missing prebuilt Lean producer DLL",override="relative.dll")
    run("invalid-root",head,"D5.UnknownReportRoot",2,"scoped roots must be registered report modules")
    run("rollback-warm",back,roots,2,"Meta/tools-release.json")
    (host/"tools").rename(temp/"prepared-workspace")
    run("rollback-cold",back,roots,2,"Meta/tools-release.json")
assert original==git("rev-parse","HEAD") and not git("status","--porcelain")
atomic(out/"results.json",rows)
