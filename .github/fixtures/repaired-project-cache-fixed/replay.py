"""Run the full cache entry on a host registering one existing mathematical module."""
from contextlib import ExitStack
from pathlib import Path
import fcntl,hashlib,json,os,shutil,subprocess,sys,tempfile,zipfile
local=len(sys.argv)>1
if local:
    host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();base,head,back=sys.argv[3:]
    lock=(host.parent/"make-host.lock").open("a");fcntl.flock(lock,fcntl.LOCK_EX)
else:
    host=Path.cwd();out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
    base,head,back=(os.environ[k] for k in ("TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK"))
out.mkdir(parents=True,exist_ok=True)
mod="D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena"
work=out/"build-work.json";fallback=out/"fallback.json"
def git(*args):
    return subprocess.check_output(["git",*args],cwd=host,text=True).strip()
def move(p,s):
    if p.is_symlink() or p.exists():p.rename(s)
def restore(p,s):
    move(p,s.with_name(s.name+".generated"));move(s,p)
def park(stack,p,stash):
    move(p,stash);stack.callback(restore,p,stash)
def digest(buf):return hashlib.sha256(buf).hexdigest()
rows=[]
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),STRATALINT_CACHE_WRITES="false",STRATALINT_ACCEPT_COLD_BUILD="1",
    STRATALINT_LEAN_BUILD_WORK_FILE=str(work),GITHUB_RUN_ID="312",GITHUB_RUN_ATTEMPT="2",STRATALINT_LEAN_BUILD_TARGETS="[]",
    MSBUILDDISABLENODEREUSE="1",UseSharedCompilation="false",LAKE_ARTIFACT_CACHE="false",LAKE_RESTORE_ARTIFACTS="false")
if local:
    root=host.parent.parent
    for k,v in (("MISE_DATA_DIR","mise-data"),("MISE_STATE_DIR","mise-state"),("MISE_CACHE_DIR","mise-cache")):env[k]=str(root/"frozen-retirement"/v)
    env["PATH"]=str(root/"lean-workspace-runtime/aggregate-bin")+":"+env["PATH"]
for k in ("STRATALINT_LEAN_PRODUCER_DLL","LEAN_CACHE_SPARSE_PLAN","LEAN_CACHE_SPARSE_FALLBACK_FILE"):env.pop(k,None)
def make(case,flags,code,signature,opts=None):
    log=out/(case+".log")
    with log.open("wb") as f:
        ret=subprocess.run(["make","lean-cache-prepare",*flags],cwd=host,env=env|(opts or {}),stdout=f,stderr=subprocess.STDOUT).returncode
    text=log.read_text(errors="replace");print(case,ret,text[-300:],flush=True)
    assert ret==code and signature in text,(case,ret,text[-1900:])
    row=dict(case=case,exit=ret,revision=git("rev-parse","HEAD"))
    if ret==0:
        fact=json.loads(work.read_bytes())
        assert (fact["run_id"],fact["run_attempt"],fact["repository"])==("312","2",str(host)),fact
        z,=list((host/".lake/build/lean-inspector/modules").glob("*.zip"));assert z.stem==mod,z
        with zipfile.ZipFile(z) as ar:
            assert ar.testzip() is None
            names=ar.namelist()
            hashes={name:digest(ar.read(name)) for name in names}
            report_members=[n for n in names if n.endswith("raw-lean-report.json")]
            assert report_members,names
            report=json.loads(ar.read(report_members[0]))
            (out/(case+"-report.json")).write_text(json.dumps(report,sort_keys=True))
        row.update(work=fact,archive=digest(z.read_bytes()),members=hashes,report=hashes[report_members[0]])
    rows.append(row)
    (out/"progress.json").write_text(json.dumps(rows,indent=2)+"\n")
def reset_reports():
    for p in state.iterdir():
        if p.name not in ("producer","reg","reg-interface","judge-inputs","interface"):
            if p.is_dir() and not p.is_symlink():shutil.rmtree(p)
            else:p.unlink()
orig=git("rev-parse","HEAD");assert not git("status","--porcelain")
assert git("diff","--name-only",head,back)=="Meta/lean-cache-prepare/mise.toml"
with tempfile.TemporaryDirectory(prefix="cache-prepare-",dir=out.parent) as name,ExitStack() as stack:
    scratch=Path(name);env["LAKE_CACHE_DIR"]=str(scratch/"lake-cache")
    git("switch","--quiet","--detach",base);stack.callback(git,"switch","--quiet","--detach",orig)
    manifest=host/"lean-report-inputs.json";original=manifest.read_bytes();stack.callback(manifest.write_bytes,original)
    data=json.loads(original);data["dependency_sources"]["include"].extend(data["report_modules"]["include"]);data["report_modules"]={"include":[{"pattern":mod.replace(".","/")+".lean","optional":False}],"exclude":[]}
    manifest.write_text(json.dumps(data,indent=2)+"\n")
    for name,leaf in [("tools","tools"),("build/tools-releases","archive")]:park(stack,host/name,scratch/leaf)
    state=host/".lake/build/lean-inspector";park(stack,state,scratch/"state");state.mkdir(parents=True)
    if local:
        for sub in ("producer","reg","reg-interface","interface","judge-inputs"):
            before=scratch/"state"/sub
            if before.is_dir():subprocess.run(["cp","-cR",before,state/sub],check=True)
    make("aggregate-original",["FULL_BUILD=1"],0,"LEAN_BUILD_WORK")
    original_report=rows[-1]["report"]
    make("aggregate-regeneration-before-fix",["FULL_BUILD=1","REGENERATE_REPORT_ARTIFACTS=1"],2,"needs to be rebuilt")
    for name,leaf in [("tools","baseline-tools"),("build/tools-releases","baseline-archive")]:
        (host/name).rename(scratch/leaf)
    park(stack,host/"Meta/tools-release.json",scratch/"pin")
    reset_reports()
    make("original-without-pin",["FULL_BUILD=1"],2,"tools-release.json")
    git("switch","--quiet","--detach",head)
    make("unconfirmed",[],2,"full build requires explicit FULL_BUILD=1")
    make("cold",["FULL_BUILD=1"],0,"LEAN_BUILD_WORK")
    assert rows[-1]["report"]==original_report and rows[-1]["work"]["report"]>0
    first=rows[-1].copy()
    make("warm",["FULL_BUILD=1"],0,"LEAN_BUILD_WORK")
    assert rows[-1]["work"]["report"]==0 and rows[-1]["members"]==first["members"]
    make("regenerate",["FULL_BUILD=1","REGENERATE_REPORT_ARTIFACTS=1"],0,"LEAN_BUILD_WORK")
    assert rows[-1]["work"]["report"]>0 and rows[-1]["members"]==first["members"]
    make("bad-producer",["FULL_BUILD=1"],2,"missing prebuilt Lean producer DLL",{"STRATALINT_LEAN_PRODUCER_DLL":str(scratch/"missing.dll")})
    assert not work.exists()
    plan=scratch/"plan.json";plan.write_text(json.dumps(dict(target_commit=head,base_manifest_sha256="ab"*32,rebuild_modules=[],removed_modules=[])))
    work.write_text("stale attempt")
    make("sparse-fallback",["FULL_BUILD=1","REGENERATE_REPORT_ARTIFACTS=1"],2,"explicit regeneration requires every module",{"LEAN_CACHE_SPARSE_PLAN":str(plan),"LEAN_CACHE_SPARSE_FALLBACK_FILE":str(fallback)})
    assert not work.exists() and json.loads(fallback.read_bytes())==dict(target_commit=head,base_manifest_sha256="ab"*32,reason="explicit regeneration requires every module")
    material=host/"tools/StrataLint.Lean/StrataLint.Lean.csproj"
    saved=material.read_bytes()
    material.write_bytes(b"locally edited")
    make("edited-source",["FULL_BUILD=1"],2,"runtime file collision")
    assert material.read_bytes()==b"locally edited"
    material.unlink()
    make("restore-source",["FULL_BUILD=1"],0,"LEAN_BUILD_WORK")
    assert material.read_bytes()==saved and rows[-1]["members"]==first["members"]
    for file in ("Meta/tools-release.json","tools/StrataLint.Cli/StrataLint.Cli.csproj"):
        assert not (host/file).exists()
    assert not list((host/"build/tools-releases").glob("*.tar.gz"))
    git("switch","--quiet","--detach",back)
    make("single-pin-rollback",["FULL_BUILD=1"],2,"tools-release.json")
assert git("rev-parse","HEAD")==orig and not git("status","--porcelain")
dest=out/"results.json";part=dest.with_suffix(".part");part.write_text(json.dumps(rows,indent=2)+"\n");part.replace(dest)
