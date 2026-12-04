"""Run the three independently pinned public entries in the same clean tools tree."""
from contextlib import ExitStack
from pathlib import Path
import fcntl,hashlib,json,os,shutil,subprocess,sys,tempfile
if len(sys.argv)==1:
    host=Path.cwd();out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
    base,head,rollback=(os.environ[n] for n in ("TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK"))
else:
    host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
    base,head,rollback=sys.argv[3:];lock=(host.parent/"make-host.lock").open("a");fcntl.flock(lock,fcntl.LOCK_EX)
out.mkdir(exist_ok=True,parents=True)
target="D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena"
product=host/".lake/build/lib/lean"/(target.replace(".","/")+".olean")
expected="1489f6156adcb5fb2cbd7fb5038db209cbf8ac6301e099e5394bc1bac8140093"
old=host/"tools/scripts/worktree/lean-cache-run.sh"
new=old.with_name("lean-cache-public-build.sh")
pin="Meta/tools-release.json"
def git(*args):
    return subprocess.check_output(["git",*args],cwd=host).decode().strip()
def move(path,stash):
    if path.exists() or path.is_symlink():path.rename(stash)
def restore(path,stash):
    move(path,stash.with_name(stash.name+".generated"));move(stash,path)
def park(stack,path,stash):
    move(path,stash);stack.callback(restore,path,stash)
def receipt(paths):
    return [(f.stat().st_ino,f.stat().st_mtime_ns,hashlib.sha256(f.read_bytes()).hexdigest()) for f in paths]
def owned():
    return [old]+[host/("tools/"+name+"/.lake/package-overrides.json") for name in
            ("lean-inspector","lean-inspector-reg","lean-inspector-interface") if
            (host/("tools/"+name+"/.lake/package-overrides.json")).exists()]
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),STRATALINT_CACHE_WRITES="false",
    STRATALINT_ACCEPT_COLD_BUILD="1",MSBUILDDISABLENODEREUSE="1",UseSharedCompilation="false")
if len(sys.argv)>1:
    for key,sub in (("MISE_DATA_DIR","mise-data"),("MISE_STATE_DIR","mise-state"),("MISE_CACHE_DIR","mise-cache")):
        env[key]=str(host.parent.parent/"frozen-retirement"/sub)
for var in ("STRATALINT_LEAN_PRODUCER_DLL","TRURETURING_COMPILED_JUDGE_RUNTIME","TRURETURING_LAKE_BUILD_PLAN"):
    env.pop(var,None)
rows=[]
def make(case,goal,tgts,code,contains,extra=None):
    log=out/(case+".log")
    args=["make",goal]+([] if tgts is None else ["LEAN_TARGETS="+tgts])
    with log.open("wb") as stream:
        status=subprocess.run(args,cwd=host,env=env|(extra or {}),stdout=stream,stderr=subprocess.STDOUT).returncode
    msg=log.read_text(errors="replace");print(case,status,msg[-190:],flush=True)
    assert status==code and contains in msg,(case,status,contains,msg[-1800:])
    assert not (host/pin).exists() and not list((host/"build/tools-releases").glob("*.tar.gz"))
    row=dict(case=case,goal=goal,revision=git("rev-parse","HEAD"),exit=status)
    if status==0 and tgts==target:
        assert product.is_file(),product
        actual=hashlib.sha256(product.read_bytes()).hexdigest()
        assert actual==expected,(case,product,actual,expected)
        subnet=subprocess.run(["lake","--no-build","build",target],cwd=host,env=env,capture_output=True)
        assert subnet.returncode==0,(subnet.stdout,subnet.stderr)
        row["object"]=expected
    rows.append(row)
assert git("diff","--name-only",head,rollback)=="Meta/lean-build-workspace/mise.toml"
original=git("rev-parse","HEAD");assert not git("status","--porcelain")
scratch=Path(tempfile.mkdtemp(prefix="public-lean-",dir=out.parent))
with ExitStack() as stack:
    git("switch","--quiet","--detach",base);stack.callback(git,"switch","--quiet","--detach",original)
    if len(sys.argv)==1:
        # Measure the original object on the same runner, keeping the old
        # source checkout and the new workspace activation independently cold.
        assert (host/pin).is_file()
        baseline=out/"aggregate-original.log"
        with baseline.open("wb") as stream:
            ret=subprocess.run(["make","lean","LEAN_TARGETS="+target],cwd=host,env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
        assert ret==0 and "LEAN_CACHE" in baseline.read_text(errors="replace"),(ret,baseline.read_text(errors="replace")[-1300:])
        assert product.is_file()
        expected=hashlib.sha256(product.read_bytes()).hexdigest()
        (out/"aggregate-original.json").write_text(json.dumps(dict(revision=base,target=target,sha256=expected))+"\n")
    for rel,leaf in [(pin,"aggregate"),("tools","tools"),("build/tools-releases","archive"),("Golden/Frozen/state","state")]:
        park(stack,host/rel,scratch/leaf)
    park(stack,product,scratch/"original.olean")
    make("original","lean",target,2,"tools-release.json")
    git("switch","--quiet","--detach",head)
    make("build-first","build",target,0,"LEAN_CACHE")
    first=receipt(owned()+[new])
    make("warm-lean","lean",target,0,"LEAN_CACHE",{"LEAN_SKIP_LOCK":"1"})
    make("frozen-after-build","frozen-refresh",None,0,"FROZEN_REFRESH_OK selectors=0")
    make("judge-after-build","compiled-judge-test",None,0,"OK")
    assert receipt(owned()+[new])==first
    make("full-guard","build","",2,"full build requires explicit FULL_BUILD=1")
    make("missing-module","lean",target+"MissingForComparison",2,"MissingForComparison")
    make("invalid-reader","build",target,2,"candidate producer DLL is absent",{"STRATALINT_LEAN_PRODUCER_DLL":str(scratch/"absent.dll")})
    assert receipt(owned()+[new])==first
    used=host/"tools";used.rename(scratch/"first-tools")
    archive=host/"build/tools-releases";archive.rename(scratch/"first-cache")
    make("judge-first","compiled-judge-test",None,0,"OK")
    assert not new.exists()
    before=receipt(owned())
    make("frozen-after-judge","frozen-refresh",None,0,"FROZEN_REFRESH_OK selectors=0")
    assert not new.exists() and before==receipt(owned())
    make("lean-after-frozen","lean",target,0,"LEAN_CACHE")
    assert before==receipt(owned()) and receipt([new])[0][2]==first[-1][2]
    new.write_bytes(b"local change\n")
    make("local-collision","build",target,2,"runtime file collision")
    assert new.read_bytes()==b"local change\n" and before==receipt(owned())
    new.unlink()
    make("restore-launcher","build",target,0,"LEAN_CACHE")
    git("switch","--quiet","--detach",rollback)
    make("single-pin-rollback","lean",target,2,"tools-release.json")
assert git("rev-parse","HEAD")==original and not git("status","--porcelain")
shutil.rmtree(scratch)
p=out/"results.json";tmp=p.with_suffix(".part");tmp.write_text(json.dumps(rows,indent=2)+"\n");tmp.replace(p)
