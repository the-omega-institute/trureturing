"""Run native cache admission and restore one real missing Mathlib olean via the shared CI script."""
from contextlib import ExitStack
from pathlib import Path
import fcntl,hashlib,http.server,json,os,shutil,subprocess,sys,tempfile,threading
local=len(sys.argv)>1
if local:
    host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();base,head,back=sys.argv[3:]
    lock=(host.parent/"make-host.lock").open("a");fcntl.flock(lock,fcntl.LOCK_EX)
else:
    host=Path.cwd();out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
    base,head,back=(os.environ[k] for k in ("TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK"))
out.mkdir(parents=True,exist_ok=True)
def git(*args):return subprocess.check_output(["git",*args],cwd=host,text=True).strip()
def move(p,s):
    if p.exists() or p.is_symlink():p.rename(s)
def restore(p,s):
    move(p,s.with_name(s.name+".made"));move(s,p)
def park(stack,p,s):
    move(p,s);stack.callback(restore,p,s)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),STRATALINT_CACHE_WRITES="false",
    STRATALINT_ACCEPT_COLD_BUILD="1",MSBUILDDISABLENODEREUSE="1",UseSharedCompilation="false",RUNNER_TEMP=str(out))
if local:
    root=host.parent.parent
    for key,p in (("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")):env[key]=str(root/"frozen-retirement"/p)
    env["PATH"]=str(root/"lean-workspace-runtime/aggregate-bin")+":"+env["PATH"]
for k in ("STRATALINT_LEAN_PRODUCER_DLL","LEAN_CACHE_RESTORE_DEPENDENCIES","FULL_BUILD","MATHLIB_CACHE_GET_URL","STRATALINT_LEAN_CACHE_DONOR_REPOSITORY"):env.pop(k,None)
tool=["make","lean-cache-ensure","FULL_BUILD=1"]
action=["bash",".github/actions/lean-compile-layer/prepare-dependencies.sh"]
rows=[]
def run(case,cmd,code,needle,opts=None):
    path=out/(case+".log")
    with path.open("wb") as log:
        rc=subprocess.run(cmd,cwd=host,env=env|(opts or {}),stdout=log,stderr=subprocess.STDOUT).returncode
    msg=path.read_text(errors="replace");print(case,rc,msg[-280:],flush=True)
    assert rc==code and needle in msg,(case,rc,needle,msg[-1400:])
    rec=[json.loads(line[11:]) for line in msg.splitlines() if line.startswith("LEAN_CACHE ")]
    rows.append(dict(case=case,exit=rc,revision=git("rev-parse","HEAD"),receipts=rec))
    (out/"partial.json").write_text(json.dumps(rows,indent=2)+"\n");return rec
def warm(records):
    return any(q.get("mathlib_missing_olean_files")==0 and q.get("mathlib_olean_state")=="warm" for q in records)
orig=git("rev-parse","HEAD");assert not git("status","--porcelain")
assert git("diff","--name-only",head,back)=="Meta/lean-cache-ensure/mise.toml"
with tempfile.TemporaryDirectory(dir=out.parent,prefix="ensure-compare-") as temp,ExitStack() as stack:
    temp=Path(temp);git("switch","--quiet","--detach",base);stack.callback(git,"switch","--quiet","--detach",orig)
    for name,s in [("tools","tools"),("build/tools-releases","archive")]:park(stack,host/name,temp/s)
    env["TRURETURING_MAINTENANCE_LOG_DIR"]=str(temp/"maintenance")
    env["STRATALINT_ACTIONS_CACHE_SEEDED"]="1"
    original=run("aggregate-original",tool,0,"LEAN_CACHE")
    assert warm(original)
    first_archive=next(q for q in original if q["mathlib_missing_olean_files"]==0)
    assert first_archive["archive_status"]=="not_attempted"
    expected_skip="CI does not consume Release seeds" if env.get("GITHUB_ACTIONS")=="true" else "Actions supplied an applicable seed"
    assert first_archive["archive_skip_reason"]==expected_skip,first_archive
    park(stack,host/"Meta/tools-release.json",temp/"pin")
    move(host/"tools",temp/"baseline-tools");move(host/"build/tools-releases",temp/"baseline-archive")
    run("original-without-pin",tool,2,"tools-release.json")
    git("switch","--quiet","--detach",head)
    run("unconfirmed",["make","lean-cache-ensure"],2,"full build requires explicit FULL_BUILD=1")
    cold=run("cold-workspace",tool,0,"LEAN_CACHE");assert warm(cold)
    assert (cold[0]["archive_status"],cold[0]["archive_skip_reason"])==(first_archive["archive_status"],first_archive["archive_skip_reason"]),cold
    # The module archive path uses lazy imports. Check the complete reader before exercising the live action.
    modules=["lean_module_cache","lean_module_remote","lean_cache_generation","lean_release_index","lean_release_sparse","lean_release_volume_remote"]
    subprocess.run(["python3","-B","-c","import importlib,sys;sys.path.insert(0,'tools/scripts/worktree');[importlib.import_module(name) for name in sys.argv[1:]]",*modules],cwd=host,env=env,check=True)
    program=host/"tools/scripts/worktree/lean-cache-ensure.sh";before=(program.stat().st_ino,program.stat().st_mtime_ns,sha(program))
    assert warm(run("warm-action",action,0,"LEAN_CACHE"))
    assert before==(program.stat().st_ino,program.stat().st_mtime_ns,sha(program))
    run("invalid-dll",tool,2,"must be an existing absolute path",{"STRATALINT_LEAN_PRODUCER_DLL":str(temp/"absent.dll")})
    run("invalid-restore",tool+["RESTORE_DEPENDENCIES=x"],2,"RESTORE_DEPENDENCIES must be 0 or 1")
    refused=run("main-restore",tool+["RESTORE_DEPENDENCIES=1"],2,"LEAN_CACHE")
    assert refused[-1]["status"]=="refused"
    published=temp/"published";published.mkdir()
    if local:
        cache_files=Path(__file__).resolve().parent/"mathlib-assets"
        for f in cache_files.glob("*.ltar"):os.link(f,published/f.name)
    if not any(published.glob("*.ltar")):
        seed=out/"seed.log"
        with seed.open("wb") as f:
            result=subprocess.run(["lake","exe","cache","get-","Mathlib.Init"],cwd=host,env=env|{"MATHLIB_CACHE_DIR":str(published)},stdout=f,stderr=subprocess.STDOUT)
        assert result.returncode==0 and any(published.glob("*.ltar")),(result.returncode,seed.read_text()[-650:])
    served=set()
    class Storage(http.server.BaseHTTPRequestHandler):
        protocol_version="HTTP/1.1"
        def do_GET(self):
            f=published/Path(self.path.split("?",1)[0]).name
            if f.is_file() and f.suffix==".ltar":
                data=f.read_bytes();self.send_response(200);self.send_header("Content-Length",str(len(data)));self.end_headers();self.wfile.write(data);served.add(f.name)
            else:
                self.send_response(404);self.send_header("Content-Length","0");self.end_headers()
        def log_message(self,*args):pass
    class Server(http.server.ThreadingHTTPServer):request_queue_size=256
    server=Server(("127.0.0.1",0),Storage);server.daemon_threads=True
    thread=threading.Thread(target=server.serve_forever,daemon=True);thread.start()
    stack.callback(server.server_close);stack.callback(server.shutdown)
    olean=host/".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Init.olean"
    trace=olean.with_suffix(".trace")
    assert olean.is_file() and trace.is_file(),(olean,trace)
    expected=sha(olean);park(stack,olean,temp/"initial-olean");park(stack,trace,temp/"initial-trace")
    rec=run("partial-action",action,0,"LEAN_CACHE",{"MATHLIB_CACHE_GET_URL":"http://127.0.0.1:"+str(server.server_port),"MATHLIB_CACHE_DIR":str(temp/"received")})
    first=rec[0];assert first.get("mathlib_missing_olean_files",0)>0 and not warm([first]),first
    assert olean.is_file() and sha(olean)==expected and served,(olean,expected,len(served))
    rows[-1].update(restored=expected,bytes=olean.stat().st_size,served=len(served))
    assert warm(run("recovered-action",action,0,"LEAN_CACHE"))
    observer=host/"tools/scripts/maintenance_log.py";data=observer.read_bytes();observer.write_bytes(b"edited source")
    run("collision",tool,2,"runtime file collision")
    assert observer.read_bytes()==b"edited source"
    observer.unlink();assert warm(run("observer-restored",tool,0,"LEAN_CACHE"));assert observer.read_bytes()==data
    assert not (host/"Meta/tools-release.json").exists() and not list((host/"build/tools-releases").glob("*.tar.gz"))
    git("switch","--quiet","--detach",back);run("single-pin-rollback",tool,2,"tools-release.json")
assert git("rev-parse","HEAD")==orig and not git("status","--porcelain")
dest=out/"results.json";p=dest.with_suffix(".part");p.write_text(json.dumps(rows,indent=2)+"\n");p.replace(dest)
