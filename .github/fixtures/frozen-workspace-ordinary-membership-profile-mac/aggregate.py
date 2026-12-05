"""Run ordinary frozen refreshes while the checkout still selects the aggregate."""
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

d=Path(__file__).resolve().parent
if len(sys.argv)>1:
    host=Path(sys.argv[1]).resolve()
    out=Path(sys.argv[2]).resolve()
    revisions=list(sys.argv[3:])
    lock=(host.parent/"make-host.lock").open("a")
    fcntl.flock(lock,fcntl.LOCK_EX)
else:
    host=Path.cwd()
    out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay/aggregate"
    revisions=[os.environ[k] for k in ("TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK")]
out.mkdir(parents=True,exist_ok=True)
names=["original","candidate","rollback"]
def git(*args):
    return subprocess.check_output(["git",*args],cwd=host).decode().strip()
def sha(raw):return hashlib.sha256(raw).hexdigest()
def undo(path,stash):
    if path.is_symlink() or path.exists():path.rename(stash.with_name(stash.name+".generated"))
    if stash.exists() or stash.is_symlink():stash.rename(path)
original=git("rev-parse","HEAD")
assert len(revisions)==3 and not git("status","--porcelain")
module="D5/S3/ConceptDynamics/InformationEscapeHierarchy/StructuralArena.lean.json"
golden="Golden/Frozen/state"
record=host/golden/module
rows=[]
env=os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),
                       MSBUILDDISABLENODEREUSE="1",UseSharedCompilation="false",DOTNET_CLI_USE_MSBUILD_SERVER="0",
                       STRATALINT_ACCEPT_COLD_BUILD="1",STRATALINT_CACHE_WRITES="false")
if len(sys.argv)>1:
    for key,suffix in [("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")]:
        env[key]=str(host.parent.parent/"frozen-retirement"/suffix)
for key in ("TRURETURING_FROZEN_INTERFACE_INVENTORY","STRATALINT_LEAN_PRODUCER_DLL","STRATALINT_FROZEN_REFRESH_MEASURER",
            "STRATALINT_REPORT_FACT_SELECTION","STRATALINT_SCOPED_REPORT_DRIVER"):
    env.pop(key,None)
with tempfile.TemporaryDirectory(dir=out.parent,prefix="aggregate-replay-") as tmp, ExitStack() as stack:
    tmp=Path(tmp)
    stack.callback(git,"switch","--quiet","--detach",original)
    git("switch","--quiet","--detach",revisions[0])
    witness=json.loads(record.read_bytes())
    seed={**witness,"declarations":[{k:v for k,v in item.items() if k not in {"libraries","axioms","strict_omega"}} for item in witness["declarations"]]}
    assert len(seed["declarations"])==76
    for path,leaf in [(host/"tools","tools"),(host/"build/tools-releases","archives"),(host/golden,"state")]:
        stash=tmp/leaf
        if path.exists() or path.is_symlink():path.rename(stash)
        stack.callback(undo,path,stash)
    record.parent.mkdir(parents=True)
    for name,rev in zip(names,revisions,strict=True):
        git("switch","--quiet","--detach",rev)
        pin=json.loads((host/"Meta/tools-release.json").read_bytes())
        plan=subprocess.check_output(["make","-n","frozen-refresh"],cwd=host,env=env,text=True)
        assert ".github/scripts/install-tools.py" in plan and "mise -C Meta/frozen-refresh exec" in plan and "mise -C Meta/frozen-workspace" not in plan
        record.write_text(json.dumps(seed,ensure_ascii=False,separators=(",",":"))+"\n")
        with (out/(name+".log")).open("wb") as log:
            rc=subprocess.run(["make","frozen-refresh"],cwd=host,env=env,stdout=log,stderr=subprocess.STDOUT).returncode
        message=(out/(name+".log")).read_text(errors="replace")
        assert rc==0 and "FROZEN_REFRESH_OK selectors=1" in message,(name,rc,message[-1500:])
        assert (host/"tools/StrataLint.Cli/StrataLint.Cli.csproj").is_file()
        actual=sha(record.read_bytes())
        assert actual=="546f265cd128706b75ab3f508439e8ccb6e5640b09a8a9d4d157a1446cc61670"
        report,=[line.rsplit("=",1)[-1] for line in message.splitlines() if line.startswith("SCOPED_LEAN_REPORT ")]
        rows.append(dict(case=name,revision=rev,pin=pin,report=report,state=actual))
        print(name,rev[:8],report,flush=True)
assert git("rev-parse","HEAD")==original and not git("status","--porcelain")
assert len({(x["pin"]["sha256"],x["report"],x["state"]) for x in rows})==1
p=out/"results.json";tmp=p.with_suffix(".part");tmp.write_text(json.dumps(rows,indent=2)+"\n");tmp.replace(p)
