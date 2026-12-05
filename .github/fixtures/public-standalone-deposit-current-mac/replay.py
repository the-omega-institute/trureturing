"""Replay selected first-freeze deposits and each component rollback on a fixed host."""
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

local = len(sys.argv) > 1
if local:
    host, out = (Path(a).resolve() for a in sys.argv[1:3])
    base, head, rollback, old_scribe = sys.argv[3:]
    lock = (host.parent/"make-host.lock").open("a")
    fcntl.flock(lock, fcntl.LOCK_EX)
else:
    host = Path.cwd()
    out = Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
    base, head, rollback, old_scribe = (os.environ["TEST_HOST_"+key] for key in ("BASE","CANDIDATE","ROLLBACK","OLD_SCRIBE"))
out.mkdir(exist_ok=True, parents=True)
stem = "D5/S3/Analytic/Chebyshev/PositivityThreshold"
module = stem+".lean"
gid = stem+".forall_pos_eval_T_iff_one_le"
protected = "f6bfe8bd3a1a66efd17684ffa8f58ab7d137c5c3"
member = host/("Golden/Frozen/state/"+module+".json")
mirror = host/("Blueprint/"+stem+".md")
report = host/".lake/build/stratalint/delivery-lean-report.json"
pin = host/"Meta/tools-release.json"
report_sha = "2a47876bdbc7cdba30229ca502bf3ab203ef46031cffbfbb8e3eb9c6df9c22fb"
member_sha = "a5ed2e92ad57f0ef162fcdee68b5cc74a3da9f1ed5086716e132712c1b8885e5"
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None
def git(*args):
    return subprocess.check_output(["git",*args],cwd=host,text=True).strip()
def save(path, data):
    tmp = path.with_suffix(".part")
    tmp.write_text(json.dumps(data,indent=2)+"\n")
    tmp.replace(path)
def park(stack, path, destination):
    if path.exists(): path.rename(destination)
    def restore():
        if path.exists(): path.rename(destination.with_name(destination.name+".generated"))
        if destination.exists(): destination.rename(path)
    stack.callback(restore)
assert git("diff","--name-only",head,rollback) == "Meta/lean-deposit-standalone/mise.toml"
assert git("diff","--name-only",head,old_scribe) == "Meta/scribe-emit/mise.toml"
assert git("rev-parse","--verify",protected+"^{commit}") == protected
assert sha(host/module) == "0c6704d0c1ba4949d770059bf73ec4244d8966df756e7582befab6e0a5e5c009"
original = git("rev-parse","HEAD")
assert not git("status","--porcelain")
env = os.environ | dict(SCRIBE_DOTNET=str(Path(shutil.which("dotnet")).resolve()),
    MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),STRATALINT_ACCEPT_COLD_BUILD="1",
    STRATALINT_CACHE_WRITES="false",UseSharedCompilation="false",DOTNET_EnableDiagnostics="0",
    MSBUILDDISABLENODEREUSE="1",DOTNET_CLI_USE_MSBUILD_SERVER="0")
for key in ("ATOM_ID","STRATALINT_LEAN_PRODUCER_DLL","SCRIBE_LEAN_INTERFACE_INVENTORY","STRATALINT_REPORT_FACT_SELECTION",
            "TRURETURING_FROZEN_INTERFACE_INVENTORY","STRATALINT_FROZEN_REFRESH_MEASURER"):
    env.pop(key,None)
if local:
    for var, folder in [("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")]:
        env[var] = str(host.parent.parent/"frozen-retirement"/folder)
rows = []
with tempfile.TemporaryDirectory(dir=out.parent) as scratch, ExitStack() as stack:
    tmp = Path(scratch)
    stack.callback(git,"switch","--quiet","--detach",original)
    git("switch","--quiet","--detach",base)
    for path, leaf in [(host/"tools","tools"),(host/"build/tools-releases","cache"),(report.parent,"reports"),(member,"member")]:
        park(stack,path,tmp/leaf)
    baseline = mirror.read_bytes()
    stack.callback(mirror.write_bytes,baseline)
    env.update(LAKE_CACHE_DIR=str(tmp/"cache-lake"),LAKE_ARTIFACT_CACHE="false",LAKE_RESTORE_ARTIFACTS="false")
    def case(name, revision, entry, expected, needle, *overrides, first=False):
        git("switch","--quiet","--detach",revision)
        if first: member.unlink(missing_ok=True)
        folder = out/name
        folder.mkdir(exist_ok=True)
        args = [entry,"BASE="+protected,"GID="+gid,*overrides]
        plan = subprocess.check_output(["make","-n",*args],cwd=host,env=env,text=True)
        (folder/"plan.txt").write_text(plan)
        before = (sha(member),member.stat().st_ino) if member.is_file() else None
        with (folder/"make.log").open("wb") as stream:
            code = subprocess.run(["make",*args],cwd=host,env=env,stdout=stream,stderr=stream).returncode
        message = (folder/"make.log").read_text(errors="replace")
        row = dict(case=name,revision=revision,entry=entry,exit=code,pin=pin.exists(),state=sha(member),
                   report=sha(report),mirror=sha(mirror),installer="python3 -I -B .github/scripts/install-tools.py" in plan)
        save(folder/"receipt.json",row)
        print(name,code,row["state"],flush=True)
        assert code==expected and needle in message,(name,code,message[-2400:])
        if expected==0:
            assert (row["state"],row["report"])==(member_sha,report_sha) and mirror.read_bytes()==baseline
            assert "DEPOSIT_HEADER_CHECKED" in message and "SCOPED_LEAN_REPORT_VERIFIED" in message
            if first:
                assert "detail=ledger-align --add" in message
                for p in (member,report,mirror): (folder/p.name).write_bytes(p.read_bytes())
            else:
                assert before==(sha(member),member.stat().st_ino) and "detail=ledger-align --add" not in message
        elif before:
            assert before==(sha(member),member.stat().st_ino)
        else:
            assert not member.exists()
        if not pin.exists():
            assert not list((host/"build/tools-releases").glob("*.tar.gz")) and not (host/"tools/StrataLint.Cli/StrataLint.Cli.csproj").exists()
        rows.append(row)
    for tag,revision in [("old",base),("candidate",head),("rollback",rollback)]:
        for entry in ["deposit","deposit-uncovered"]:
            case("aggregate-"+tag+"-"+entry,revision,entry,0,"PLAYBOOK_DEPOSIT_FROZEN",first=True)
    for path,leaf in [(host/"tools","old-tools"),(host/"build/tools-releases","old-cache"),(pin,"old-pin"),(report.parent,"old-reports")]:
        park(stack,path,tmp/leaf)
    for entry in ("deposit","deposit-uncovered"):
        case("original-no-aggregate-"+entry,base,entry,2,"Meta/tools-release.json",first=True)
        case("first-"+entry,head,entry,0,"PLAYBOOK_DEPOSIT_FROZEN",first=True)
        case("repeat-"+entry,head,entry,0,"module-already-frozen")
        case("invalid-base-"+entry,head,entry,2,"base does not resolve","BASE=missing-deposit-ref")
        case("invalid-input-"+entry,head,entry,2,"GID does not resolve","GID=D5/no-such-module.bad")
        case("deposit-rollback-"+entry,rollback,entry,2,"Meta/tools-release.json",first=True)
    case("scribe-rollback",old_scribe,"deposit",2,"required dependency_sources registration has no files",first=True)
assert git("rev-parse","HEAD")==original and not git("status","--porcelain")
save(out/"results.json",rows)
