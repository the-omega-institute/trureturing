"""Replay the installed mirror command against an isolated remote and recorded required checks."""
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

PROFILE = Path("Meta/final-ci-reading/mise.toml")
ENTRY = Path("tools/scripts/agent/integration-mirror.sh")

def digest(data):
    return sha256(data).hexdigest()

def call(*args, cwd=None, env=None):
    return subprocess.check_output([str(x) for x in args], cwd=cwd, env=env, stderr=subprocess.PIPE).decode().strip()

def replay(temp, installed, before, after, previous_profile, selected_profile, cases):
    main = temp/"main"
    remote = temp/"remote.git"
    linked = temp/"operator"
    commands = temp/"commands"
    commands.mkdir()
    gh=commands/"gh"
    shutil.copyfile(Path(__file__).parent/"replay-gh.py",gh)
    gh.chmod(0o755)
    case_file = temp/"case.json"
    env=os.environ|{"GIT_CONFIG_NOSYSTEM":"1", "GIT_CONFIG_GLOBAL":os.devnull,
                    "MISE_TRUSTED_CONFIG_PATHS":str(linked), "MISE_CEILING_PATHS":str(linked),
                    "MISE_QUIET":"1", "OP_SCRATCH":"", "MIRROR_REPLAY_CASE":str(case_file),
                    "PATH":str(commands)+os.pathsep+os.environ["PATH"]}
    def git(*args):
        return call("git","-C",main,*args,env=env)
    call("git","init","--bare","-q",remote,env=env)
    call("git","init","-q","-b","dev",main,env=env)
    git("config","user.name","Mirror replay")
    git("config","user.email","mirror@example.invalid")
    git("commit","--allow-empty","-qm","Initial revision")
    since=git("rev-parse","HEAD")
    git("branch","integration-fixture")
    original="Original development change (#33874)"
    git("commit","--allow-empty","-qm",original)
    landing=git("rev-parse","HEAD")
    git("checkout","-qb","fixture-mirror",since)
    git("commit","--allow-empty","-qm","mirror: #33874 "+original,"-m","Original-Dev-Commit: "+landing)
    head=git("rev-parse","HEAD")
    git("remote","add","origin",remote)
    git("push","-q","origin","dev","integration-fixture",head+":refs/pull/33886/head")
    git("worktree","add","-q","-b","fixture-operator",linked,since)
    entry=linked/ENTRY
    entry.parent.mkdir(parents=True)
    protocol=linked/"tools/scripts/worktree"
    protocol.symlink_to(installed/"tools/scripts/worktree",target_is_directory=True)
    profile=linked/PROFILE
    profile.parent.mkdir(parents=True)
    state=temp/"state.jsonl"
    marker=temp/"merge-request"
    def run(label,mode,name,expected):
        print(f"Mirror case {label} ({mode})", flush=True)
        row=cases[name]
        profile.unlink(missing_ok=True)
        if mode!="standalone":
            profile.write_bytes(previous_profile if mode=="withdrawn" else selected_profile)
        entry.write_bytes(before if mode=="original" else after)
        state.unlink(missing_ok=True)
        marker.unlink(missing_ok=True)
        case_file.write_text(json.dumps(dict(checks=row["checks"],head=head,landing=landing,marker=str(marker))))
        p=subprocess.run(["bash",entry,"--integration","integration-fixture","--since",since,"--state",state],
                         cwd=linked,env=env,text=True,capture_output=True,timeout=120)
        assert state.is_file(), (label,p.returncode,p.stdout[-3600:],p.stderr[-2300:])
        recorded,=state.read_text().splitlines()
        receipt=json.loads(recorded)
        codes={"red":66,"incomplete":69,"green":0}
        assert (p.returncode,receipt["status"],receipt["verdicts"],marker.exists())==(
            codes[expected],"merged" if expected=="green" else expected,row["checks"],expected=="green"),(label,p.returncode,p.stdout,p.stderr)
        assert receipt["head"]==head and receipt["merge"]==landing and receipt["mirror_pr"]==33886
        return dict(code=p.returncode,status=receipt["status"],merge_requested=marker.exists(),verdicts=receipt["verdicts"])
    comparisons={}
    for name,row in cases.items():
        prior=run(name,"original",name,row["original"])
        current=run(name,"selected",name,row["original"])
        assert prior==current
        comparisons[name]=current
    withdrawal=run("withdrawn","withdrawn","33886","incomplete")
    restoration=run("restored","selected","33886","green")
    standalone=run("standalone","standalone","cancelled","red")
    return dict(cases=comparisons,withdrawn=withdrawal,restored=restoration,standalone=standalone)

if __name__=="__main__":
    host,output,fixture=map(lambda p:Path(p).resolve(),sys.argv[1:])
    binding=json.loads((fixture/"binding.json").read_bytes())
    assert call("git","-C",host,"rev-parse","HEAD")==binding["head"]
    pin=json.loads((host/"Meta/tools-release.json").read_bytes())
    subprocess.run([sys.executable,"-I","-B",host/".github/scripts/install-tools.py","--archive-only"],cwd=host,check=True)
    assert (host/"tools/.release-sha256").read_text().strip()==pin["sha256"]
    selected_profile=(host/PROFILE).read_bytes()
    assert digest(selected_profile)==binding["profile"]
    cases=json.loads((fixture/"verdicts-comparison.json").read_bytes())["cases"]
    for number in ("33886","33872"):
        actual=json.loads(call("gh","pr","checks",number,"--repo","the-omega-institute/trureturing","--required",
                               "--json","name,state,bucket,link,workflow,event,startedAt,completedAt"))
        assert actual==cases[number]["checks"]
    entry=(host/ENTRY).read_bytes()
    if "installed" in binding:
        before=(fixture/"previous.sh").read_bytes()
        after=entry
        assert pin==binding["installed"]["selected"]
    else:
        before=entry
        after=(fixture/"selected.sh").read_bytes()
    assert digest(before)==binding["before"] and digest(after)==binding["after"]
    with TemporaryDirectory() as folder:
        result=replay(Path(folder),host,before,after,(fixture/"previous-profile.toml").read_bytes(),selected_profile,cases)
    output.write_text(json.dumps(result|dict(head=binding["head"],source=binding["release"]["source"],pin=pin,operator=digest(after))))
