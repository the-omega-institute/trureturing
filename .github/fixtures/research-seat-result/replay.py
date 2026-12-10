"""Replay the installed wait-preset and restart entry points, with a completed runner and on-disk attempts."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FLIGHT = "aaaaaaaaaaaaaaaaaaaaaaaa"
PIPE = Path("tools/scripts/agent/openproblem/pipeline")
BASE = "23695944ee16ebc8b43becd4f0dda585b56712b0"
SOURCE = "df78500cb7a36e40b40eae6c09ad25d1a66f8306"

def execute(root, checkout, case, files, expected, recorded=False, env_extra=None, rollback=False, direct=None):
    sshx = root / "worker runs"
    scratch = root / "scratch with spaces"
    state = root / "state"
    tools = root / "bin"
    tree = root / "math worktree"
    brief = root / "review brief.md"
    for directory in (sshx, scratch/"preset", scratch/"logs", state/"running", tools, tree):
        directory.mkdir(parents=True)
    brief.write_text("Review the recorded attempt.\n")
    (tools/"ps").write_text("#!/bin/sh\nprintf '%s\\n' '19 1 bash /unrelated'\n")
    (tools/"ps").chmod(0o755)
    for name, kind in files:
        path = sshx/FLIGHT/("attempt-"+name)
        path.mkdir(parents=True)
        result = path/"result.json"
        if kind == "file":
            result.write_text('{"conclusion":{"verdict":"approved"}}\n')
        elif kind == "dir":
            result.mkdir()
        elif kind == "dead":
            result.symlink_to("not-present")
        elif kind == "link":
            result.symlink_to(brief)
    env = dict(os.environ | (env_extra or {}), SSHX_HOME=str(sshx), OP_SCRATCH=str(scratch), OP_STATE=str(state),
               OP_POLL_SECONDS="0", OP_NAME_PREFIX="team-", PATH=str(tools)+":"+os.environ["PATH"])
    def call(argv):
        p=subprocess.run(argv,env=env,capture_output=True,timeout=45)
        return (p.returncode, p.stdout.decode().replace(str(root),"<root>"),p.stderr.decode().replace(str(root),"<root>"))
    def run(program, *args):
        return call(["bash", checkout/PIPE/program,*args])
    selected="<root>/worker runs/"+FLIGHT+"/attempt-"+expected+"/result.json" if expected else "NO_RESULT"
    if direct:
        response=call([*direct,FLIGHT])
        if rollback:
            assert response[0]==3 and not response[1] and "usage:" in response[2],(case,response)
        else:
            assert response==(0,selected+"\n",""),(case,response)
        return dict(result=list(response))
    preset = scratch/"preset/team-rev"
    preset.write_text("WAIT "+FLIGHT+"\n")
    seat=run("seat-wait.sh","team-rev",brief,tree,"review")
    if rollback:
        assert seat[0]==3 and seat[1]=="DISPATCH_EXIT=3\n" and "usage:" in seat[2] and preset.is_file(),(case,seat)
        preset.unlink()
    else:
        assert seat==(0,"PRESET team-rev\n"+selected+"\nDISPATCH_EXIT=0\n",""),(case,seat)
        assert not preset.exists()
    (scratch/"flights.txt").write_text("team-rev "+FLIGHT+"\n")
    (state/"running/job.job").write_text("bash /old/seat-wait.sh team-rev x y review\n")
    if recorded:
        (scratch/"logs/rev.log").write_text("received "+str(sshx/FLIGHT/"attempt-2/result.json")+"\n")
    restart=run("resume-after-restart.sh")
    if rollback and not recorded:
        assert restart[0]==3 and "usage:" in restart[2] and (state/"running/job.job").is_file() and not (state/"spool/job.job").exists(),(case,restart)
    else:
        assert restart[0]==0 and (state/"spool/job.job").is_file(),(case,restart)
    restored=preset.read_text().replace(str(root),"<root>").strip() if preset.exists() else None
    if recorded:
        selected="<root>/worker runs/"+FLIGHT+"/attempt-2/result.json"
    assert restored==("DONE "+selected if expected and (not rollback or recorded) else None),(case,restart,restored)
    return dict(wait=list(seat),restart=list(restart),preset=restored)

def compare(checkout, env_extra=None, rollback=False, direct=None):
    sets=[
      ("no-directory",[],None),("no-regular-results",[("40","dir"),("42","dead")],None),
      ("numeric-latest",[("2","file"),("10","file"),("11","missing")],"10"),
      ("padded-tie",[("02","file"),("0002","file"),("2","file")],"2"),
      ("all-zero",[("00","file"),("000","file")],"000"),
      ("unbounded",[("9"*65,"file"),("1"+"0"*65,"file")],"1"+"0"*65),
      ("unicode-decimal",[("18","file"),("२१","file"),("²","file")],"२१"),
      ("invalid-suffix",[("-2","file"),("+3","file"),("9a","file"),("４","file")],"４"),
      ("result-link",[("2","file"),("7","link")],"7"),
      ("log-priority",[("2","file"),("10","file")],"10")]
    out={}
    for name,files,expected in sets:
        with tempfile.TemporaryDirectory(prefix="research-result-") as tmp:
            out[name]=execute(Path(tmp),checkout,name,files,expected,name=="log-priority",env_extra,rollback,direct)
    source=checkout/PIPE/"common.sh"
    return dict(dev=BASE,source=SOURCE,common_sha256=hashlib.sha256(source.read_bytes()).hexdigest() if source.is_file() else None,cases=out)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("checkout",type=Path)
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    result=compare(args.checkout.resolve())
    args.out.write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
    print(len(result["cases"]),"waiter and recovery pairs")
