"""Run the historical and installed Action paths on the same withdrawn registry tree."""
import base64
import json
import os
from pathlib import Path
import subprocess
import sys

fx = Path(__file__).resolve().parent
spec = json.loads((fx/"registration.json").read_bytes())
old = spec["historical_action"]
target = spec["commits"]["selected"]["oid"]
scratch = Path(os.environ["RUNNER_TEMP"])
out = scratch/"cache-contract-registrations"
paths = spec["paths"]


def git(*args,data=None):
    return subprocess.check_output(["git",*args],input=data).decode().strip()


assert git("rev-parse","HEAD") == target
assert not git("status","--porcelain") and not Path("tools").exists()
git("apply","--index","-",data=base64.b64decode((fx/"original-action.b64").read_bytes(),validate=True))
assert git("write-tree")==old["tree"]
assert git("hash-object","-w","-t","commit","--stdin",data=old["raw"].encode())==old["oid"]
git("checkout","-q","--detach",old["oid"])
for mode,filename in (("pack","historical-pack.py"),("adopt","historical-adopt.py")):
    assert not git("diff","--cached","--name-only")
    temp=scratch/("registry-"+mode+"-action")
    temp.mkdir()
    env=os.environ|{"RUNNER_TEMP":str(temp)}
    subprocess.run([sys.executable,"-B",fx/filename],check=True,env=env)
    result=temp/"cache-contract-registrations"
    data=json.loads((result/"accepted.json").read_bytes())
    assert git("write-tree")==spec["selected_tree"]
    assert all(data["observations"][n]["tree"]==spec["selected_tree"] for n in ("selected","withdraw-script","restored"))
    assert sorted(git("diff","--cached","--name-only").splitlines())==sorted(paths)
    result.rename(out/mode)
    git("restore","--source=HEAD","--staged","--worktree","--",*paths)
git("checkout","-q","--detach",target)
assert not git("status","--porcelain") and git("rev-parse","HEAD^{tree}")==spec["selected_tree"]
