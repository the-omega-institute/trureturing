"""Run the original author dispatch, mirror brief and scan operator on the selected host."""
from hashlib import sha256
from pathlib import Path
import json,os,platform,shutil,subprocess
host=Path.cwd().resolve()
fixture=Path(__file__).resolve().parent
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
env=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":str(host),"MISE_CEILING_PATHS":str(host.parent),"MISE_YES":"1","MISE_QUIET":"1","PYTHONDONTWRITEBYTECODE":"1"}
def git(*args):return subprocess.check_output(["git",*args],cwd=host,text=True).strip()
spec=json.loads((fixture/"research-binding.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==spec["selected_tree"]
scan=dict(probe=json.loads((fixture/"scan-probe.json").read_bytes()))
for name in ("inflight-selected.py","direct-slot-selected.py","scan-selected.py"):
    script=fixture/name
    exec(compile(script.read_bytes(),str(script),"exec"),globals().copy())
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
