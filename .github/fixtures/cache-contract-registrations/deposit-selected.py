from pathlib import Path
import json,os,runpy,subprocess
fx=Path(__file__).resolve().parent
spec=json.loads((fx/"registration.json").read_bytes())
host=Path.cwd()
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()==spec["selected_tree"]
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations/deposit"
runpy.run_path(str(fx/"deposit-exercise.py"))["exercise"](host,out,spec["deposit"],fx/"rollback-worktree.toml",
    set(json.loads((fx/"deposit-archive.json").read_bytes())["files"]))
