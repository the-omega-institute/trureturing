from pathlib import Path
import json,os,runpy,subprocess
fixture=Path(__file__).resolve().parent;host=Path.cwd()
spec=json.loads((fixture/"registration.json").read_bytes())
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()==spec["selected_tree"]
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
exercise=runpy.run_path(str(fixture/"options-exercise.py"))["exercise"]
inputs={"maintainer":((fixture/"generator.py").read_bytes(),(fixture/"original.cs").read_bytes())}
exercise(host,Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations/options",spec["options"],inputs)
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
