from pathlib import Path
import os,json,subprocess,runpy
fixture=Path(__file__).resolve().parent
host=Path.cwd()
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"/"amend"
spec=json.loads((fixture/"research-binding.json").read_bytes())
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()==spec["selected_tree"]
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
artifact=runpy.run_path(str(fixture/"amend-exercise.py"))["exercise"](fixture,out,host,spec["amend"],True)
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
(out/"verified.json").write_text(json.dumps(artifact,indent=2))
