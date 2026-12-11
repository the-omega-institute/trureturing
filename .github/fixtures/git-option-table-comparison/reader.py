from pathlib import Path
from hashlib import sha256
import json,os,runpy,shutil,subprocess,sys
fixture,host,author=(Path(v).resolve() for v in sys.argv[1:])
spec=json.loads((fixture/"candidate.json").read_bytes());out=Path(os.environ["RUNNER_TEMP"])/"options-result"
lib=runpy.run_path(str(fixture/"exercise.py"));rule=lib["RULE"];table=lib["TABLE"]
def head(p):return subprocess.check_output(["git","-C",p,"rev-parse","HEAD"],text=True).strip()
assert head(host)==spec["head"] and head(author)==spec["revision"]
aggregate=host/"Meta/tools-release.json";assert json.loads(aggregate.read_bytes())==spec["aggregate"]
subprocess.run([sys.executable,"-I","-B",".github/scripts/install-tools.py","--archive-only"],cwd=host,check=True)
inputs={key:((where/rule).read_bytes(),(where/table).read_bytes()) for key,where in (("maintainer",author),("host-archive",host))}
for script,model in inputs.values():
    assert sha256(script).hexdigest()==spec["operator"] and sha256(model).hexdigest()==spec["committed"]
assert inputs["maintainer"]==inputs["host-archive"]
aggregate.unlink();shutil.rmtree(host/"tools")
cache=host/"build/tools-releases"
if cache.is_dir():shutil.rmtree(cache)
report=lib["exercise"](host,out,spec,inputs)
assert report["cases"]["maintainer"]==report["cases"]["host-archive"]
assert not aggregate.exists() and not (host/"tools").exists()
