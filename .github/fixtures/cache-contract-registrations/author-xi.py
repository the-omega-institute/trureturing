"""Exercise both author files via the experiments Make target with file withdrawal controls."""
from pathlib import Path
import json, os, subprocess
from hashlib import sha256
fx = Path(__file__).resolve().parent
spec = json.loads((fx/"registration.json").read_bytes())
host = Path.cwd()
exp = host.parent/"trureturing-experiments"
out = Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations/xi"
out.mkdir()
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()==spec["selected_tree"]
assert subprocess.check_output(["git","-C",exp,"rev-parse","HEAD"],text=True).strip()==spec["experiment"]
sources = spec["removed"]
stored = {path:(exp/path).read_bytes() for path in sources}
checks = {}
env = os.environ | {"PYTHONDONTWRITEBYTECODE":"1"}
try:
    for phase, dropped in [("selected",None),("withdraw-test",sources[0]),("restore-test",None),("withdraw-operator",sources[1]),("restored",None)]:
        if dropped:
            (exp/dropped).unlink()
        else:
            for path,data in stored.items():
                (exp/path).write_bytes(data)
        run = subprocess.run(["make","-C",exp/"tools","xi-quantization-test"],capture_output=True,env=env)
        (out/(phase+".stdout")).write_bytes(run.stdout)
        (out/(phase+".stderr")).write_bytes(run.stderr)
        if dropped:
            assert run.returncode != 0 and Path(dropped).stem.encode() in run.stderr, (dropped,run.stderr[-3000:])
        else:
            assert run.returncode == 0 and b"Ran 11 tests" in run.stderr, run.stderr[-3000:]
        checks[phase] = dict(exit=run.returncode,dropped=dropped)
finally:
    for path,data in stored.items():
        (exp/path).write_bytes(data)
assert not subprocess.check_output(["git","-C",exp,"status","--porcelain"])
(out/"accepted.json").write_text(json.dumps({"source_sha256":{p:sha256(d).hexdigest() for p,d in stored.items()},"checks":checks},indent=2)+"\n")
