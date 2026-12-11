"""Compare both released and archived commands in the protected operator checkout."""
from hashlib import sha256
from pathlib import Path
import json,os,runpy,subprocess
host=Path.cwd().resolve();fixture=Path(os.environ["AMEND_FIXTURE"])
out=Path(os.environ["RUNNER_TEMP"])/"amend-result";out.mkdir(exist_ok=True)
candidate=json.loads((fixture/"candidate.json").read_bytes())
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==candidate["head"]
ref=candidate["reference"]
profile=host/"Meta/research-amend/mise.toml"
assert sha256(profile.read_bytes()).hexdigest()==candidate["profile"] and sha256((host/"Meta/research-renderer-corpus/mise.toml").read_bytes()).hexdigest()==candidate["renderer"]
aggregate=host/"Meta/tools-release.json"
assert json.loads(aggregate.read_bytes())==candidate["aggregate"]
def git(*argv):return subprocess.check_output(["git",*argv],text=True).strip()
def save_profile(text):
    if text is None:profile.unlink()
    else:profile.write_bytes(text)
    git("add","--",str(profile));git("commit","-qm","Select command input for research comparison")
git("config","user.name","Research qualification");git("config","user.email","research-qualification@localhost")
subprocess.run(["python3",".github/scripts/install-tools.py","--archive-only"],check=True)
old=host/"tools/scripts/agent/openproblem/op-land-amend.sh";assert sha256(old.read_bytes()).hexdigest()==candidate["shell"]
pin=profile.read_bytes();save_profile(None)
refused=host/"D5/S3/Analytic/Chebyshev/PositivityThreshold.lean"
previous=refused.read_bytes();refused.write_bytes(previous+b"\n-- original guard input\n")
proc=subprocess.run(["make","--no-print-directory","research-amend"],capture_output=True)
assert proc.returncode==2 and b"AMEND_REFUSED_LEAN_CHANGED" in proc.stdout
(out/"rollback-shell.stdout").write_bytes(proc.stdout);(out/"rollback-shell.stderr").write_bytes(proc.stderr)
refused.write_bytes(previous);save_profile(pin)
# A separate checkout on the same protected revision follows the new entry without the aggregate.
import shutil
bundle_files={p.relative_to(host) for p in (host/"tools").rglob("*") if p.is_file()}
assert old.relative_to(host) in bundle_files
shutil.rmtree(host/"tools");cache=host/"build/tools-releases"
if cache.is_dir():shutil.rmtree(cache)
git("rm","--","Meta/tools-release.json");git("commit","-qm","Withdraw the aggregate before the real amendment")
observed=runpy.run_path(str(fixture/"exercise.py"))["exercise"](fixture,out,host,ref,True)
residual=[str(p.relative_to(host)) for p in (host/"tools").rglob("*") if p.is_file()]
(out/"remaining-tools.json").write_text(json.dumps(residual,indent=2))
assert not aggregate.exists() and not cache.exists() and not bundle_files.intersection(map(Path,residual)),residual
assert not old.exists()
(out/"verified.json").write_text(json.dumps(observed,indent=2))
