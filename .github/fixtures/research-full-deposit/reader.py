"""Compare the protected checkout's archived command with the new Make entry."""
from hashlib import sha256
from pathlib import Path
import json
import os
import runpy
import shutil
import subprocess

host = Path.cwd()
fixture = Path(os.environ["DEPOSIT_FIXTURE"])
out = Path(os.environ["RUNNER_TEMP"]) / "deposit-result"
out.mkdir()
candidate = json.loads((fixture / "candidate.json").read_bytes())
reference = candidate["reference"]

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

assert git("rev-parse", "HEAD") == candidate["head"]
aggregate = host / "Meta/tools-release.json"
assert json.loads(aggregate.read_bytes()) == candidate["aggregate"]
profile = host / "Meta/research-deposit/mise.toml"
assert sha256(profile.read_bytes()).hexdigest() == candidate["profile"]
assert not (host / "tools").exists()
subprocess.run(["python3", ".github/scripts/install-tools.py", "--archive-only"], check=True)
old = host / "tools/scripts/agent/openproblem/op-land.sh"
assert sha256(old.read_bytes()).hexdigest() == candidate["archived_shell"]
historical = {p.relative_to(host) for p in (host / "tools").rglob("*") if p.is_file()}
scratch = Path(os.environ["RUNNER_TEMP"])
foreign = scratch / "unrelated-deposit"
subprocess.run(["git", "init", "-q", foreign], check=True)
env = os.environ | {"OP_BASE_GIT": str(foreign / ".git"), "MISE_TRUSTED_CONFIG_PATHS": str(host)}
refusal = [str(host), "D5/S3/Analytic/Chebyshev/PositivityThreshold", "research-guard", "Compare repository identity"]
args = ["make", "--no-print-directory", "research-deposit", "RESEARCH_MODULE="+refusal[1],
        "RESEARCH_BRANCH="+refusal[2], "RESEARCH_TITLE="+refusal[3]]
def reject(label, command, code):
    check = subprocess.run(command, env=env, capture_output=True)
    (out / (label + ".stdout")).write_bytes(check.stdout)
    (out / (label + ".stderr")).write_bytes(check.stderr)
    assert check.returncode == code and b"LAND_ABORT_FOREIGN_CLONE" in check.stdout, (label, check.stderr[-1500:])
    assert b"LAND_START" not in check.stdout and git("rev-parse", "HEAD") == candidate["head"]

reject("new-foreign", args, 2)
selected = profile.read_bytes()
profile.unlink()
try:
    reject("historical-foreign", ["bash", old, *refusal], 7)
finally:
    profile.write_bytes(selected)
reject("restored-foreign", args, 2)
shutil.rmtree(host / "tools")
cache = host / "build/tools-releases"
if cache.is_dir():
    shutil.rmtree(cache)
git("config", "user.name", "Research qualification")
git("config", "user.email", "research-qualification@localhost")
git("rm", "--", "Meta/tools-release.json")
git("commit", "-qm", "Withdraw the aggregate before the research deposit replay")
result = runpy.run_path(str(fixture / "exercise.py"))["exercise"](host, out, reference, fixture / "rollback.toml", {str(p) for p in historical})
residual = {p.relative_to(host) for p in (host / "tools").rglob("*") if p.is_file()}
report = json.loads((out/"remaining-tools.json").read_bytes())
assert {str(p) for p in historical.intersection(residual)} == set(report["runtime_members"])
assert not aggregate.exists() and not old.exists()
result.update(archive=candidate["aggregate"]["sha256"], historical_shell=candidate["archived_shell"],
              foreign_exit={"historical":7,"selected":2,"restored":2})
(out / "verified.json").write_text(json.dumps(result, indent=2) + "\n")
