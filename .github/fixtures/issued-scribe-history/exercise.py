"""Run the host's two Lean planning commands with and without the historical archive."""
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import tomllib
from pathlib import Path

control = Path(__file__).resolve().parent
cfg = json.loads((control / "selection.json").read_bytes())
subject = Path.cwd()
scratch = Path(os.environ["RUNNER_TEMP"])
out = scratch / "planner-results"
out.mkdir()
paths = scratch / "plan-changes"
plan = scratch / "current-lean-plan.json"
budget = scratch / "compute-seconds"
cache = subject / "build/tools-releases" / (cfg["archive"]["sha256"] + ".tar.gz")
probe = scratch / "planner.mk"
env = os.environ | dict(MISE_ACTIVATE_AGGRESSIVE="1", MISE_TRUSTED_CONFIG_PATHS=str(subject),
    MISE_CEILING_PATHS=str(subject.parent), SCRIBE_DOTNET=shutil.which("dotnet"),
    CI_CHANGED_PATHS_FILE=str(paths), CI_BASE=cfg["candidate"], STRATALINT_CI_COMPUTE_BUDGET=str(budget),
    GITHUB_WORKSPACE=str(subject), PLAN_FILE=str(plan))

def git(*args):
    return subprocess.check_output(["git", *args])

def digest(data):
    return hashlib.sha256(data).hexdigest()

assert git("rev-parse", "HEAD").decode().strip() == cfg["retired"]
assert git("rev-parse","HEAD^{tree}").decode().strip() == cfg["tree"]
git("update-ref", "refs/remotes/origin/dev", cfg["candidate"])
paths.write_bytes(git("diff", "--name-only", "-z", cfg["candidate"], cfg["retired"]))
assert paths.read_bytes() == b"".join(p.encode() + b"\0" for p in cfg["paths"])
selected = {name: Path(name).read_bytes() for name in cfg["profiles"]}
if "rollback_profiles" in cfg:
    original = {path: text.encode() for path, text in cfg["rollback_profiles"].items()}
else:
    original = {name: git("show", cfg["base"] + ":" + name) for name in selected}
assert original.keys() == selected.keys()
for path in selected:
    before = tomllib.loads(original[path].decode())
    after = tomllib.loads(selected[path].decode())
    tool = "http:trureturing-scribe-lean-inputs"
    old_pin, new_pin = before["tools"].pop(tool), after["tools"].pop(tool)
    assert before == after
    assert old_pin["version"] == "0.1.0-alpha.32.pr.102" and new_pin["version"] == "0.1.0-alpha.34.pr.102"
workflow = Path(".github/workflows/ci-current.yml").read_text()
hosted, = [line.strip().removeprefix("run: ") for line in workflow.splitlines()
           if "run: mise -C Meta/ci-unit-definition " in line and " current lean-plan --scope-file " in line]
entry, = [line for line in Path("Makefile").read_text().splitlines() if ' local-gate "$$GATE_BASE"' in line]
before, _ = entry.rsplit("trureturing-ci-check local-gate ", 1)
probe.write_text("gate:\n" + before + 'trureturing-ci-check write-lean-plan "$$CI_CHANGED_PATHS_FILE" "$$PLAN_FILE"\n')
template = shlex.split(hosted.split(" -- /usr/bin/env",1)[0])
archive_witness = {}
observations = {}
for phase, pins in [("original",original),("selected",selected),("rollback",original),
                    ("restored",selected),("archive",original)]:
    for name, data in pins.items():
        Path(name).write_bytes(data)
    if phase == "archive":
        subprocess.run(["python3","-I","-B",".github/scripts/install-tools.py","--cache-revision",cfg["candidate"]],
                       check=True, env=env)
        assert digest(cache.read_bytes()) == cfg["archive"]["sha256"]
    else:
        assert not cache.exists()
    jobs = {}
    for caller, command in [
        ("local",["make","--no-print-directory","-f","Makefile","-f",str(probe),"gate","BASE="+cfg["candidate"],"PURPOSE=push"]),
        ("current",["bash","-e","-o","pipefail","-c",hosted])]:
        if caller == "current":
            budget.unlink(missing_ok=True)
            subprocess.run([*template, "--","chrono-ci","budget-seconds","restore",str(budget),"7200","7200.0"],
                           check=True,env=env)
        plan.unlink(missing_ok=True)
        result = subprocess.run(command,env=env,capture_output=True,timeout=1800)
        (out / f"{phase}-{caller}.stdout").write_bytes(result.stdout)
        (out / f"{phase}-{caller}.stderr").write_bytes(result.stderr)
        job = {"exit":result.returncode}
        if phase in ("selected","restored","archive"):
            assert result.returncode == 0, (phase,caller,result.stderr[-1500:])
            data = plan.read_bytes()
            (out / f"{phase}-{caller}.json").write_bytes(data)
            value = json.loads(data)
            assert value["targets"] and value["programs"] and isinstance(value["paths"], list)
            job.update(sha256=digest(data),targets=len(value["targets"]),programs=len(value["programs"]))
            assert archive_witness.setdefault(caller, data) == data
        else:
            assert result.returncode != 0 and cache.name.encode() in result.stderr + result.stdout, (phase,caller,result.stderr[-1200:])
        jobs[caller] = job
        assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
        assert cache.exists() == (phase == "archive")
    observations[phase] = jobs
cache.unlink()
for name, data in selected.items():
    Path(name).write_bytes(data)
assert not git("status","--porcelain").strip()
(out / "observed.json").write_text(json.dumps(dict(base=cfg["base"],candidate=cfg["candidate"],
    tree=cfg["tree"],archive=cfg["archive"],observations=observations),indent=2)+"\n")
