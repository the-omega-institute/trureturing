"""Measure production dependency preparation and the original push consumer on one checkout."""
import hashlib
import json
import os
import platform
import re
import resource
import runpy
import shutil
import signal
import subprocess
import time
from pathlib import Path

out = Path(os.environ["RUNNER_TEMP"]) / "omega-cold-result"
out.mkdir(exist_ok=True)
expected = json.loads(Path(__file__).with_name("original.json").read_bytes())
base, revision, tree = (expected["binding"][k] for k in ("base", "retired", "tree"))
budget = expected["budget_seconds"]


def git(*args):
    return subprocess.check_output(["git", *args]).decode().strip()


def state():
    paths = {"mathlib": ".lake/packages/mathlib", "host": ".lake/build", "reg": "Reg/.lake/build"}
    return {name: sum(1 for _ in Path(path).rglob("*.olean")) for name, path in paths.items()}


def record():
    (out / "measured.json").write_text(json.dumps(result, indent=2) + "\n")


instrument = runpy.run_path(str(Path(__file__).with_name('sample-processes.py')))

def run(name, command):
    start = time.monotonic()
    with (out / (name + ".stdout")).open("wb") as stdout, (out / (name + ".stderr")).open("wb") as stderr:
        proc = subprocess.Popen(command, stdout=stdout, stderr=stderr, start_new_session=True)
        timers = instrument["start"](out,proc.pid,max(1,deadline-start)) if name == "consumer" else []
        try:
            code = proc.wait(timeout=max(0, deadline - start))
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            code = 124
        finally:
            for timer in timers: timer.cancel()
    result["commands"][name] = {"argv": command, "raw_exit": code, "seconds": time.monotonic() - start}
    record()
    return code


assert git("rev-parse", "HEAD", "HEAD^{tree}", "refs/remotes/origin/dev").splitlines() == [revision, tree, base]
assert not git("status", "--porcelain")
assert not any(Path(p).exists() for p in ("tools", "Meta/tools-release.json", "build/tools-releases"))
assert platform.machine() in ("arm64", "aarch64")
original = expected["command"]
registered = json.loads(Path("Meta/ci-units.json").read_bytes())["units"]["omega-consumer"]["command"]
assert original == ["bash", "-e", "-o", "pipefail", "-c", registered]
result = {"binding": expected["binding"], "runner": os.environ["RUNNER_OS"], "arch": platform.machine(),
          "mode": os.environ["CACHE_MODE"], "matched_key": os.environ["MATCHED_KEY"],
          "dependency_outcome": os.environ["DEPENDENCY_OUTCOME"], "before_prepare": state(),
          "tools": {}, "budget_seconds": budget, "commands": {}}
record()
assert result["before_prepare"]["host"] == result["before_prepare"]["reg"] == 0
if result["mode"] == "empty" or not result["matched_key"]:
    assert result["before_prepare"]["mathlib"] == 0
for tool in ("lake", "lean", "mise"):
    result["tools"][tool] = subprocess.check_output([tool, "--version"], text=True).strip()
paths = out / "changed-paths"
env = os.environ | {"MISE_ACTIVATE_AGGRESSIVE":"1"}
subprocess.run(["mise", "-C", "Meta/local-ci-paths", "exec", "http:chrono-ci", "--", "/usr/bin/env",
                "-C", os.getcwd(), "chrono-ci", "worktree-paths", base, paths], check=True, env=env)
assert sorted(p.decode() for p in paths.read_bytes().split(b"\0") if p) == sorted(expected["paths"])
os.environ.update(CI_EXPECTED_BASE=base, CI_CHANGED_PATHS_FILE=str(paths))
result['worker_environment'] = {'LEAN_NUM_THREADS': os.environ.get('LEAN_NUM_THREADS')}
def machine():
    readings = {}
    for field in ('hw.logicalcpu', 'hw.memsize', 'vm.swapusage'):
        readings[field] = subprocess.check_output(['sysctl','-n',field],text=True).strip()
    readings['vm_stat'] = subprocess.check_output(['vm_stat'],text=True)
    readings['child_maxrss'] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return readings
result['machine_before'] = machine()
material = runpy.run_path(str(Path(__file__).with_name('materials.py')))
watcher = material['begin'](Path.cwd(), out)
start = time.monotonic()
deadline = start + budget
try:
    code = run("prepare", ["bash", ".github/actions/lean-compile-layer/prepare-dependencies.sh"])
    result["after_prepare"] = state()
    if code:
        raise SystemExit(code)
    assert result["after_prepare"]["mathlib"] > 0
    assert result["after_prepare"]["host"] == result["after_prepare"]["reg"] == 0
    assert not os.environ.get('LEAN_NUM_THREADS')
    recovery = runpy.run_path(str(Path(__file__).with_name('restore.py')))
    recovery['recover'](out,expected,run,state,result)
    record()
    code = run("consumer", original)
    combined = "\n".join((out / ("consumer." + suffix)).read_text(errors="replace") for suffix in ("stdout", "stderr"))
    matches = re.findall(r"(?m)^Portable consumer targets \((\d+)\): (.+?)$", combined)
    assert len(matches) == 1
    n, names = matches[0]
    assert int(n) == len(expected["targets"]) == 138 and names.split() == expected["targets"]
    result["targets"] = names.split()
    if code:
        raise SystemExit(code)
    result["audited_modules"] = int(re.search(r"Dual compilation and exported declarations checked: (\d+) modules", combined)[1])
    result["declaration_audits"] = [int(s) for s in re.findall(r"Measured official axiom dependencies for (\d+) declarations", combined)]
    source = Path(".lake/build/omega-checks/selected-official-axioms.json")
    shutil.copyfile(source, out / source.name)
    result["report_sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
    assert json.loads(source.read_bytes()) and result["audited_modules"] and result["declaration_audits"]
finally:
    result["elapsed_seconds"] = time.monotonic() - start
    result["final_status"] = git("status", "--porcelain")
    instrument['source_claims'](out)
    result['machine_after'] = machine()
    result['material_failures'] = material['finish'](watcher, out, expected['aggregate_digests'])
    record()
    assert not result["final_status"] and not result["material_failures"]
