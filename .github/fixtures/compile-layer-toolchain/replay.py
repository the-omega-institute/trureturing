import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import yaml


root = Path.cwd()
out = Path(os.environ["LAYER_RESULTS"])
out.mkdir(parents=True)
base, head = sys.argv[1:3]
action = Path(".github/actions/lean-compile-layer/action.yml")
workflow = Path(".github/workflows/ci-lean-release-compile.yml")


def call(*args, **kw):
    return subprocess.check_output(args, text=True, **kw).strip()


assert call("git", "rev-parse", "HEAD") == head
assert call("git", "rev-parse", "HEAD^") == base
assert call("git", "diff", "--name-only", base, head) == str(action)
repo_job = yaml.safe_load(workflow.read_bytes())["jobs"]
common, worker = repo_job["common"], repo_job["worker"]
ref = "./.github/actions/lean-compile-layer"
for job in [common, worker]:
    checkout, = [s for s in job["steps"] if s.get("uses", "").startswith("actions/checkout@")]
    assert checkout["with"]["ref"] == "${{ inputs.source }}"
    layer, = [s for s in job["steps"] if s.get("uses") == ref]
    assert job["steps"].index(checkout) < job["steps"].index(layer)
    assert layer["with"]["stage"] == ("common" if job is common else "${{ matrix.stage }}")
assert worker["needs"] == "common" and worker["strategy"]["matrix"]["stage"] == [0, 1, 2, 3]
assert call("git", "hash-object", "tools/scripts/workflow/install-lean-toolchain.sh") == "26c8cc30f45a82c7d17d06991ed502150cb0cf02"
old = subprocess.check_output(["git", "show", f"{base}:{action}"])
new = action.read_bytes()
pin = Path("lean-toolchain")
valid = pin.read_bytes()
env = dict(os.environ, GITHUB_WORKSPACE=str(root))
results = []
try:
    for mode in ["original", "candidate", "rollback"]:
        selected = new if mode == "candidate" else old
        action.write_bytes(selected)
        steps = yaml.safe_load(action.read_bytes())["runs"]["steps"]
        setup, = [s for s in steps if "--github-path" in s.get("run", "")]
        if mode == "candidate":
            bootstrap = steps[steps.index(setup)-1]
            assert bootstrap["uses"] == "jdx/mise-action@924e7c586e33d7d4bae9c14e26c5d22e2beb6e78"
            assert bootstrap["with"]["working_directory"] == "Meta/analysis-toolchain"
            assert bootstrap["with"]["install_args"] == "http:trureturing-lean-toolchain http:elan-init"
            assert not any("install-lean-toolchain.sh" in s.get("run", "") for s in steps)
        for case in ["valid", "empty", "missing"]:
            if case == "empty":
                pin.write_bytes(b"")
            elif case == "missing":
                pin.unlink()
            prefix = out / (mode + "-" + case)
            path = prefix.with_suffix(".path")
            child = dict(env, GITHUB_PATH=str(path), **setup.get("env", {}))
            executed = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", setup["run"]],
                                      env=child, capture_output=True)
            prefix.with_suffix(".stdout").write_bytes(executed.stdout)
            prefix.with_suffix(".stderr").write_bytes(executed.stderr)
            items = path.read_text().splitlines() if path.exists() else []
            versions = [line for line in executed.stdout.decode().splitlines() if line.startswith("Lake version")]
            if case == "valid":
                assert executed.returncode == 0 and len(items) == len(versions) == 1, executed
                actual = call(str(Path(items[0]) / "lake"), "--version", env=child)
                path_env = dict(child, PATH=items[0]+os.pathsep+child["PATH"])
                assert actual == versions[0] == call("lake", "--version", env=path_env)
                assert Path(shutil.which("lake", path=path_env["PATH"])).parent == Path(items[0])
            else:
                assert executed.returncode > 0 and items == [] and versions == [], executed
            row = dict(mode=mode, case=case, exit=executed.returncode, path=items, lake=versions,
                       action_sha256=hashlib.sha256(selected).hexdigest())
            results.append(row)
            (out/"results.json").write_text(json.dumps(results, indent=2)+"\n")
            print(json.dumps(row), flush=True)
            pin.write_bytes(valid)
finally:
    pin.write_bytes(valid)
    action.write_bytes(new)
for i in range(3):
    for key in ["case","exit","path","lake"]:
        assert results[i][key] == results[i+3][key] == results[i+6][key], (key, results)
assert call("git", "status", "--porcelain") == ""
