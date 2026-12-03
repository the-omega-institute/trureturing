"""Run the source job's exact Omega activation step on the fixed host and a retired checkout."""
from pathlib import Path
import json
import os
import platform
import subprocess
import yaml

full = Path.cwd()
base = os.environ["OMEGA_HEADER_BASE"]
candidate = os.environ["OMEGA_HEADER_CANDIDATE"]
scratch = Path(os.environ["RUNNER_TEMP"])
evidence = scratch / "omega-activation"
evidence.mkdir()
changed = scratch / "changed-paths"
clean = scratch / "host-without-aggregate"
entry = ".github/scripts/omega-consumer.py"
workflow = ".github/workflows/ci-current.yml"
real = "D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.lean"

def git(w, *args):
    return subprocess.check_output(["git", *args], cwd=w)

assert platform.machine() == "aarch64"
assert git(full, "rev-parse", "HEAD").decode().strip() == candidate
assert git(full, "rev-parse", "HEAD^").decode().strip() == base
assert (full / real).is_file()
assert git(full, "show", base + ":" + workflow) == (full / workflow).read_bytes()
spec = yaml.safe_load((full / workflow).read_bytes())
step, = [s for s in spec["jobs"]["source"]["steps"] if s.get("id") == "omega_headers"]
assert ".github/scripts/omega-consumer.py --activation" in step["run"]
subprocess.run(["make", "install-tools"], cwd=full, check=True)
git(full, "worktree", "add", "--detach", str(clean), candidate)
(clean / "Meta/tools-release.json").unlink()
old = git(full, "show", base + ":" + entry)
new = (full / entry).read_bytes()
rows = []
cases = [
    ("empty", b"", False, 0, "skip"),
    ("docs", b"README.md\0", False, 0, "skip"),
    ("source", real.encode() + b"\0", False, 0, "headers"),
    ("shared", b"lean-toolchain\0", False, 0, "run"),
    ("mixed", real.encode() + b"\0Meta/ci-units.json\0", False, 0, "run"),
    ("workflow", workflow.encode() + b"\0", True, 0, "skip"),
    ("workflow-and-source", workflow.encode() + b"\0" + real.encode() + b"\0", True, 0, "headers"),
    ("invalid", b"D5/../Example.lean\0", False, 1, ""),
    ("missing", None, False, 2, ""),
]
for w in (full, clean):
    pin = w / "Meta/ci-path-selection/mise.toml"
    original_pin = git(full, "show", base + ":Meta/ci-path-selection/mise.toml")
    selected_pin = git(full, "show", candidate + ":Meta/ci-path-selection/mise.toml")
    dag = ".github/scripts/omega_consumer_dag.py"
    try:
        for mode in ("original", "candidate", "rollback"):
            (w / entry).write_bytes(new if mode == "candidate" else old)
            (w / dag).write_bytes(git(full, "show", (base if mode == "original" else candidate) + ":" + dag))
            pin.write_bytes(original_pin if mode == "original" else selected_pin)
            for label, data, compare, expected, route in cases:
                if data is None:
                    changed.unlink(missing_ok=True)
                else:
                    changed.write_bytes(data)
                key = ("full" if w == full else "clean") + "-" + mode + "-" + label
                actions = evidence / (key + ".output")
                actions.write_bytes(b"")
                env = dict(os.environ, GITHUB_OUTPUT=str(actions), CI_EXPECTED_BASE=base if compare else "",
                           MISE_TRUSTED_CONFIG_PATHS=str(w), PYTHONDONTWRITEBYTECODE="1")
                p = subprocess.run(["bash", "-euo", "pipefail", "-c", step["run"]], cwd=w, env=env, capture_output=True)
                (evidence / (key + ".stderr")).write_bytes(p.stderr)
                actual = actions.read_text().strip()
                if w == clean and mode != "candidate":
                    assert p.returncode and "No module named 'ci_detect'" in p.stderr.decode() and not actual, key
                else:
                    assert (p.returncode, actual) == (expected, "activation=" + route if not expected else ""), (key, p.returncode, actual)
                rows.append(dict(mode=mode, bundled=w==full, case=label, exit=p.returncode, receipt=actual))
    finally:
        pin.write_bytes(selected_pin)
        (w / entry).write_bytes(new)
        (w / dag).write_bytes(git(full, "show", candidate + ":" + dag))
assert not any((clean / name).exists() for name in ("Meta/tools-release.json", "tools", "build/tools-releases"))
(evidence / "results.json").write_text(json.dumps(rows, indent=2) + "\n")
