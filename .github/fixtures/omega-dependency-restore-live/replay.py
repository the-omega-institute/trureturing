"""Compare both exact workflow steps on one hosted ARM runner."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tomllib

root = Path(os.environ["GITHUB_WORKSPACE"])
out = Path(os.environ["RUNNER_TEMP"]) / "omega-restore-replay"
out.mkdir(exist_ok=True)
revs = json.loads(Path(sys.argv[1]).read_text())
mode = sys.argv[2]
profile = Path("Meta/elan-cache-key/mise.toml")
pin = Path("Meta/tools-release.json")
reader = Path("tools/scripts/worktree/lean_actions.py")

def git(*args):
    return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_text()) if path.is_file() else None

def command(rev, workflow, job):
    yaml = git("show", f"{rev}:{workflow}").split(f"\n  {job}:\n", 1)[1]
    step = yaml.split("      - id: lean_seeds\n", 1)[1].split("\n      - ", 1)[0]
    assert step.endswith("          lake -d Reg env true")
    return step, step.split("        run: |\n", 1)[1]

def installed_reader(version, system):
    cfg = tomllib.loads(profile.read_text())["tools"]["http:trureturing-dependency-cache"]
    assert cfg["version"] == version
    name = "http:trureturing-dependency-cache"
    mise = ["mise", "-C", str(profile.parent)]
    subprocess.run([*mise, "install", name], check=True, cwd=root)
    program = Path(subprocess.check_output(
        [*mise, "which", "trureturing-dependency-cache", "--tool", name], text=True, cwd=root).strip())
    expected = cfg["platforms"][f"{system}-arm64"]["checksum"]
    assert f"sha256:{digest(program)}" == expected
    return expected

os.chdir(root)
expected_platform = {"Linux": "linux", "Darwin": "macos"}
system = expected_platform[platform.system()]
assert platform.machine() in {"aarch64", "arm64"}
packages = Path(".lake/packages")
interface = packages / "leanInspectorInterface"
reg = Path("Reg/lakefile.toml")
stamp = Path(".lake/.stratalint-lean-cache-stamp.json")
record = Path("build/lean-cache/dependency-restored.json")
marker = packages / ".stratalint-actions-inputs.json"
file_snapshots = {path: path.read_bytes() if path.is_file() else None for path in (reg, stamp, record, marker)}
assert file_snapshots[reg] is not None
interface_pin, = [p["rev"] for p in load(Path("Reg/lake-manifest.json"))["packages"]
                  if p["name"] == "leanInspectorInterface"]
mathlib, = [p["rev"] for p in load(Path("lake-manifest.json"))["packages"] if p["name"] == "mathlib"]
assert git("-C", str(interface), "rev-parse", "HEAD") == interface_pin
assert git("-C", str(packages / "mathlib"), "rev-parse", "HEAD") == mathlib
key = f"lean-dependency-v4-{mathlib}-{platform.system().lower()}-arm64-12-1"
placements = {"original": "base", "candidate": "head", "old-command": "rollback",
              "retired": "retired", "package-rollback": "package"}
selected = ("original", "candidate", "old-command") if mode == "live" else ("retired", "package-rollback")
assert git("rev-parse", "HEAD") == revs["head" if mode == "live" else "retired"]
assert mode in {"live", "retired"}
if mode == "live":
    assert load(pin) == revs["pin"]
    assert Path("tools/.release-sha256").read_text().strip() == revs["pin"]["sha256"]
    assert digest(reader) == revs["python_sha256"]
else:
    assert not pin.exists() and not Path("tools").exists() and not Path("build/tools-releases").exists()
baseline = load(out / "live.json")
rows = []
details = {
    "system": system, "machine": platform.machine(), "revisions": revs,
    "python_sha256": digest(reader) if reader.is_file() else None,
    "lean": subprocess.check_output(["lake", "--version"], text=True).strip(),
    "lens": {},
}
for label in selected:
    rev = revs[placements[label]]
    if label == "package-rollback":
        git("checkout", "--detach", rev)
        assert git("diff", "--name-only", "HEAD^", "HEAD") == str(profile)
    if label in {"candidate", "retired", "package-rollback"}:
        version = "0.1.0-alpha.1" if label == "package-rollback" else "0.1.0-alpha.2"
        details["lens"][label] = installed_reader(version, system)
    for workflow, job in revs["files"].items():
        step, run = command(rev, workflow, job)
        original = command(revs["base"], workflow, job)[0]
        candidate = command(revs["head"], workflow, job)[0]
        assert step == (original if label in {"original", "old-command"} else candidate)
        cases = [
            ("restored", "success", False),
            ("skipped", "skipped", False),
            ("bad-outcome", "unrecognized", False),
            ("invalid-reg", "success", True),
        ]
        for case, outcome, damaged in cases:
            try:
                stamp.unlink(missing_ok=True)
                record.unlink(missing_ok=True)
                marker.write_text(json.dumps({"inputs_sha256": "fa" * 32}))
                reg.write_bytes(b"invalid = [\n" if damaged else file_snapshots[reg])
                log = out / f"{job}-{case}-{label}"
                log.mkdir()
                envfile = log / "env"
                envfile.write_text("")
                env = os.environ | {
                    "DEPENDENCY_KEY": key if outcome == "success" else "",
                    "DEPENDENCY_OUTCOME": outcome, "GITHUB_ENV": str(envfile),
                    "GITHUB_JOB": job, "STRATALINT_CACHE_CHECKED_OUT_SHA": revs["head"],
                }
                if 'MISE_ACTIVATE_AGGRESSIVE: "1"' in step:
                    env["MISE_ACTIVATE_AGGRESSIVE"] = "1"
                result = subprocess.run(["bash", "-exo", "pipefail", "-c", run], env=env, capture_output=True)
                (log / "stdout").write_bytes(result.stdout)
                (log / "stderr").write_bytes(result.stderr)
                receipts = [json.loads(line.split(b" ", 1)[1]) for line in result.stdout.splitlines()
                            if line.startswith(b"LEAN_ACTIONS_CACHE ")]
                probe = bool(re.search(rb"^\+ lake -d Reg env true$", result.stderr, re.M))
                observed = dict(exit=result.returncode, receipts=receipts, stamp=load(stamp), record=load(record),
                                env=envfile.read_text(), probe=probe,
                                interface=git("-C", str(interface), "rev-parse", "HEAD"))
                row = dict(job=job, case=case, mode=label, observed=observed)
                (log / "observation.json").write_text(json.dumps(row, indent=2) + "\n")
                rows.append(row)
                if label == "package-rollback":
                    assert observed == dict(exit=2, receipts=[], stamp=None, record=None, env="",
                                            probe=False, interface=interface_pin), row
                    message = b"CI_INPUT_FAILED usage: trureturing-dependency-cache keys --repository DIR"
                    assert message in result.stderr.splitlines(), result.stderr
                else:
                    assert bool(result.returncode) == (case in {"bad-outcome", "invalid-reg"}), (row, result.stderr)
                    assert probe == (case != "bad-outcome"), (row, result.stderr)
                    assert len(receipts) == int(case != "bad-outcome"), row
                    if receipts:
                        assert receipts[0]["status"] == ("miss" if case == "skipped" else "restored"), row
                    if damaged:
                        assert b"lakefile.toml" in result.stderr, result.stderr
                    if label != "original":
                        original_row, = [r for r in (rows if baseline is None else baseline["rows"])
                                         if (r["job"], r["case"], r["mode"]) == (job, case, "original")]
                        assert observed == original_row["observed"], (row, original_row)
                print(job, case, label, result.returncode, probe, flush=True)
            finally:
                for path, prior in file_snapshots.items():
                    if prior is None:
                        path.unlink(missing_ok=True)
                    else:
                        path.write_bytes(prior)
    if label in {"retired", "package-rollback"}:
        assert not pin.exists() and not Path("tools").exists() and not Path("build/tools-releases").exists()
(out / f"{mode}.json").write_text(json.dumps(dict(details=details, rows=rows), indent=2) + "\n")
