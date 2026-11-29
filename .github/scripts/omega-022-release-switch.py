"""Measure the two published releases on unchanged D5 source files in the host."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


OLD_HOST = "b54a9e9c91692e67fe59011ef9d548cb96017e76"
NEW_HOST = "d3e496687a4f5d8972f08fafe5616823d5512f65"
PINS = ["lakefile.toml", "lake-manifest.json", "Reg/lake-manifest.json", "Meta/omegamath-release.json"]
MODULES = ["D5.S0.Computability.GuardedWall", "D5.S3.Quantum.AURICOmega.OmegaArithmeticHorizon"]
TARGETS = ["+" + module + ":olean" for module in MODULES]
LAKE = ["lake", "--no-cache", "--no-ansi"]
OUT = Path(os.environ["RUNNER_TEMP"]) / "release-switch"
OUT.mkdir()
result = {"old_host": OLD_HOST, "new_host": NEW_HOST, "steps": {}}


def run(name, args, expected=0):
    start = time.monotonic()
    done = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (OUT / (name + ".log")).write_bytes(done.stdout)
    result["steps"][name] = {"exit": done.returncode, "seconds": round(time.monotonic() - start, 3)}
    print(name, result["steps"][name], flush=True)
    print(done.stdout.decode(errors="replace"), flush=True)
    if done.returncode != expected:
        raise RuntimeError(f"{name} exited {done.returncode}, expected {expected}")
    return done.stdout.decode()


def blob(revision, path):
    return subprocess.check_output(["git", "show", revision + ":" + path])


def activate(revision, tag):
    for path in PINS:
        Path(path).write_bytes(blob(revision, path))
    receipt = json.loads(Path(PINS[-1]).read_bytes())
    assert receipt["tag"] == tag
    run("install-" + tag, ["make", "verify-omegamath-release"])


def snapshot():
    state = {}
    for module in MODULES:
        path = Path(".lake/build/lib/lean") / (module.replace(".", "/") + ".olean")
        metadata = path.stat()
        state[module] = {"inode": metadata.st_ino, "mtime_ns": metadata.st_mtime_ns,
                         "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
    return state


try:
    run("fetch-host-inputs", ["git", "fetch", "--no-tags", "--depth=1", "origin", OLD_HOST, NEW_HOST])
    for path in [m.replace(".", "/") + ".lean" for m in MODULES] + ["Makefile", "lean-toolchain", ".github/scripts/verify-omegamath-release.py"]:
        assert blob(OLD_HOST, path) == Path(path).read_bytes() == blob(NEW_HOST, path)
    activate(OLD_HOST, "v0.2.1")
    run("baseline", LAKE + ["build", *TARGETS])
    before = result["before"] = snapshot()
    activate(NEW_HOST, "v0.2.2")
    run("unchanged-no-build", LAKE + ["--no-build", "build", TARGETS[0]])
    refusal = run("changed-no-build", LAKE + ["--no-build", "build", TARGETS[1]], expected=3)
    assert MODULES[1] in refusal and "out-of-date" in refusal
    log = run("switch-build", LAKE + ["build", *TARGETS])
    built = re.findall(r"\] Built (\S+)", log)
    assert built == [MODULES[1]], built
    run("final-no-build", LAKE + ["--no-build", "build", *TARGETS])
    after = result["after"] = snapshot()
    assert before[MODULES[0]] == after[MODULES[0]]
    assert before[MODULES[1]]["mtime_ns"] != after[MODULES[1]]["mtime_ns"]
    result["built"] = built
    result["passed"] = True
finally:
    (OUT / "result.json").write_text(json.dumps(result, indent=2) + "\n")
