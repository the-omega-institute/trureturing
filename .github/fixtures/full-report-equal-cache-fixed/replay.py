"""Run full Make preparation on a small declared set of real project modules."""
from contextlib import ExitStack
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

if len(sys.argv) == 4:
    host, out, config = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
    refs = json.loads(config.read_bytes())["refs"]
else:
    host = Path.cwd()
    out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
    refs = json.loads(os.environ["PREPARE_REFS"])
out.mkdir(exist_ok=True, parents=True)
source = "D5/S3/ConceptDynamics/InformationEscapeHierarchy/StructuralArena"
other = "D5/S3/ConceptDynamics/InformationEscape/Arena"
objects = [host / ".lake/build/lib/lean" / (name + ".olean") for name in (source, other)]
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(host.parent),
    "MISE_ACTIVATE_AGGRESSIVE": "1", "STRATALINT_ACCEPT_COLD_BUILD": "1", "STRATALINT_CACHE_WRITES": "false",
    "MSBUILDDISABLENODEREUSE": "1", "DOTNET_CLI_USE_MSBUILD_SERVER": "0", "UseSharedCompilation": "false",
    "STRATALINT_LEAN_BUILD_TARGETS": "[]", "PYTHONDONTWRITEBYTECODE": "1"}
if sys.platform == "darwin":
    env["PATH"] = "/opt/homebrew/bin:" + env["PATH"]
    for key in ("data", "cache", "state"):
        env["MISE_" + key.upper() + "_DIR"] = str(host.parent.parent / "frozen-retirement" / ("mise-" + key))
for name in ("FULL_BUILD", "LEAN_TARGETS", "STRATALINT_LEAN_PRODUCER_DLL", "STRATALINT_LEAN_SCOPE_SELECTOR"):
    env.pop(name, None)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=host, text=True).strip()


def park(stack, path, target):
    if path.exists() or path.is_symlink():
        path.rename(target)
    def restore():
        if path.exists() or path.is_symlink():
            path.rename(target.with_name(target.name + "-generated"))
        if target.exists() or target.is_symlink():
            target.rename(path)
    stack.callback(restore)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


rows = {}
with ExitStack() as outer:
    if len(sys.argv) == 4:
        lock = outer.enter_context((host.parent / "make-host.lock").open("a"))
        fcntl.flock(lock, fcntl.LOCK_EX)
    original = git("rev-parse", "HEAD")
    assert not git("status", "--porcelain")
    # On hosted runners all scratch archives are outside the uploaded result.
    tmp = Path(outer.enter_context(tempfile.TemporaryDirectory(dir=out.parent, prefix="full-prepare-")))
    outer.callback(git, "switch", "--quiet", "--detach", original)
    git("switch", "--quiet", "--detach", refs["original"])
    for rel in ("tools", "build/tools-releases"):
        park(outer, host / rel, tmp / Path(rel).name)
    for i, artifact in enumerate(objects):
        park(outer, artifact, tmp / ("saved-object-" + str(i)))
    pin = host / "Meta/tools-release.json"
    declaration = host / "lean-report-inputs.json"

    def run(label, ref, expected, message="", full=True, extra=None, fault=False):
        git("switch", "--quiet", "--detach", ref)
        before = declaration.read_bytes()
        value = json.loads(before)
        names = ["NoSuchFullReportInput"] if fault else [source, other]
        value["report_modules"] = {"include": [{"pattern": name + ".lean", "optional": False} for name in names], "exclude": []}
        try:
            declaration.write_text(json.dumps(value, ensure_ascii=False) + "\n")
            args = ["make", "lean-report-prepare", *(["FULL_BUILD=1"] if full else [])]
            mode = env | (extra or {})
            plan = subprocess.check_output(["make", "-n", *args[1:]], cwd=host, env=mode, text=True)
            log = out / (label + ".log")
            with log.open("wb") as stream:
                code = subprocess.run(args, cwd=host, env=mode, stdout=stream, stderr=subprocess.STDOUT).returncode
            data = log.read_text(errors="replace")
            assert code == expected and message in data, (label, code, data[-1500:])
            row = dict(ref=ref, exit=code, aggregate=pin.exists(), diagnostic=message,
                installer=".github/scripts/install-tools.py" in plan, runtime="prepare-full" in plan)
            if code == 0:
                row["objects"] = {str(p.relative_to(host)): sha(p) for p in objects}
                if label in ("old-aggregate", "new-retired"):
                    evidence = out / (label + "-objects")
                    evidence.mkdir(exist_ok=True)
                    for obj in objects:
                        shutil.copy2(obj, evidence / obj.name)
            rows[label] = row
            print(label, row, flush=True)
            (out / (label + ".json")).write_text(json.dumps(row, indent=2) + "\n")
        finally:
            declaration.write_bytes(before)

    env.update(LAKE_ARTIFACT_CACHE="false", LAKE_RESTORE_ARTIFACTS="false", LAKE_CACHE_DIR=str(tmp / "empty-cache"))
    run("old-aggregate", refs["original"], 0)
    run("new-aggregate", refs["candidate"], 0)
    assert rows["old-aggregate"]["objects"] == rows["new-aggregate"]["objects"]
    # A missing tracked pin stays absent across git switches when the pin blob is unchanged.
    for rel in ("tools", "build/tools-releases", "Meta/tools-release.json"):
        park(outer, host / rel, tmp / ("historical-" + Path(rel).name))
    run("old-retired", refs["original"], 2, "Meta/tools-release.json")
    run("full-guard", refs["candidate"], 2, "full build requires explicit FULL_BUILD=1", full=False)
    objects[0].unlink()
    run("new-retired", refs["candidate"], 0)
    assert rows["new-retired"]["objects"] == rows["old-aggregate"]["objects"] and not rows["new-retired"]["installer"]
    stamp = objects[0].stat()
    run("repeat", refs["candidate"], 0)
    assert (stamp.st_ino, stamp.st_mtime_ns) == (objects[0].stat().st_ino, objects[0].stat().st_mtime_ns)
    run("invalid-program", refs["candidate"], 2, "invalid preparation targets", extra={"STRATALINT_LEAN_BUILD_TARGETS": '["A/../B"]'})
    run("invalid-producer", refs["candidate"], 2, "missing prebuilt Lean producer DLL", extra={"STRATALINT_LEAN_PRODUCER_DLL": "missing.dll"})
    run("invalid-registration", refs["candidate"], 2, "required registration has no files", fault=True)
    run("previous-preparer", refs["previous-preparer"], 2, "usage: trureturing-report-prepare --targets ROOTS")
    run("previous-workspace", refs["previous-workspace"], 2, "Usage: trureturing-compiled-judge-runtime")
    assert not pin.exists() and not (host / "tools/.release-sha256").exists() and not list((host / "build/tools-releases").glob("*.tar.gz"))
assert git("rev-parse", "HEAD") == original and not git("status", "--porcelain")
part = out / "results.part"
part.write_text(json.dumps(rows, indent=2) + "\n")
part.replace(out / "results.json")
