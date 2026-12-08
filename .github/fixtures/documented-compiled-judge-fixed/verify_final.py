"""Run the released compiled judge through the ordinary host Make target."""
import argparse
from contextlib import contextmanager
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tomllib
from urllib.request import urlopen
import zipfile

from host_projection import (
    DRIVER, DRIVER_PIN, LOCK, MODES, OLD_RUNTIME_PIN, ORIGINAL_RUNTIMES, PROFILE,
    RUNNERS, RUNTIME, profile_bytes, read, require, save, sha,
)

RESULT_KEYS = ("judge_passes", "typed_capacity_phases", "artifacts", "unittest_ok")
TEST = "test_typed_generated_identity_and_publication"
CACHE = "build/tools-releases"
STAMP = "tools/.release-sha256"
PROBE = "tools/scripts/worktree/lean-cache-run.sh"
LIVE = {
    "live-D5": "D5/S3/ConceptDynamics/InformationEscape/Arena.lean",
    "live-Reg": "Reg/Support/LegacyRelations/Preemption.lean",
}
COLLISION = "tools/lean-inspector/build_inputs.py"
GOOD = {
    "installed": ("original", "installed", "rollback-locked", "restored-locked"),
    "cold": ("cold-locked", "warm-locked", "retired", "rollback-retired", "restored-retired", "recovered"),
}
BAD = {
    "installed": ("installed-missing-source",),
    "cold": ("source-collision", "empty-budget", *LIVE),
}
AGGREGATE_PHASES = ("original", "rollback-locked")


def git(root, *args):
    return subprocess.check_output(["git", "-c", "core.fsmonitor=false", "-C", root, *args], text=True).strip()


def file_signature(path):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode), f"expected a regular file at {path}")
    return [sha(path.read_bytes()), info.st_mode & 0o111, info.st_ino, info.st_mtime_ns]


@contextmanager
def temporary_bytes(path, replacement=None):
    previous = path.read_bytes()
    mode = stat.S_IMODE(path.stat().st_mode)
    try:
        if replacement is None:
            path.unlink()
        else:
            path.write_bytes(replacement)
        yield
    finally:
        path.write_bytes(previous)
        path.chmod(mode)


def download(url, digest):
    with urlopen(url, timeout=120) as response:
        raw = response.read()
    require(sha(raw) == digest, f"release asset checksum differs for {url}")
    return raw


def original_config(path, program, runner):
    table = tomllib.loads(path.read_text())["tools"][f"http:{program}"]
    key = {"linux-aarch64": "linux-arm64", "macos-aarch64": "macos-arm64"}[RUNNERS[runner]]
    entry = table["platforms"][key]
    return table["version"], entry["url"], entry["checksum"].removeprefix("sha256:")


def tar_member(raw, name):
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
        member = archive.getmember(name)
        require(member.isfile(), f"expected a regular archive member {name}")
        return archive.extractfile(member).read()


def mise_resolution(root, env, path, program):
    # Use the same isolated pin lookup as Make.
    parent = (root / path).parent
    scoped = env | {"MISE_OVERRIDE_CONFIG_FILENAMES": Path(path).name, "MISE_CEILING_PATHS": str(parent.parent)}
    resolve = ["mise", "-C", str(parent)]
    subprocess.run([*resolve, "install", f"http:{program}"], cwd=root, env=scoped, check=True)
    result = subprocess.check_output([*resolve, "which", program, "--tool", f"http:{program}"],
                                     cwd=root, env=scoped, text=True).strip()
    executable = Path(result).resolve(strict=True)
    require(Path(env["MISE_DATA_DIR"]).resolve() in executable.parents, f"mise supplied an external executable: {result}")
    return executable


def prepare_release_controls(root, out, candidate, runner, env, historical):
    row = candidate["release"]["files"][RUNNERS[runner]]
    archive = download(row["url"], row["sha256"])
    manifest = tar_member(archive, "runtime-files.txt").decode().splitlines()
    owned = [path for path in manifest if path.startswith("tools/")]
    require(len(owned) > 0 and len(owned) == len(set(owned)) and PROBE in owned and COLLISION in owned,
            "invalid runtime manifest")

    version, url, checksum = original_config(root / DRIVER_PIN, DRIVER, runner)
    driver = download(url, checksum)
    driver_exe = mise_resolution(root, env, DRIVER_PIN, DRIVER)
    require(sha(driver) == sha(driver_exe.read_bytes()), "installed driver bytes differ from #112")
    version_old, old_url, old_digest = original_config(root / OLD_RUNTIME_PIN, RUNTIME, runner)
    old_archive = download(old_url, old_digest)
    previous = out / "predecessor-runtime"
    previous.write_bytes(tar_member(old_archive, RUNTIME))
    previous.chmod(0o700)
    refusal = subprocess.run([previous, "--host-root", root], cwd=root, env=env, capture_output=True)
    (out / "predecessor.stdout").write_bytes(refusal.stdout)
    (out / "predecessor.stderr").write_bytes(refusal.stderr)
    previous.unlink()
    originals = historical["locked"]
    require((refusal.returncode, refusal.stdout.decode(), refusal.stderr.decode()) ==
            (originals["exit"], originals["stdout"], originals["stderr"]), "old runtime lock behavior differs")
    targets = subprocess.check_output([driver_exe, "--print-lean-targets"], cwd=root, env=env)
    (out / "driver-targets.txt").write_bytes(targets)
    require(targets.decode() == originals["originals"][candidate["edition"]]["out"], "driver changed its listing")
    return owned, {"selected_archive": row["sha256"], "selected_binary": sha(tar_member(archive, RUNTIME)),
                   "driver": sha(driver), "driver_version": version,
                   "predecessor_archive": old_digest, "predecessor_version": version_old}


def aggregate_state(root):
    cache = root / CACHE
    return {
        "stamp": (root / STAMP).read_text().strip() if (root / STAMP).is_file() else None,
        "archives": {path.name: sha(path.read_bytes()) for path in sorted(cache.glob("*.tar.gz"))},
    }


# The shim delegates every call. Its journal observes an installer entry even when
# the aggregate installation and archive are already present.
TRACE_SHIM = """import json, os, sys
from pathlib import Path

program = Path(sys.argv[0]).name
args = sys.argv[1:]
trace = os.environ.get("COMPILED_JUDGE_TRACE")
if trace:
    installer = program == "python3" and any(arg.endswith(".github/scripts/install-tools.py") for arg in args)
    nested_lean = program == "make" and len(args) == 4 and args[0] == "-C" and args[2] == "lean"
    if program == "mise" or installer or nested_lean:
        with open(trace, "a") as log:
            log.write(json.dumps({
                "program": program, "args": args, "cwd": os.getcwd(),
                "config": os.environ.get("MISE_OVERRIDE_CONFIG_FILENAMES"),
                "runtime": os.environ.get("TRURETURING_COMPILED_JUDGE_RUNTIME"),
            }) + "\\n")
real = os.environ["COMPILED_JUDGE_REAL_" + program.upper()]
os.execv(real, [real, *args])
"""


def environment(root, temp):
    shim = temp / "bin"
    shim.mkdir(parents=True)
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(("MISE_", "COMPILED_JUDGE_"))
           and key not in ("TRURETURING_INTERFACE_INVENTORY", "TRURETURING_REG_MANIFEST",
                           "TRURETURING_REG_CONFIG_DIR", "TRURETURING_COMPILED_JUDGE_RUNTIME",
                           "STRATALINT_NATIVE_DOTNET_CLI", "STRATALINT_LEAN_PRODUCER_DLL",
                           "STRATALINT_CI_COMPUTE_BUDGET", "STRATALINT_CI_COMPUTE_ACTIVE",
                           "MAKEFLAGS", "MAKELEVEL", "MAKEOVERRIDES", "MFLAGS")}
    for program in ("mise", "python3", "make"):
        real = shutil.which(program)
        require(real is not None, f"missing {program}")
        env[f"COMPILED_JUDGE_REAL_{program.upper()}"] = real
        file = shim / program
        file.write_text(f"#!{sys.executable}\n" + TRACE_SHIM)
        file.chmod(0o700)
    return env | {
        "PATH": str(shim) + os.pathsep + env["PATH"],
        "MISE_DATA_DIR": str(temp / "mise-data"), "MISE_CACHE_DIR": str(temp / "mise-cache"),
        "MISE_STATE_DIR": str(temp / "mise-state"), "MISE_CONFIG_DIR": str(temp / "mise-config"),
        "MISE_GLOBAL_CONFIG_FILE": str(temp / "global.toml"), "MISE_SYSTEM_CONFIG_FILE": str(temp / "system.toml"),
        "MISE_CEILING_PATHS": str(root.parent), "MISE_TRUSTED_CONFIG_PATHS": str(root), "MISE_YES": "1",
        "MISE_AUTO_INSTALL": "1", "STRATALINT_ACCEPT_COLD_BUILD": "1", "STRATALINT_CACHE_WRITES": "false",
        "PYTHONUTF8": "1", "PYTHONDONTWRITEBYTECODE": "1",
    }


def inspect_run(directory, source):
    result = read(directory / "result.json")
    log = (directory / "make.log").read_text(errors="replace")
    records = directory / "records" / TEST
    passes = sorted(line.strip() for line in log.splitlines() if line.lstrip().startswith("[PASS]"))
    phases = sorted(path.name for path in records.iterdir() if path.is_dir()) if records.is_dir() else []
    require(result["sha"] == source and result["judge_passes"] == passes
            and result["typed_capacity_phases"] == phases
            and result["unittest_ok"] == bool(re.search(r"^OK$", log, re.M)), "capture does not match raw output")
    if result["exit"] == 0:
        artifacts = {}
        for entry in records.glob("*-artifacts"):
            reports = {}
            for archive in entry.glob("*.zip"):
                with zipfile.ZipFile(archive) as bundle:
                    report = bundle.read("raw-lean-report.json")
                    contents = bundle.read("raw-lean-report.json.materials.zip")
                with zipfile.ZipFile(io.BytesIO(contents)) as materials:
                    members = {name: sha(materials.read(name)) for name in materials.namelist()}
                reports[archive.stem] = {"report": sha(report), "materials": sha(contents), "content": members}
            require(reports == read(entry / "result.json"), f"artifact bytes differ in {entry.name}")
            artifacts[entry.name] = reports
        require(result["artifacts"] == artifacts, "recorded report and material digests differ")
    return result, log


def typed_controls(directory, phases):
    controls = {}
    for phase in phases:
        if phase.endswith("-artifacts"):
            continue
        row = read(directory / "records" / TEST / phase / "result.json")
        if phase.endswith("-publication"):
            require(row["before"] == row["after"] and set(row["before"]) == {"Left", "ConflictRight"},
                    f"failed batch changed prior reports in {phase}")
            controls[phase] = sorted(row["after"])
            continue
        for call in row["calls"]:
            # Keep the operation, ordered module inputs and generated index
            # transitions. Scratch paths are unique to each execution.
            call["arguments"] = [Path(arg).name if Path(arg).is_absolute() else arg for arg in call["arguments"]]
        controls[phase] = row
    return controls


def aggregate_collision(log, trace, result):
    """Keep the exact nested runtime refusal and GNU Make exit propagation."""
    nested, = [row for row in trace if row["program"] == "make"]
    marker = "trureturing-compiled-judge-runtime: runtime file collision at "
    hit = [line for line in log.splitlines() if line.startswith(marker)]
    require(hit == [marker + nested["cwd"] + "/" + COLLISION], "different legacy runtime refusal")
    require(result["exit"] == 2 and result["judge_passes"] == [] and not result["typed_capacity_phases"]
            and not result["unittest_ok"] and not result.get("artifacts"), "original produced different judge evidence")
    start = log.index(hit[0])
    return log[start:].replace(nested["cwd"], "<host>")


def verify_phase(directory, phase, record, candidate, historical, runner):
    result, log = inspect_run(directory, candidate["head"])
    require(record["exit"] == result["exit"], f"failed capture wrapper for {phase}")
    trace = [json.loads(line) for line in (directory / "trace.jsonl").read_text().splitlines()]
    if phase in AGGREGATE_PHASES:
        actual = aggregate_collision(log, trace, result)
        original = historical["actual_originals"][candidate["lane"]][runner]
        require(candidate["head"] == original["head"] and actual == original["diagnostic"], "different historical exit")
    elif phase in GOOD["installed"] + GOOD["cold"]:
        require(result["exit"] == 0, f"{phase} failed its actual Make entry")
        for key in RESULT_KEYS:
            require(result[key] == historical["results"][key], f"{phase} differs from historical {key}")
        require(typed_controls(directory, result["typed_capacity_phases"]) == historical["typed_controls"],
                f"{phase} differs from historical typed-capacity invocations")
    else:
        leaf = LIVE.get(phase)
        marker = "liveCompiledJudge" + phase.split("-")[-1] + "Control" if leaf else {
            "installed-missing-source": "restore the installed tools release path " + COLLISION,
            "source-collision": "runtime file collision at ",
            "empty-budget": "CI_COMPUTE_BUDGET_EXHAUSTED",
        }[phase]
        require(result["exit"] == 2 and not result["judge_passes"] and marker in log, f"wrong {phase} refusal")
        if phase == "empty-budget":
            require(re.search(r"Error 124\b", log), "nested make did not forward the original 124")
        if phase == "source-collision":
            require(COLLISION in log, "wrong collision path")

    installs = [row for row in trace if row["program"] == "python3"]
    require(bool(installs) == (phase in AGGREGATE_PHASES), f"unexpected aggregate installer access in {phase}")
    if phase not in AGGREGATE_PHASES:
        require(record["before"] == record["after"], f"aggregate cache or stamp changed in {phase}")
    old_fallback = phase == "rollback-retired"
    active = phase not in (*AGGREGATE_PHASES, "rollback-retired")
    new_scope = [row for row in trace if "which" in row["args"] and
                 any(arg.endswith("/Meta/compiled-judge-test") for arg in row["args"])]
    driver_exec = [row for row in trace if row["args"][:2] == ["exec", f"http:{DRIVER}"]]
    runtime_exec = [row for row in driver_exec if row["args"][2:5] == [f"http:{RUNTIME}", "--", RUNTIME]]
    require(len(new_scope) == int(active) and len(runtime_exec) == int(old_fallback)
            and len(driver_exec) == int(not active), f"wrong mise selection in {phase}")
    if active:
        require(any(row["config"] == "compiled-judge.toml" and "which" in row["args"] and
                    f"http:{DRIVER}" in row["args"] for row in trace), f"driver did not resolve its pin in {phase}")
    nested = [row for row in trace if row["program"] == "make"]
    if phase in ("installed-missing-source", "source-collision"):
        require(not nested, f"{phase} reached nested Lean")
    else:
        row, = nested
        targets = " ".join(historical["locked"]["originals"][candidate["edition"]]["out"].splitlines())
        require(row["args"] == ["-C", row["cwd"], "lean", "LEAN_TARGETS=" + targets]
                and (row["runtime"] == "1") == (active or old_fallback), f"wrong nested Make in {phase}")
    if phase in AGGREGATE_PHASES:
        pin = candidate["lock_sha256"]
        require(record["after"] == {"stamp": pin, "archives": {f"{pin}.tar.gz": pin}}, "wrong aggregate archive")
    elif phase in GOOD["cold"] + BAD["cold"]:
        require(record["after"] == {"stamp": None, "archives": {}}, f"aggregate state leaked into {phase}")


def verify_evidence(result, directory, *, candidate, historical, runner, mode):
    require((result["revision"], result["tree"], result["inputs"], result["runner"], result["mode"]) ==
            (candidate["head"], candidate["tree"], candidate["inputs"], runner, mode), "wrong host evidence binding")
    require(result["platform"] == RUNNERS[runner] and result["clean"] == {"before": "", "after": ""},
            "wrong runner platform or dirty host")
    require(result["historical"] == historical["receipts"], "wrong original evidence")
    require(result["release"]["selected_archive"] == candidate["release"]["files"][RUNNERS[runner]]["sha256"]
            and result["release"]["driver_version"] == "0.1.0-alpha.1.pr.112"
            and result["release"]["predecessor_version"] == ORIGINAL_RUNTIMES[candidate["inputs"][OLD_RUNTIME_PIN]]
            and result["installed_runtime_sha256"] == result["release"]["selected_binary"], "wrong runtime or driver")
    records = result["phases"]
    require(set(records) == set(GOOD[mode] + BAD[mode]), "missing or extra run phases")
    for phase, record in records.items():
        verify_phase(directory / phase, phase, record, candidate, historical, runner)
    if mode == "cold":
        require(result["cold"] == {"owned_before": [], "aggregate_before": {"stamp": None, "archives": {}}}
                and result["probe"]["initial"] == result["probe"]["warm"] == result["probe"]["recovered"]
                and result["preserved_local_files"], "cold activation or preservation evidence differs")
    else:
        probes = result["probe"]
        require(probes["original"] == probes["installed"] and probes["rollback-locked"] == probes["restored-locked"],
                "standalone changed installed source")


def qualify(root, out, candidate, historical, capture, runner, mode, scratch):
    root, out, scratch = root.resolve(), out.resolve(), scratch.resolve()
    require(root not in out.parents and root not in scratch.parents and out != root and scratch != root,
            "use separate evidence and scratch directories")
    machine = {"arm64": "aarch64", "aarch64": "aarch64"}.get(platform.machine())
    actual_platform = {"Darwin": "macos", "Linux": "linux"}.get(platform.system())
    require(f"{actual_platform}-{machine}" == RUNNERS[runner], "qualification requires an actual ARM runner")
    require(git(root, "rev-parse", "--show-toplevel") == str(root) and
            git(root, "rev-parse", "HEAD", "HEAD^{tree}").splitlines() == [candidate["head"], candidate["tree"]],
            "wrong checkout")
    start = git(root, "status", "--porcelain", "--untracked-files=all")
    require(not start and not os.path.lexists(root / "tools") and not os.path.lexists(root / CACHE),
            "start with a clean checkout and no aggregate or scoped tools inputs")
    inputs = {path: sha((root / path).read_bytes()) for path in candidate["inputs"]}
    require(inputs == candidate["inputs"] and (root / PROFILE).read_bytes() == profile_bytes(candidate["release"]),
            "host input hashes differ")
    require(sha((root / LOCK).read_bytes()) == candidate["lock_file_sha256"], "wrong original host lock")

    out.mkdir(parents=True)
    env = environment(root, scratch)
    owned, release = prepare_release_controls(root, out, candidate, runner, env, historical)
    cold = {"owned_before": [path for path in owned if os.path.lexists(root / path)],
            "aggregate_before": aggregate_state(root)}
    capture_path = scratch / "record-run.py"
    original_capture_path = 'env[\'PATH\'] = \'/opt/homebrew/bin:\' + env[\'PATH\']\n'
    require(capture.count(original_capture_path) == 1 and sha(capture.encode()) == historical["capture_sha256"],
            "historical capture utility changed")
    capture_path.write_text(capture.replace(original_capture_path, ""))
    records, probe = {}, {}

    def measure(name, extra=None):
        print(f"{mode}: {name}", flush=True)
        phase = out / name
        before = aggregate_state(root)
        trace = scratch / "trace.jsonl"
        trace.write_text("")
        child = subprocess.run([sys.executable, "-B", capture_path, root, phase],
                               env=env | {"COMPILED_JUDGE_TRACE": str(trace)} | (extra or {}))
        (phase / "trace.jsonl").write_bytes(trace.read_bytes())
        records[name] = {"exit": child.returncode, "before": before, "after": aggregate_state(root)}
        verify_phase(phase, name, records[name], candidate, historical, runner)

    pin = root / PROFILE
    lock = root / LOCK
    survivors = {}
    if mode == "installed":
        # The historical Make path installs the exact released Tools archive from the host lock.
        with temporary_bytes(pin):
            measure("original")
        probe["original"] = file_signature(root / PROBE)
        target_listing = subprocess.check_output(
            ["/bin/bash", root / "tools/scripts/compiled-judge-test.sh", "--print-lean-targets"],
            cwd=root, env=env)
        original = historical["locked"]["originals"][candidate["edition"]]
        require(target_listing.decode() == original["out"] and
                sha((root / "tools/scripts/compiled-judge-test.sh").read_bytes()) == original["script"],
                "ordinary archive driver script differs")
        measure("installed")
        probe["installed"] = file_signature(root / PROBE)
        with temporary_bytes(root / COLLISION):
            measure("installed-missing-source")
        with temporary_bytes(pin):
            measure("rollback-locked")
        probe["rollback-locked"] = file_signature(root / PROBE)
        measure("restored-locked")
        probe["restored-locked"] = file_signature(root / PROBE)
    else:
        user_paths = [root / "D5/compiled-judge-local.txt", root / "Reg/compiled-judge-local.txt"]
        for path in user_paths:
            require(not os.path.lexists(path), f"occupied local-file control {path}")
            path.write_text("user-owned content\n")
        try:
            survivors = {str(path.relative_to(root)): file_signature(path) for path in user_paths}
            measure("cold-locked")
            probe["initial"] = file_signature(root / PROBE)
            measure("warm-locked")
            probe["warm"] = file_signature(root / PROBE)
            with temporary_bytes(lock):
                measure("retired")
                with temporary_bytes(pin):
                    measure("rollback-retired")
                measure("restored-retired")
            with temporary_bytes(root / COLLISION, b"local source collision\n"):
                measure("source-collision")
                require((root / COLLISION).read_bytes() == b"local source collision\n", "runtime overwrote a collision")
            budget = scratch / "allowance"
            budget.write_text("0")
            measure("empty-budget", {"STRATALINT_CI_COMPUTE_BUDGET": str(budget)})
            require(budget.read_text() == "0", "runtime consumed an exhausted budget")
            for phase, relative in LIVE.items():
                path = root / relative
                marker = "liveCompiledJudge" + phase.split("-")[-1] + "Control"
                modified = path.read_bytes() + f"\n#check {marker}\n".encode()
                with temporary_bytes(path, modified):
                    measure(phase)
                    require(path.read_bytes() == modified, f"runtime overwrote {relative}")
            measure("recovered")
            probe["recovered"] = file_signature(root / PROBE)
            require(survivors == {str(path.relative_to(root)): file_signature(path) for path in user_paths},
                    "runtime changed user-owned local files")
        finally:
            for path in user_paths:
                path.unlink()
    selected = mise_resolution(root, env, PROFILE, RUNTIME)
    payload = {"revision": candidate["head"], "tree": candidate["tree"], "inputs": inputs, "runner": runner,
               "platform": RUNNERS[runner], "mode": mode, "historical": historical["receipts"],
               "release": release, "installed_runtime_sha256": sha(selected.read_bytes()), "clean": {
                   "before": start, "after": git(root, "status", "--porcelain", "--untracked-files=all")},
               "phases": records, "probe": probe, "cold": cold, "preserved_local_files": survivors}
    verify_evidence(payload, out, candidate=candidate, historical=historical, runner=runner, mode=mode)
    save(out / "result.json", payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("runner", choices=RUNNERS)
    parser.add_argument("mode", choices=MODES)
    args = parser.parse_args()
    from inputs import INPUTS

    qualify(args.host, args.output, INPUTS["candidate"], INPUTS["historical"], INPUTS["capture"],
            args.runner, args.mode, args.scratch)


if __name__ == "__main__":
    main()
