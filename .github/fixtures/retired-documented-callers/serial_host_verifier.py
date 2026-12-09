"""Qualify the issued serial command on a two-module projection of an exact host head."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import fcntl
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import time
import tomllib
from urllib.request import urlopen

from host_projection import (
    COMMAND, GUIDE, LOCK, MODES, NOTE, OLD_NOTE, OLD_SCRIPT, PROFILE, REGISTRY, ROLLBACK,
    RUNNERS, RUNTIME, TOOL, load, object_id, profile_bytes, require, save, sha,
)

STAMP = "tools/.release-sha256"
BUILD_LAUNCHER = "tools/scripts/worktree/lean-cache-run.sh"
INSTALLER = ".github/scripts/install-tools.py"
INSTALL_GUARD = "build/tools-releases/install.lock"
CACHE_STAMP = ".lake/.stratalint-lean-cache-stamp.json"
MODULES = ("D5/A.lean", "D5/B.lean")
OLEANS = tuple(".lake/build/lib/lean/" + path.removesuffix(".lean") + ".olean" for path in MODULES)
SOURCE = {
    "D5/A.lean": "def serialA : Nat := 1\n",
    "D5/B.lean": "def serialB : Nat := 2\n",
}
LAKEFILE = '''name = "trureturing"
version = "0.1.0"
defaultTargets = ["D5"]
[[lean_lib]]
name = "D5"
globs = ["D5.+"]
'''
LOCKED_INPUTS = (
    GUIDE, NOTE, PROFILE, REGISTRY, LOCK, "Makefile", INSTALLER, "lean-toolchain", "lake-manifest.json",
    "Reg/lakefile.toml", "Reg/lake-manifest.json", "Directory.Build.props",
    "Directory.Packages.props", "global.json", ".config/mise",
)
CONTROLLED = ("no-opt-in", "bad-budget", "no-such-tree", "partial", "stale", "stale-query-failed",
              "no-progress", "pass-bound", "timeout")
NATIVE = ("tiny-lake", "native-stale", "native-partial", "native-restored", "ensure-refusal")
CASES = set(CONTROLLED + NATIVE + ("profile-removed", "profile-restored"))
ARCH = {"linux-aarch64": ("Linux", "linux-arm64"), "macos-aarch64": ("Darwin", "macos-arm64")}

# Build simulations are confined to the final Lake executable. The selected runtime
# still invokes its real ensure-cache entry, cache guards, and Reg workspace owner.
# Native cases delegate every command to the pinned Lean toolchain.
LAKE_OBSERVER = r'''import json, os, sys
from pathlib import Path
from time import sleep

args = sys.argv[1:]
real = os.environ["SERIAL_REAL_LAKE"]
if args[:1] != ["build"]:
    os.execv(real, [real, *args])
if len(args) != 2:
    sys.exit("fixture permits only one named target or --no-build")
with open(os.environ["SERIAL_LAKE_TRACE"], "a") as stream:
    stream.write(json.dumps(["lake", *args]) + "\n")
case = os.environ.get("SERIAL_LAKE_CONTROL")
if not case:
    os.execv(real, [real, *args])
target = args[1]
if target == "--no-build":
    if case == "stale-query-failed":
        print("query diagnostic", file=sys.stderr)
        sys.exit(7)
    if case == "stale" and not Path(".fixture-repaired").exists():
        print("- +D5:A\n- +D5:B")
        sys.exit(3)
    if case == "no-progress":
        print("- stuck")
        sys.exit(2)
    if case == "pass-bound":
        print("- again")
        sys.exit(2)
elif case in ("partial", "no-progress"):
    sys.exit(7)
elif case == "timeout":
    sleep(20)
    Path(os.environ["SERIAL_TIMEOUT_COMPLETED"]).touch()
elif case == "stale" and target == "+D5:B":
    Path(".fixture-repaired").touch()
'''


def run(args, *, cwd, env=None, timeout=300, check=True):
    result = subprocess.run(args, cwd=cwd, env=env, timeout=timeout, capture_output=True)
    if check and result.returncode != 0:
        raise RuntimeError(f"{args!r} exited {result.returncode}\n"
                           f"{result.stdout[-6000:].decode(errors='replace')}\n"
                           f"{result.stderr[-6000:].decode(errors='replace')}")
    return result


def run_fixture_command(body, cwd, env):
    with subprocess.Popen(["/bin/bash", "-c", body], cwd=cwd, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True) as child:
        try:
            stdout, stderr = child.communicate(timeout=2100)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            raise
        return subprocess.CompletedProcess(child.args, child.returncode, stdout, stderr)


def git(root, *args):
    return run(["git", "-c", "core.fsmonitor=false", "-C", root, *args], cwd=root).stdout


def put(path, value, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(value.encode() if isinstance(value, str) else value)
    path.chmod(mode)


def files(root, paths):
    return {path: sha((root / path).read_bytes()) for path in paths}


def source_environment(root, scratch):
    env = {
        key: value for key, value in os.environ.items()
        if not key.startswith(("MISE_", "STRATALINT_", "TRURETURING_", "LEAN_", "LAKE_", "GIT_CONFIG_"))
        and key not in ("FULL_BUILD", "MAKEFLAGS", "MAKELEVEL", "MAKEOVERRIDES", "MFLAGS", "GIT_DIR",
                        "GIT_WORK_TREE", "GIT_INDEX_FILE", "ELAN_TOOLCHAIN")
    }
    return env | {
        "MISE_DATA_DIR": str(scratch / "mise-data"),
        "MISE_CACHE_DIR": str(scratch / "mise-cache"),
        "MISE_STATE_DIR": str(scratch / "mise-state"),
        "MISE_CONFIG_DIR": str(scratch / "mise-config"),
        "MISE_GLOBAL_CONFIG_FILE": str(scratch / "global.toml"),
        "MISE_SYSTEM_CONFIG_FILE": str(scratch / "system.toml"),
        "MISE_TRUSTED_CONFIG_PATHS": str(root),
        "MISE_CEILING_PATHS": str(root.parent),
        "MISE_YES": "1",
        "STRATALINT_ACCEPT_COLD_BUILD": "1",
        "STRATALINT_CACHE_WRITES": "false",
        "PYTHONDONTWRITEBYTECODE": "1",
        "GIT_TERMINAL_PROMPT": "0",
        "LC_ALL": "C",
        "worktree": str(root),
    }


def download(url, expected):
    with urlopen(url, timeout=120) as stream:
        raw = stream.read()
    require(sha(raw) == expected, f"release bytes differ at {url}")
    return raw


def member(raw, name):
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as package:
        info = package.getmember(name)
        require(info.isfile(), f"expected a regular release member {name}")
        return package.extractfile(info).read(), stat.S_IMODE(info.mode)


def command_from_note(text):
    command, = re.findall(r'(?m)^    test -f "\$worktree/Meta/serial-lean/mise\.toml" &&\n'
                          r'(?:^    [^\n]+\\\n)+^    [^\n]+ serial-build$', text)
    rollback, = re.findall(r'(?m)^    FULL_BUILD=1 bash "\$worktree/tools/scripts/agent/serial-lean.sh" "\$worktree"$', text)
    require((command, rollback) == (COMMAND, ROLLBACK), "implementation note command differs from its projection")
    return command, rollback


def mise_scope(root, profile, env):
    config = root / profile
    return ["mise", "-C", str(config.parent)], env | {
        "MISE_OVERRIDE_CONFIG_FILENAMES": config.name,
        "MISE_CEILING_PATHS": str(config.parent.parent),
        "MISE_ACTIVATE_AGGRESSIVE": "1",
    }


def mise_program(root, profile, tool, program, env, *, install=True):
    args, scoped = mise_scope(root, profile, env)
    if install:
        run([*args, "install", tool], cwd=root, env=scoped)
    selected = run([*args, "which", program, "--tool", tool], cwd=root, env=scoped)
    path = Path(selected.stdout.decode().strip()).resolve(strict=True)
    require(Path(env["MISE_DATA_DIR"]).resolve() in path.parents, f"unbound mise executable {path}")
    return path


def prepare_projection(host, root, candidate):
    require(git(host, "rev-parse", "HEAD").decode().strip() == candidate["head"], "wrong hosted head")
    require(git(host, "rev-parse", "HEAD^{tree}").decode().strip() == candidate["tree"], "wrong hosted tree")
    projected = files(host, candidate["inputs"])
    require(projected == candidate["inputs"], "host source bytes differ from the candidate")
    require(sha((host / LOCK).read_bytes()) == candidate["lock_sha256"]
            and load(host / LOCK) == candidate["pin"], "original Tools lock differs")
    require((host / "lean-toolchain").read_text().strip() == candidate["toolchain"], "wrong toolchain")
    require((host / PROFILE).read_bytes() == profile_bytes(candidate["release"]), "dedicated profile differs")
    require(f"]({NOTE})" in (host / GUIDE).read_text(), "canonical guide does not select the projected note")

    # Copy regular tracked inputs from the exact checked out Git HEAD.
    protected = candidate["protected_inputs"]
    paths = sorted(set(LOCKED_INPUTS) | set(protected))
    entries = git(host, "ls-tree", "-rz", "HEAD", "--", *paths).split(b"\0")
    hashes = {}
    for entry in filter(None, entries):
        record, name = entry.decode().split("\t", 1)
        mode, kind, oid = record.split(" ")
        require(kind == "blob" and mode in ("100644", "100755"), f"unexpected fixture input {name}")
        raw = (host / name).read_bytes()
        require(object_id(raw) == oid, f"host checkout differs at {name}")
        put(root / name, raw, stat.S_IMODE(int(mode, 8)))
        hashes[name] = sha(raw)
    require(set(paths) - {".config/mise"} <= set(hashes), "source projection is missing a locked input")
    require(all(hashes[path] == digest for path, digest in protected.items()), "protected host input differs")
    put(root / "lakefile.toml", LAKEFILE)
    put(root / ".gitignore", "/.lake/\n/build/\n/tools/\n/.fixture-repaired\n")
    for path, text in SOURCE.items():
        put(root / path, text)
    git(root, "init", "-q", "-b", "serial-fixture")
    git(root, "add", "--", ".")
    git(root, "-c", "user.name=Serial lean fixture", "-c", "user.email=fixture@localhost",
        "-c", "commit.gpgSign=false", "commit", "-qm", "Use two bounded targets and the selected host inputs")
    require(git(root, "ls-tree", "-r", "--name-only", "HEAD", "--", "D5").decode().splitlines() == list(MODULES),
            "fixture D5 source scope differs")
    return hashes


def prepare_locked_sources(root, env):
    root_packages = load(root / "lake-manifest.json")["packages"]
    interface, = [row for row in load(root / "Reg/lake-manifest.json")["packages"]
                  if row["name"] == "leanInspectorInterface"]
    packages = {row["name"]: row for row in [*root_packages, interface] if row["type"] == "git"}

    def checkout(entry):
        name, source, revision = (entry[key] for key in ("name", "url", "rev"))
        require(re.fullmatch(r"[A-Za-z0-9_]+", name) and re.fullmatch(r"[0-9a-f]{40}", revision)
                and re.fullmatch(r"https://github\.com/[-A-Za-z0-9_]+/[-A-Za-z0-9_.]+", source),
                f"invalid source dependency {name}")
        path = root / ".lake/packages" / name
        path.mkdir(parents=True)
        run(["git", "init", "-q"], cwd=path, env=env)
        run(["git", "remote", "add", "origin", source], cwd=path, env=env)
        run(["git", "config", "remote.origin.promisor", "true"], cwd=path, env=env)
        run(["git", "config", "remote.origin.partialclonefilter", "blob:none"], cwd=path, env=env)
        run(["git", "fetch", "-q", "--no-tags", "--depth=1", "--filter=blob:none", "origin", revision],
            cwd=path, env=env)
        # The real inventory reads source bytes in these directories. Other
        # pinned Git packages need only their real revision and Lake configuration.
        selection = ["reg-interface", "tools/lean-inspector-interface"] if name == interface["name"] else []
        run(["git", "sparse-checkout", "set", "--cone", *selection], cwd=path, env=env)
        run(["git", "checkout", "-q", "--detach", revision], cwd=path, env=env)
        require(git(path, "rev-parse", "HEAD").decode().strip() == revision
                and not git(path, "status", "--porcelain"), f"wrong locked dependency {name}")
        return name, revision

    with ThreadPoolExecutor(max_workers=4) as pool:
        revisions = dict(pool.map(checkout, packages.values()))
    stamp = {"schema": "stratalint-lean-cache-v2", "mathlib_revision": revisions["mathlib"],
             "os": platform.system().lower(), "arch": "arm64"}
    put(root / CACHE_STAMP, json.dumps(stamp) + "\n")
    (root / ".lake/build").mkdir()
    return revisions


def original_archive(candidate, scratch):
    pin = candidate["pin"]
    name = "trureturing-tools.tar.gz"
    url = f"https://github.com/the-omega-institute/trureturing-tools/releases/download/{pin['version']}/{name}"
    raw = download(url, pin["sha256"])
    note, _ = member(raw, OLD_NOTE)
    script, mode = member(raw, OLD_SCRIPT)
    require(sha(note) == candidate["guide_sha256"] and sha(script) == candidate["script_sha256"] and mode & 0o111,
            "the original archived script or brief differs")
    path = scratch / name
    put(path, raw)
    return path


@contextmanager
def removed(path):
    backup = path.with_name(path.name + ".fixture-saved")
    path.rename(backup)
    try:
        yield
    finally:
        backup.rename(path)


def aggregate(root):
    lock = root / LOCK
    stamp = root / STAMP
    archive_dir = root / INSTALL_GUARD
    return {
        "lock": sha(lock.read_bytes()) if lock.is_file() else None,
        "stamp": stamp.read_text().strip() if stamp.is_file() else None,
        "archives": {p.name: sha(p.read_bytes()) for p in sorted(archive_dir.parent.glob("*.tar.gz"))},
    }


def observable(stdout, root):
    return "".join(line.replace(str(root), "<tree>") + "\n" for line in stdout.splitlines()
                   if line.startswith(("SERIAL_LEAN ", "SERIAL_LEAN_FAILED ")))


def verify_phase(name, phase, historical):
    status, summary, calls = phase["exit"], phase["serial"], phase["calls"]
    if name in CONTROLLED or name == "no-runner":
        old = historical[name]
        require((status, summary) == (old["exit"], old["stdout"]), f"{name} changed serial output or exit")
        expected = old["calls"][1:] if old["calls"] and old["calls"][0] == "ensure" else old["calls"]
        require(calls == expected,
                f"{name} changed ordered Lake calls: {calls[:8]}")
        if name == "stale-query-failed":
            require(old["stderr"].strip() in phase["stderr"], "stale query lost its original diagnostic")
    elif name in ("tiny-lake", "original", "rollback-locked", "profile-restored"):
        require(status == 0 and summary ==
                "SERIAL_LEAN status=complete built=2 failed=0 missing=2 stale_built=0 tree=<tree>\n",
                f"{name} did not build both committed modules")
        require(calls == ["lake build D5/A.lean", "lake build D5/B.lean", "lake build --no-build"],
                f"{name} changed native Lake order: {calls}")
    elif name == "profile-removed":
        require(status == 1 and summary == "" and not calls, "missing profile reached another runtime")
    elif name == "ensure-refusal":
        require(status == 2 and "reason=ensure-failed" in summary and not calls, "busy guard did not refuse")
    elif name == "native-stale":
        require(status == 0 and "built=0 failed=0 missing=0 stale_built=" in summary
                and calls[0] == calls[-1] == "lake build --no-build" and len(calls) >= 3,
                "Lake did not report and repair native stale artifacts")
    elif name == "native-partial":
        require(status == 1 and "module=D5/B.lean" in summary
                and "stale-targets-made-no-progress" in summary and "status=partial" in summary,
                "invalid Lean source did not produce native partial output")
    elif name == "native-restored":
        require(status == 0 and "status=complete" in summary and "failed=0" in summary,
                "native build did not recover")
    else:
        raise ValueError(f"unrecognized verification phase {name}")


def verify_evidence(path, candidate, historical, runner, mode):
    directory = Path(path)
    if directory.is_file():
        directory = directory.parent
    result = load(directory / "result.json")
    expected = CASES | ({"original", "rollback-locked", "no-runner"} if mode == "installed" else set())
    require((result["lane"], result["head"], result["tree"], result["runner"], result["mode"]) ==
            (candidate["lane"], candidate["head"], candidate["tree"], runner, mode), "wrong host qualification subject")
    require(result["toolchain"] == candidate["toolchain"] and result["tracked"] == list(MODULES),
            "unexpected bounded fixture")
    require(result["lock_sha256"] == candidate["lock_sha256"]
            and all(result["source_inputs"].get(path) == digest for path, digest in
                    (candidate["inputs"] | candidate["protected_inputs"]).items()),
            "wrong projected host inputs")
    source_note = directory / "implementation-brief.md"
    require(sha(source_note.read_bytes()) == candidate["inputs"][NOTE], "recorded implementation brief differs")
    command_from_note(source_note.read_text())
    release = candidate["release"]["files"][RUNNERS[runner]]
    require(result["runtime"] == {"source": candidate["release"]["source"], "archive": release["sha256"],
                                  "executable": release["launcher"]}, "wrong released runtime executable")
    require(set(result["phases"]) == expected, "incomplete set of serial controls")
    desired_lock = None if mode == "retired" else candidate["lock_sha256"]
    desired_stamp = candidate["pin"]["sha256"] if mode == "installed" else None
    for name, metadata in result["phases"].items():
        phase = directory / name
        require(metadata["files"] == files(phase, ("stdout", "stderr", "lake.jsonl", "guard.jsonl")),
                f"recorded phase inputs differ for {name}")
        stdout = (phase / "stdout").read_text()
        rows = [json.loads(row) for row in (phase / "lake.jsonl").read_text().splitlines()]
        require(all(len(row) == 3 and row[:2] == ["lake", "build"] for row in rows),
                f"Lake invocation exceeded fixture scope in {name}")
        observed = metadata | {"serial": observable(stdout, result["root"]),
                               "stderr": (phase / "stderr").read_text(),
                               "calls": [" ".join(row) for row in rows]}
        verify_phase(name, observed, historical)
        if name in ("no-opt-in", "bad-budget", "no-such-tree", "profile-removed"):
            require((phase / "guard.jsonl").stat().st_size == 0, f"{name} reached cache admission")
        if name == "timeout":
            require(not (phase / "timeout-completed").exists(), "the timed Lake leaf ran to completion")
        before, after = (metadata[key] for key in ("aggregate_before", "aggregate_after"))
        require(before == after and before["lock"] == desired_lock and before["stamp"] == desired_stamp,
                f"{name} changed Tools state")
        require(mode == "installed" or not before["archives"], f"{name} installed the aggregate archive")
        if name in ("tiny-lake", "profile-restored", "native-restored", "original", "rollback-locked"):
            require(set(metadata["oleans"]) == set(OLEANS)
                    and all(re.fullmatch(r"[0-9a-f]{64}", x) for x in metadata["oleans"].values()),
                    f"{name} lacks native OLean artifacts")
        if name in ("tiny-lake", "native-stale", "native-restored", "original", "rollback-locked"):
            guard = [json.loads(row) for row in (phase / "guard.jsonl").read_text().splitlines()]
            require(any(row.get("phase") == "cache-ensure" and row.get("boundary") == "finish"
                        and row.get("raw_exit") == 0 for row in guard), f"{name} did not exercise real cache ensure")
            require(any(row.get("phase") == "cache-reader" and row.get("boundary") == "finish"
                        and row.get("raw_exit") == 0 for row in guard), f"{name} did not exercise guarded Lake")
    fresh = result["phases"]["tiny-lake"]["oleans"]
    changed = result["phases"]["native-stale"]["oleans"]
    recovered = result["phases"]["native-restored"]["oleans"]
    require(changed[OLEANS[0]] == fresh[OLEANS[0]] and changed[OLEANS[1]] != fresh[OLEANS[1]]
            and recovered == fresh, "native artifacts did not track source change and restoration")
    require(result["unchanged_originals"] and result["source_before"] == result["source_after"],
            "host projection or local source state changed")
    return result


def project_state(root):
    paths = git(root, "ls-tree", "-rz", "--name-only", "HEAD").decode().strip("\0").split("\0")
    return files(root, [*paths, "local fixture notes.txt"])


def reset_artifacts(root):
    build = root / ".lake/build"
    if build.exists():
        shutil.rmtree(build)
    build.mkdir()
    (root / ".fixture-repaired").unlink(missing_ok=True)


def phase_cases(root, out, cwd, env, command, rollback, mode, historical):
    phases = {}

    def measure(name, *, use_old=False, control=None, budget=None, no_opt_in=False, bad_target=False):
        directory = out / name
        directory.mkdir()
        for log in ("lake.jsonl", "guard.jsonl"):
            (directory / log).touch()
        body = rollback if use_old else command
        if no_opt_in:
            require(body.count("FULL_BUILD=1 ") == 1, "opt-in marker differs in the implemented brief")
            body = body.replace("FULL_BUILD=1 ", "", 1)
        if bad_target:
            before = '--host-root "$worktree"'
            require(body.count(before) == 1, "worktree marker differs in the implemented brief")
            body = body.replace(before, '--host-root "$worktree/absent"')
        if budget is not None:
            require(re.fullmatch(r"[0-9]+|invalid", budget), "unexpected fixture budget")
            body += " " + budget
        activated = env | {
            "SERIAL_LAKE_TRACE": str(directory / "lake.jsonl"),
            "STRATALINT_INSPECTOR_PHASES": str(directory / "guard.jsonl"),
            "SERIAL_TIMEOUT_COMPLETED": str(directory / "timeout-completed"),
        }
        if control:
            activated["SERIAL_LAKE_CONTROL"] = control
        before = aggregate(root)
        # The verifier owns the two-module tree. The calling shell starts in an
        # unrelated directory and uses the absolute root from the actual note.
        start = time.monotonic()
        observed = run_fixture_command(body, cwd, activated)
        elapsed = time.monotonic() - start
        put(directory / "stdout", observed.stdout)
        put(directory / "stderr", observed.stderr)
        paths = [path for path in OLEANS if (root / path).is_file()]
        meta = {"exit": observed.returncode, "seconds": round(elapsed, 3),
                "aggregate_before": before, "aggregate_after": aggregate(root), "oleans": files(root, paths),
                "files": files(directory, ("stdout", "stderr", "lake.jsonl", "guard.jsonl"))}
        phases[name] = meta
        stdout, stderr = (raw.decode(errors="replace") for raw in (observed.stdout, observed.stderr))
        calls = [" ".join(json.loads(row)) for row in (directory / "lake.jsonl").read_text().splitlines()]
        print(f"{mode}/{name}: {observed.returncode} | {observable(stdout, root).strip()} | {elapsed:.2f} s",
              flush=True)
        try:
            verify_phase(name, meta | {"serial": observable(stdout, root), "stderr": stderr, "calls": calls}, historical)
        except ValueError as error:
            raise ValueError(f"{error}\n{stdout[-4500:]}\n{stderr[-4500:]}") from error
        if name == "timeout":
            require(not (directory / "timeout-completed").exists(),
                    "the per-target budget did not interrupt the controlled long target")

    if mode == "installed":
        # Measure the locked historical route independently with the profile absent.
        with removed(root / PROFILE):
            reset_artifacts(root)
            measure("original", use_old=True)

    reset_artifacts(root)
    measure("tiny-lake")
    put(root / MODULES[1], "def serialB : Nat := 3\n")
    measure("native-stale")
    put(root / MODULES[1], "def serialB : Nat := unknownSerialIdentifier\n")
    (root / OLEANS[1]).unlink()
    try:
        measure("native-partial")
    finally:
        put(root / MODULES[1], SOURCE[MODULES[1]])
    measure("native-restored")

    measure("no-opt-in", no_opt_in=True)
    measure("bad-budget", budget="invalid")
    measure("no-such-tree", bad_target=True)
    guard = root / INSTALL_GUARD
    guard.parent.mkdir(parents=True, exist_ok=True)
    with guard.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        measure("ensure-refusal")
    if mode == "installed":
        with removed(root / BUILD_LAUNCHER):
            measure("no-runner")

    # Keep the authentic output of Lake separate from deliberately imposed
    # command outcomes at the Lake leaf.
    for case in ("stale", "stale-query-failed", "no-progress", "pass-bound"):
        measure(case, control=case)
    (root / OLEANS[1]).unlink()
    measure("partial", control="partial")
    measure("timeout", control="timeout", budget="8")

    reset_artifacts(root)
    with removed(root / PROFILE):
        measure("profile-removed")
        if mode == "installed":
            measure("rollback-locked", use_old=True)
    reset_artifacts(root)
    measure("profile-restored")
    return phases


def qualify(host, out, scratch, runner, mode, candidate, historical):
    architecture = RUNNERS[runner]
    system, platform_key = ARCH[architecture]
    require(platform.system() == system and platform.machine() in ("arm64", "aarch64"),
            "qualification requires the named native ARM platform")
    host, out, scratch = (path.resolve() for path in (host, out, scratch))
    out.mkdir(parents=True)
    scratch.mkdir(parents=True)
    root = scratch / "host with spaces"
    root.mkdir()
    outside = scratch / "unrelated caller"
    outside.mkdir()
    before = prepare_projection(host, root, candidate)
    put(root / "local fixture notes.txt", "local source, owned by the caller\n")
    env = source_environment(root, scratch)
    active_lock = root / LOCK
    if mode == "retired":
        git(root, "rm", "-q", "--", str(active_lock.relative_to(root)))
        git(root, "-c", "user.name=Serial lean fixture", "-c", "user.email=fixture@localhost",
            "-c", "commit.gpgSign=false", "commit", "-qm", "Retire the aggregate lock in the fixture")
    dependencies = prepare_locked_sources(root, env)
    command, rollback = command_from_note((root / NOTE).read_text())
    put(out / "implementation-brief.md", (root / NOTE).read_bytes())
    config = tomllib.loads((root / PROFILE).read_text())["tools"][TOOL]
    entry = config["platforms"][platform_key]
    release = candidate["release"]["files"][architecture]
    require((config["version"], entry["url"], entry["checksum"]) ==
            (candidate["release"]["version"], release["url"], "sha256:" + release["sha256"]),
            "selected platform archive differs from the dedicated profile")
    package = download(entry["url"], release["sha256"])
    file, mode_bits = member(package, RUNTIME)
    require(mode_bits & 0o111 and sha(file) == release["launcher"], "wrong original issued executable")
    managed, _ = member(package, "managed/StrataLint.Lean.dll")
    selected = {"source": candidate["release"]["source"], "archive": release["sha256"], "executable": sha(file)}

    # Both authentic old launches use the locked host Makefile, the released
    # Tools script and the real released managed cache guard.
    if mode == "installed":
        archive = original_archive(candidate, scratch)
        run([sys.executable, "-I", "-B", root / INSTALLER, "--archive", archive], cwd=root, env=env, timeout=360)
        require(sha((root / OLD_SCRIPT).read_bytes()) == candidate["script_sha256"], "installed script differs")
        # Resolve the Reg manifest reader consumed by the authentic cache
        # wrapper. The Make child resolves the same pin independently.
        interface = ".config/mise/conf.d/reg-interface.toml"
        env |= {
            "TRURETURING_REG_MANIFEST": str(mise_program(root, interface, "http:trureturing-interface-inventory",
                                                       "trureturing-reg-manifest", env)),
            "TRURETURING_INTERFACE_INVENTORY": str(mise_program(root, interface, "http:trureturing-interface-inventory",
                                                               "trureturing-interface-inventory", env, install=False)),
        }
    shell_lake = shutil.which("lake", path=env["PATH"])
    timeouts = ("timeout", "gtimeout") if system == "Darwin" else ("timeout",)
    require(shell_lake is not None and all(shutil.which(tool, path=env["PATH"]) for tool in timeouts),
            "the hosted fixture requires real Lake and the platform's GNU timeout entry")
    probe = run([shell_lake, "--version"], cwd=root, env=env)
    require("Lean version 4.35.0" in probe.stdout.decode(), "fixture Lake toolchain differs")
    shim = scratch / "bin/lake"
    put(shim, "#!" + sys.executable + "\n" + LAKE_OBSERVER, 0o755)
    env |= {"PATH": str(shim.parent) + os.pathsep + env["PATH"], "SERIAL_REAL_LAKE": shell_lake}
    before_build = project_state(root)
    phases = phase_cases(root, out, outside, env, command, rollback, mode, historical)
    after_build = project_state(root)
    executable = mise_program(root, PROFILE, TOOL, RUNTIME, env, install=False)
    require(sha(executable.read_bytes()) == selected["executable"], "mise did not install the original issued executable")
    dll = executable.parent / "managed/StrataLint.Lean.dll"
    require(sha(managed) == sha(dll.read_bytes()), "packed cache provider differs")
    result = {
        "lane": candidate["lane"], "head": candidate["head"], "tree": candidate["tree"],
        "runner": runner, "mode": mode, "toolchain": candidate["toolchain"], "root": str(root),
        "tracked": list(MODULES), "fixture_head": git(root, "rev-parse", "HEAD").decode().strip(),
        "lock_sha256": candidate["lock_sha256"], "source_inputs": before, "dependency_heads": dependencies,
        "runtime": selected, "cache_provider_sha256": sha(managed), "phases": phases,
        "source_before": before_build, "source_after": after_build,
        "unchanged_originals": files(host, before) == before,
    }
    save(out / "result.json", result)
    return verify_evidence(out, candidate, historical, runner, mode)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("runner", choices=RUNNERS)
    parser.add_argument("mode", choices=MODES)
    args = parser.parse_args()
    inputs = load(Path(__file__).with_name("inputs.json"))
    qualify(args.host, args.output, args.scratch, args.runner, args.mode, inputs["candidate"], inputs["historical"])


if __name__ == "__main__":
    main()
