"""Exercise the selected startup commands from the immutable generation workflow."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import tomllib

from common import (COMPLETE, HISTORICAL, INSTALL, INSTALLER, KEYS, LEGACY, LOCK, NARROW, PIN, PREP, PREPARE,
                    REG, REPO, WORKFLOW, WRAPPER, digest, entries, git, guard, read, require, script, seal, sha, show, step)

try:
    from report_replay import actions_outputs
except ModuleNotFoundError:
    from replay import actions_outputs


@dataclass(frozen=True)
class Case:
    name: str
    source: str
    workflow: str
    mode: str
    result: str


CASES = (
    Case("production-pinned", "observed_source", "observed_workflow", "compiler", "legacy"),
    Case("original-current", "original", "original", "report", "legacy"),
    Case("historical-before", "historical", "original", "compiler", "legacy"),
    Case("historical-after", "historical", "head", "report", "legacy"),
    Case("historical-assembly", "historical", "head", "assembly", "skip-preparation"),
    Case("current-before", "base", "base", "compiler", "legacy"),
    Case("current-after", "head", "head", "compiler", "component"),
    Case("retired-before-report", "retired", "base", "report", "old-fails"),
    Case("retired-original-current", "retired", "retired", "report", "old-fails"),
    Case("legacy-absent-control", "retired", "original", "compiler", "old-fails"),
    Case("retired-before-compiler", "retired", "base", "compiler", "old-fails"),
    Case("retired-before-assembly", "retired", "base", "assembly", "old-assembly"),
    Case("retired-compiler", "retired", "head", "compiler", "component"),
    Case("retired-report", "retired_head", "retired_head", "report", "component"),
    Case("retired-assembly", "retired", "head", "assembly", "skip-preparation"),
    Case("workflow-rollback", "retired", "rollback", "report", "old-fails"),
    Case("workflow-reapplied", "retired", "reapplied", "report", "component"),
    Case("pin-withdrawn-current", "withdrawn", "withdrawn", "report", "missing-pin"),
    Case("pin-withdrawn-pinned", "withdrawn", "head", "compiler", "missing-pin"),
    Case("prior-release", "previous_release", "previous_release", "report", "restore-unavailable"),
    Case("pin-reapplied", "retired_restored", "retired_restored", "report", "component"),
)
RUNNER = {"darwin": "macos", "linux": "linux"}


def identity_env(root, scratch, config, source, workflow):
    return os.environ | {
        "GITHUB_WORKSPACE": str(root), "GITHUB_REPOSITORY": REPO, "WORKFLOW_SHA": workflow, "COMPILER_SOURCE": source,
        "RUNNER_TEMP": str(scratch), "TMPDIR": str(scratch), "GITHUB_OUTPUT": str(scratch / "outputs"),
        "GITHUB_ENV": str(scratch / "env"), "TRURETURING_REG_CONFIG_DIR": str(config),
        "TRACE_FILE": str(scratch / "prepare"), "MISE_TRUSTED_CONFIG_PATHS": os.pathsep.join((str(root), str(config))),
        "MISE_ACTIVATE_AGGRESSIVE": "1", "MISE_OVERRIDE_CONFIG_FILENAMES": "mise.toml", "MISE_CEILING_PATHS": str(root),
        "GITHUB_RUN_ID": os.environ.get("GITHUB_RUN_ID", "41430"),
        "GITHUB_RUN_ATTEMPT": os.environ.get("GITHUB_RUN_ATTEMPT", "1"),
    }


def project(repo, revision, root, snapshot):
    root.mkdir()
    for path, blob in snapshot.items():
        if path == WORKFLOW:
            continue
        data = show(repo, revision, path)
        target = root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        require(git(repo, "hash-object", "--stdin", input=data).decode().strip() == blob, f"Source blob changed for {path}")
    git(root, "init", "--quiet")
    (root / ".git/objects/info/alternates").write_text(str(repo / "objects") + "\n")
    git(root, "update-ref", "--no-deref", "HEAD", revision)
    require(git(root, "rev-parse", "HEAD").decode().strip() == revision, "Projection lost its source identity")


def run(args, root, env, log=None):
    result = subprocess.run(args, cwd=root, env=env, capture_output=True, text=True)
    if log:
        log.write_text(result.stdout + result.stderr)
    return result


def command(text, root, env, log=None):
    return run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", text], root, env, log)


def cache_tool(root, env, checksums):
    tool = "http:trureturing-dependency-cache"
    config = root / PIN
    profile = tomllib.loads(config.read_text())["tools"][tool]
    version = profile["version"]
    run_env = env | {"MISE_CEILING_PATHS": str(config.parent.parent)}
    have = run(["mise", "-C", config.parent, "install", "http:chrono-cache", tool], root, run_env)
    require(have.returncode == 0, have.stderr)
    native = run(["mise", "-C", config.parent, "which", profile["bin"], "--tool", f"{tool}@{version}"], root, run_env)
    require(native.returncode == 0, native.stderr)
    checksum = "sha256:" + digest(Path(native.stdout.strip()))
    require(checksum == checksums[f"{RUNNER[sys.platform]}-arm64"], "Selected executable differs from the source release")
    return checksum


def archive(record, pool, search):
    checksum = record["pin"]["sha256"]
    name = checksum + ".tar.gz"
    target = pool / name
    if not target.exists():
        existing = next((p / name for p in search if (p / name).is_file()), None)
        if existing:
            shutil.copyfile(existing, target)
        else:
            url = record["asset"]
            subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--output", target, url], check=True)
    require(digest(target) == checksum, f"Tools archive digest differs for {target.name}")
    return target


def seed(args, plan):
    root = args.output / "cache-source"
    revision = plan["revisions"]["retired_head"]
    project(args.repository, revision, root, plan["snapshots"]["retired_head"])
    env = identity_env(root, args.output, root / REG, revision, revision) | {"HISTORICAL_SOURCE": "false"}
    cache_tool(root, env, plan["release"]["checksums"])
    keys = command(script(show(args.repository, revision, WORKFLOW).decode(), KEYS), root, env)
    require(keys.returncode == 0, keys.stderr)
    values = actions_outputs((args.output / "outputs").read_text())
    require(values["dependency_archive_path"] == ".lake/packages", "Unexpected source archive path")
    matched = values["dependency_key"]
    package = root / values["dependency_archive_path"]
    package.mkdir(parents=True)
    seal(package / ".stratalint-actions-inputs.json", {"inputs_sha256": "fa" * 32})
    (package / "payload").write_text("41430 dependency cache round trip\n")
    seal(args.output / "cache-keys.json", {"key": matched, "prefix": values["dependency_restore_prefix"]})
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"key={matched}\narchive={package}", file=output)


def traced_prepare(root, scratch, env):
    bindir = scratch / "prepare-bin"
    bindir.mkdir()
    for name, body in {
        "lake": 'test "$*" = "-d Reg env true"\nprintf "%s\\n" "lake $*" >> "$TRACE_FILE"\n',
        "make": ('test "$*" = "lean-cache-ensure FULL_BUILD=1"\nprintf "%s\\n" "make $*" >> "$TRACE_FILE"\n'
                 """printf 'LEAN_CACHE {"mathlib_missing_olean_files":0,"mathlib_olean_state":"warm"}\\n'\n"""),
    }.items():
        exe = bindir / name
        exe.write_text("#!/usr/bin/env bash\nset -eu\n" + body)
        exe.chmod(0o755)
    return env | {"PATH": str(bindir) + os.pathsep + env["PATH"]}


def cases(args, plan, scratch, actual):
    pool = scratch / "archives"
    pool.mkdir()
    archives = {key: archive(value, pool, args.archives) for key, value in
                (("current", plan["original"]["current_archive"]), ("historical", plan["original"]["historical_archive"]))}
    revisions = plan["revisions"] | {"observed_workflow": plan["original"]["workflow"]}
    results = {}
    for case in CASES:
        case_dir = scratch / case.name
        case_dir.mkdir()
        results[case.name] = exercise(args, plan, case, revisions, archives, case_dir, actual)
    return results


def exercise(args, plan, case, revisions, archives, scratch, actual):
    repo, root = args.repository, scratch / "source"
    source, workflow = revisions[case.source], revisions[case.workflow]
    snapshot = plan["snapshots"][case.source]
    project(repo, source, root, snapshot)
    candidate = show(repo, workflow, WORKFLOW).decode()
    config = scratch / "owner"
    for path in (REG, ".config/mise/conf.d/reg-workspace.toml"):
        if path in entries(repo, workflow, path):
            config.mkdir(exist_ok=True)
            (config / Path(path).name).write_bytes(show(repo, workflow, path))
    env = identity_env(root, scratch, config, source, workflow)
    pinned = PIN in snapshot
    locked = LOCK in snapshot
    condition = guard(candidate)
    assemble = case.mode == "assembly"
    enabled = condition is None or locked or (condition == NARROW and case.mode in ("report", "assembly"))
    if case.name == "legacy-absent-control":
        enabled = False
    legacy = root / LEGACY
    require(not legacy.exists(), "Retired or pre-install source unexpectedly has the legacy dependency reader")
    if locked:
        metadata = read(root / LOCK)
        archive_path = archives["historical" if case.source == "historical" else "current"]
        require(archive_path.name == metadata["sha256"] + ".tar.gz", f"Archive does not belong to {source}")
        local = root / "build/tools-releases"
        local.mkdir(parents=True)
        shutil.copyfile(archive_path, local / archive_path.name)
    if enabled:
        install_env = env
        if source != workflow and not args.hosted:
            # The local proposal has no raw URL. The published reference serves the same Git blob.
            published = plan["original"]["workflow"]
            require(source != published and show(repo, workflow, WRAPPER) == show(repo, published, WRAPPER),
                    "The published local replay wrapper differs from the tested revision")
            install_env = env | {"WORKFLOW_SHA": published}
        installation = command(script(candidate, INSTALL), root, install_env, args.output / (case.name + "-install.log"))
        if not locked:
            require(installation.returncode != 0 and LOCK in installation.stderr and not legacy.exists(),
                    f"{case.name} did not fail at the real installer with its lock absent: {installation.stderr}")
            require(case.result.startswith("old-"), f"Unexpected install failure in {case.name}")
            return {"source": source, "workflow": workflow, "mode": case.mode, "installer": "lock-absent",
                    "installer_exit": installation.returncode, "rows": {}}
        require(installation.returncode == 0 and legacy.is_file(),
                f"{case.name} did not install the source archive: {installation.stdout}{installation.stderr}")
        legacy_expected = plan["original"]["historical_archive" if case.source == "historical" else "current_archive"]
        require(digest(legacy) == legacy_expected["legacy_sha256"], f"Wrong historical consumer in {case.name}")
    record = {"source": source, "workflow": workflow, "mode": case.mode,
              "installer": ("current" if source == workflow else "historical") if enabled else "skipped",
              "installer_exit": 0 if enabled else None, "rows": {}}
    if assemble:
        return record
    history = source != workflow and not pinned
    require(HISTORICAL in step(candidate, KEYS), "Unexpected keys source choice")
    env["HISTORICAL_SOURCE"] = str(history).lower()
    if pinned:
        release = plan["prior_release"] if case.result == "restore-unavailable" else plan["release"]
        record["component_sha256"] = cache_tool(root, env, release["checksums"])
    result = command(script(candidate, KEYS), root, env, args.output / (case.name + "-keys.log"))
    if case.result == "missing-pin" and result.returncode:
        failure_path = "lean_actions.py" if history else str(Path(PIN).parent)
        require(not legacy.exists() and not pinned and
                (failure_path in result.stderr or (not history and "trureturing-dependency-cache" in result.stderr)),
                f"Unexpected missing-pin command failure: {result.stderr}")
        record["keys_exit"] = result.returncode
        return record
    require(result.returncode == 0, f"{case.name} could not generate cache keys: {result.stderr}")
    output = actions_outputs(Path(env["GITHUB_OUTPUT"]).read_text())
    require(output["dependency_archive_path"] == ".lake/packages", "Unexpected dependency archive location")
    record["keys"] = {name: output[name] for name in ("dependency_key", "dependency_restore_prefix")}
    require(step(candidate, PREP).startswith("        if: steps.assignment.outputs.assemble_only != 'true'\n"),
            "Unexpected production preparation guard")
    body = script(candidate, PREP)
    selector = "component" if HISTORICAL in step(candidate, PREP) and not history else "legacy"
    if case.result == "restore-unavailable":
        env = traced_prepare(root, scratch, env)
        trace = Path(env["TRACE_FILE"])
        trace.write_text("")
        result = command(body, root, env | {"DEPENDENCY_KEY": "", "DEPENDENCY_OUTCOME": "success"},
                         args.output / (case.name + "-prepare.log"))
        require(result.returncode == 2 and "keys --repository DIR" in result.stderr and not trace.read_text(),
                f"Prior genuine release unexpectedly implements restore: {result.stderr}")
        record["pin_restore_exit"] = result.returncode
        return record
    if case.result == "missing-pin":
        require(not history and not pinned, "Missing-pin replay selected an unexpected key source")
        env = traced_prepare(root, scratch, env)
        trace = Path(env["TRACE_FILE"])
        trace.write_text("")
        result = command(body, root, env | {"DEPENDENCY_KEY": "", "DEPENDENCY_OUTCOME": "success"},
                         args.output / (case.name + "-prepare.log"))
        require(result.returncode != 0 and PIN in result.stderr and not trace.read_text(),
                f"{case.name} accepted restore without its source pin: {result.stderr}")
        record["pin_restore_exit"] = result.returncode
        return record
    if case.result != "old-fails":
        require(selector == case.result, f"{case.name} selected the wrong restore program")
    env = traced_prepare(root, scratch, env)
    package = root / output["dependency_archive_path"]
    for status in ("miss", "restored"):
        shutil.rmtree(root / ".lake", ignore_errors=True)
        root_receipt = root / "build/lean-cache/dependency-restored.json"
        root_receipt.unlink(missing_ok=True)
        matched = output["dependency_key"] if status == "restored" else ""
        use_hosted = bool(actual and output["dependency_key"] == actual["key"])
        if status == "restored":
            if use_hosted:
                shutil.copytree(args.output / "cache-source/.lake/packages", package)
            else:
                package.mkdir(parents=True)
                seal(package / ".stratalint-actions-inputs.json", {"inputs_sha256": "fa" * 32})
        trace = Path(env["TRACE_FILE"])
        trace.write_text("")
        log = args.output / f"{case.name}-{status}.log"
        result = command(body, root, env | {"DEPENDENCY_KEY": matched, "DEPENDENCY_OUTCOME": "success"}, log)
        receipt = [json.loads(line.removeprefix("LEAN_ACTIONS_CACHE ")) for line in result.stdout.splitlines()
                   if line.startswith("LEAN_ACTIONS_CACHE ")]
        calls = trace.read_text().splitlines()
        if case.result == "old-fails":
            require(result.returncode != 0 and "lean_actions.py" in result.stderr and not receipt and not calls,
                    f"{case.name} did not fail at the legacy restore: {result.stderr}")
        else:
            require(result.returncode == 0 and len(receipt) == 1 and receipt[0]["status"] == status,
                    f"{case.name} {status} restore differs: {result.stdout}{result.stderr}")
            expected = (["lake -d Reg env true"] if REG in snapshot else []) + ["make lean-cache-ensure FULL_BUILD=1"]
            require(calls == expected and (scratch / "lean-compile-dependencies.log").is_file(),
                    f"{case.name} did not run the source prepare-dependencies.sh")
            if matched:
                require(read(root_receipt)["matched_key"] == matched and package.is_dir(), "Restore lost its matched cache key")
            else:
                require(not root_receipt.exists() and not package.exists(), "Cache miss retained stale dependency results")
        record["rows"][status] = {"exit": result.returncode, "receipt": receipt, "trace": calls, "selector": selector,
                                  "actions_cache": use_hosted, "log_sha256": digest(log)}
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("seed", "replay"))
    parser.add_argument("inputs", type=Path)
    parser.add_argument("repository", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--archives", type=Path, action="append", default=[])
    parser.add_argument("--hosted", action="store_true")
    args = parser.parse_args()
    for field in ("inputs", "repository", "output"):
        setattr(args, field, getattr(args, field).resolve())
    args.archives = [path.resolve() for path in args.archives]
    require(platform.machine() in ("aarch64", "arm64"), "Exercise the ARM release")
    args.output.mkdir(parents=True, exist_ok=True)
    plan = read(args.inputs)
    if args.operation == "seed":
        seed(args, plan)
        return
    actual = None
    if args.hosted:
        actual = read(args.output / "cache-keys.json")
        require(os.environ["CACHE_MISS_KEY"] == "" and os.environ["CACHE_MISS_OUTCOME"] == "success"
                and os.environ["CACHE_HIT_KEY"] == actual["key"] and os.environ["CACHE_HIT_EXACT"] == "true"
                and os.environ["CACHE_HIT_OUTCOME"] == "success", "Hosted cache actions did not return a miss and exact hit")
        restored = args.output / "cache-source/.lake/packages/payload"
        require(restored.read_text() == "41430 dependency cache round trip\n", "Hosted cache payload did not round trip")
    with tempfile.TemporaryDirectory(prefix="fixture-", dir=args.output) as temporary:
        observations = cases(args, plan, Path(temporary), actual)
    seal(args.output / "receipt.json", {"inputs_sha256": digest(args.inputs), "architecture": platform.machine(),
                                      "system": sys.platform, "cache": actual, "cases": observations})
    print(f"{len(observations)} source-mode cases on {platform.system()} {platform.machine()}")


if __name__ == "__main__":
    main()
