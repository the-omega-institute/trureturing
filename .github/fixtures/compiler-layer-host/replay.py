"""Replay the literal historical and migrated Bash call sites on native ARM."""
import argparse
from contextlib import contextmanager
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import tarfile
import tempfile
import time

from contract import (AGGREGATE_PIN, CALLERS, HELPER, INSTALLER, PACKAGE, PLATFORMS, PROFILE,
                      REPO, TOOL, action_shell, cmd, digest, profile_pin, require, save)

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("producer_fixture", HERE / "compiler-layer-fixture.py")
fixture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)
MODULE = fixture.MODULE
OLEAN = ".lake/build/lib/lean/D5Checks/CompareLocalDecls.olean"
TRACE = OLEAN.removesuffix(".olean") + ".trace"
VERIFIER = "tools/scripts/worktree/lean_compile_layers.py"
CACHE = "tools/scripts/worktree/lean-cache-run.sh"
STAGES = ("common", "0", "1", "2", "3")


@contextmanager
def parked(path):
    # A renamed tools tree remains discoverable by the genuine Git source check.
    with tempfile.TemporaryDirectory(dir=os.environ.get("RUNNER_TEMP")) as directory:
        backup = Path(directory) / path.name
        path.rename(backup)
        try:
            yield
            require(not path.exists(), f"verification recreated {path}")
        finally:
            if not path.exists():
                backup.rename(path)


def git_commit(root, message):
    fixture.record(root, message)
    return cmd("git", "-C", root, "rev-parse", "HEAD").decode().strip()


def run_case(root, out, label, command, code=0, marker=None, *, targets=""):
    env = os.environ | {"RUNNER_TEMP": str(root / "build/handoff"), "LEAN_LAYER_TARGETS": targets}
    start = time.monotonic()
    log = out / (label + ".log")
    with log.open("w") as stream:
        result = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", command], cwd=root, env=env,
                                stdout=stream, stderr=subprocess.STDOUT, timeout=600)
    output = log.read_text()
    require(result.returncode == code and (marker is None or marker in output),
            f"{label}: expected exit {code} and {marker!r}, received {result.returncode}\n{output[-5000:]}")
    print(f"{label}: exit {code}", flush=True)
    return {"case": label, "exit": code, "marker": marker, "log_sha256": digest(log),
            "seconds": round(time.monotonic() - start, 3)}


def pair(root, out, label, shells, code=0, markers=("roots=1", "roots=4")):
    rows = []
    for call, shell, marker in zip(("common", "all"), shells, markers, strict=True):
        rows.append(run_case(root, out, f"{label}-{call}", shell, code, marker))
    return rows


def aggregate_install(root, asset_dir):
    pin = json.loads((root / AGGREGATE_PIN).read_bytes())
    archive = asset_dir / (pin["sha256"] + ".tar.gz")
    if not archive.exists():
        cmd("gh", "release", "download", pin["version"], "-R", REPO + "-tools",
            "--pattern", "trureturing-tools.tar.gz", "--output", archive)
    require(digest(archive) == pin["sha256"], "aggregate archive differs from host pin")
    fixture.run(root, "python3", "-I", "-B", INSTALLER, "--archive", archive)
    stamp = root / "tools/.release-sha256"
    require(stamp.read_text().strip() == pin["sha256"], "aggregate stamp differs from host pin")
    return pin


def resolve_reg_interface(root):
    profile = root / ".config/mise/conf.d"
    tool = "http:trureturing-interface-inventory"
    env = os.environ | {
        "MISE_OVERRIDE_CONFIG_FILENAMES": "reg-interface.toml",
        "MISE_CEILING_PATHS": str(root / ".config/mise"),
        "MISE_TRUSTED_CONFIG_PATHS": str(profile),
    }
    mise = ("mise", "-C", profile)
    cmd(*mise, "install", tool, cwd=root, env=env)
    for variable, executable in (
        ("TRURETURING_INTERFACE_INVENTORY", "trureturing-interface-inventory"),
        ("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest"),
    ):
        path = cmd(*mise, "which", executable, "--tool", tool, cwd=root, env=env).decode().strip()
        os.environ[variable] = str(Path(path).resolve(strict=True))


def install_runtime(root, release, profile, native, asset_dir):
    text = profile.read_text()
    entry = profile_pin(text, release)
    dest = root / PROFILE
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(text)
    env = os.environ | {
        "MISE_OVERRIDE_CONFIG_FILENAMES": "mise.toml",
        "MISE_CEILING_PATHS": str(root / "Meta"),
        "MISE_TRUSTED_CONFIG_PATHS": str(dest.parent),
    }
    mise = ("mise", "-C", dest.parent)
    cmd(*mise, "install", TOOL, cwd=root, env=env)
    binary = Path(cmd(*mise, "which", PACKAGE, "--tool", TOOL, cwd=root, env=env).decode().strip())
    data = Path(env["MISE_DATA_DIR"]).resolve(strict=True)
    require(binary.resolve(strict=True).is_relative_to(data), "runtime resolved outside the isolated Mise install")
    platform_asset = release["files"][PLATFORMS[native]]
    archive = asset_dir / platform_asset["name"]
    archive = archive.with_name(release["tag"] + "-" + archive.name)
    if not archive.exists():
        cmd("gh", "release", "download", release["tag"], "-R", REPO + "-harness-lean",
            "--pattern", platform_asset["name"], "--output", archive)
    require(digest(archive) == platform_asset["sha256"], "runtime archive differs from publication")
    with tarfile.open(archive) as source:
        with source.extractfile(PACKAGE) as program:
            require(hashlib.file_digest(program, "sha256").hexdigest() == digest(binary),
                    "installed runtime differs from public archive executable")
    file_type = cmd("file", "-b", binary).decode().strip()
    require(("Mach-O" in file_type and "arm64" in file_type) if native == "macos-arm64"
            else ("ELF" in file_type and "ARM aarch64" in file_type), f"unexpected native executable: {file_type}")
    return {"tag": release["tag"], "source": release["source"], "version": entry["version"],
            "producer_run": release["run"], "producer_workflow": release.get("workflow_sha"),
            "archive_sha256": digest(archive), "binary_sha256": digest(binary), "file": file_type}


def setup(root, source, local_packages):
    shutil.copytree(source, root)
    for name in ("D5/LayerFixtureLeft", "D5/LayerFixtureRight", "Reg/LayerFixture"):
        path = root / (name + ".lean")
        path.parent.mkdir(exist_ok=True)
        path.write_text(f"import {MODULE}\n")
    fixture.run(root, "git", "init", "-q")
    source_commit = git_commit(root, "Register native Lake fixture")
    (root / ".lake/packages").mkdir(parents=True)
    packages = json.loads((root / "Reg/lake-manifest.json").read_text())["packages"]
    for package in packages:
        if package["type"] == "git":
            fixture.prepare_dependency(root, package, local_packages)
    return source_commit, {p["name"]: p["rev"] for p in packages if p["type"] == "git"}


def build_and_archive(root, out, prefix):
    fixture.run(root, "lake", "-d", "Reg", "build", "@reg/+Reg.LayerFixture:olean",
                "@trureturing/+D5.LayerFixtureLeft:olean", "@trureturing/+D5.LayerFixtureRight:olean")
    packer = shlex.quote(str(HERE / "pack-fixture.py"))
    shell = f'python3 {packer} "$RUNNER_TEMP/lean-compile"'
    return [run_case(root, out, f"{prefix}-pack", shell, marker="stage=3")]


def restore(root, out, prefix):
    rows = []
    for stage in STAGES:
        archive = root / "build/handoff/lean-compile" / (stage + ".tar.gz")
        sha = digest(archive)
        # Recovery refuses to overwrite an existing compiler artifact. Keep
        # the dependency outputs and remove exactly this handoff's members.
        with tarfile.open(archive) as packed:
            members = packed.getmembers()
            require(members and members[-1].name == "compile-layer.json", "invalid layer manifest")
            for member in members[:-1]:
                relative = Path(member.name)
                require(member.isfile() and not relative.is_absolute() and ".." not in relative.parts,
                        f"invalid handoff member {member.name}")
                (root / ".lake/build" / relative).unlink(missing_ok=True)
        row = run_case(root, out, f"{prefix}-{stage}",
                       f'python3 {VERIFIER} recover --stage {stage} --artifacts "$RUNNER_TEMP/lean-compile"',
                       marker=f"stage={stage}")
        require(digest(archive) == sha, f"recovery changed handoff archive {stage}")
        archive.unlink()
        rows.append(row | {"archive_sha256": sha})
    return rows


def saved_shells(source):
    return [action_shell((source / path).read_text(), name) for path, name in CALLERS.items()]


def replay(config, out, work, native, local_packages, local_assets):
    assets = work / "assets"
    assets.mkdir()
    if local_assets:
        for path in local_assets.glob("*.tar.gz"):
            (assets / path.name).symlink_to(path.resolve())
    rows, hosts = [], {}
    historical = work / "historical"
    history_sha, history_deps = setup(historical, HERE / "historical", local_packages)
    os.environ["MISE_TRUSTED_CONFIG_PATHS"] = str(historical)
    resolve_reg_interface(historical)
    history_pin = aggregate_install(historical, assets)
    rows.extend(build_and_archive(historical, out, "historical"))
    history_digest = digest(historical / OLEAN)
    (historical / OLEAN).unlink()
    rows.extend(restore(historical, out, "historical-recover"))
    require(digest(historical / OLEAN) == history_digest, "historical recovery changed the olean")
    history_shells = saved_shells(HERE / "historical")
    rows.extend(pair(historical, out, "historical", history_shells))
    hosts["historical"] = {"fixture_commit": history_sha, "dependencies": history_deps,
                           "aggregate": history_pin, "olean": history_digest,
                           "trace": digest(historical / TRACE)}
    shutil.rmtree(historical)

    root = work / "candidate"
    source_commit, deps = setup(root, HERE / "candidate", local_packages)
    os.environ["MISE_TRUSTED_CONFIG_PATHS"] = str(root)
    resolve_reg_interface(root)
    pin = aggregate_install(root, assets)
    installed = install_runtime(root, config["release"], HERE / "candidate" / PROFILE, native, assets)
    shells = saved_shells(HERE / "candidate")
    rows.extend(build_and_archive(root, out, "candidate"))
    olean, trace = root / OLEAN, root / TRACE
    original = {OLEAN: digest(olean), TRACE: digest(trace)}
    rows.extend(pair(root, out, "aggregate-present", shells))
    stamp = root / "tools/.release-sha256"
    paths = [root / VERIFIER, root / CACHE, root / "build/tools-releases" / (pin["sha256"] + ".tar.gz")]
    with parked(paths[0]), parked(paths[1]), parked(paths[2]):
        paths[0].write_text("raise SystemExit('POISONED_HOST_VERIFIER')\n")
        paths[1].write_text("echo POISONED_HOST_CACHE_LAUNCHER >&2\nexit 97\n")
        try:
            rows.extend(pair(root, out, "aggregate-poisoned", shells))
            require(stamp.read_text().strip() == pin["sha256"] and "POISONED" in paths[0].read_text()
                    and "POISONED" in paths[1].read_text(), "candidate rewrote aggregate state")
        finally:
            paths[0].unlink()
            paths[1].unlink()
    with parked(stamp):
        stamp.write_text("0" * 64 + "\n")
        try:
            message = "installed tools archive does not match Meta/tools-release.json"
            rows.extend(pair(root, out, "wrong-stamp", shells, 1, (message, message)))
        finally:
            stamp.unlink()

    # Recover from the original handoff while its source identity is still current.
    with parked(olean):
        rows.extend(pair(root, out, "missing-olean", shells, 3, ("needs to be rebuilt",) * 2))
    olean.unlink()
    rows.extend(restore(root, out, "candidate-recover"))
    require({path: digest(root / path) for path in original} == original, "recovered compiler output differs")
    rows.extend(pair(root, out, "recovered", shells))

    # Model aggregate retirement with the issuer, installed tools and saved archive absent.
    fixture.run(root, "git", "rm", "-q", AGGREGATE_PIN)
    fixture.run(root, "git", "-c", "user.name=Compiler CI", "-c", "user.email=compiler-ci@invalid",
                "commit", "-qm", "Retire the aggregate issuer in the fixture", "--", AGGREGATE_PIN)
    retired_commit = cmd("git", "-C", root, "rev-parse", "HEAD").decode().strip()
    require(cmd("git", "-C", root, "diff", "--name-only", source_commit, retired_commit).decode().splitlines()
            == [AGGREGATE_PIN], "the retired fixture must change only the issuer")
    with parked(root / "tools"), parked(root / "build/tools-releases"):
        dirty = cmd("git", "-C", root, "status", "--porcelain=v1", "--untracked-files=all", "--",
                    "*.lean", "lean-toolchain", "*lake-manifest.json", "*lakefile.toml", AGGREGATE_PIN,
                    "lean-report-inputs.json", "src/D5Checks/*.py", "src/OmegaChecks/*.py")
        require(not dirty, f"retired fixture contains unexpected compilation inputs: {dirty!r}")
        rows.extend(pair(root, out, "aggregate-retired", shells))
        rows.append(run_case(root, out, "explicit-empty-common", shells[0], marker="roots=0", targets=MODULE))
        rows.append(run_case(root, out, "unknown-common", shells[0], 1, "unknown Lean modules",
                             targets=MODULE + ".Missing"))
        rollback = install_runtime(root, config["previous"], HERE / "previous.toml", native, assets)
        rows.extend(pair(root, out, "component-rollback", shells, 2, ("Usage:", "Usage:")))
        restored = install_runtime(root, config["release"], HERE / "candidate" / PROFILE, native, assets)
        require(restored == installed, "candidate pin restore changed package identity")
        rows.extend(pair(root, out, "component-restore", shells))
        # The component legitimately reconstructs its workspace and acquires the guard.
        shutil.rmtree(root / "tools")
        shutil.rmtree(root / "build/tools-releases")
    require({path: digest(root / path) for path in original} == original, "verification changed compiler output")
    hosts["candidate"] = {"fixture_commit": source_commit, "retired_commit": retired_commit,
                          "dependencies": deps, "aggregate": pin, "outputs": original}
    return {"hosts": hosts, "installed": [installed, rollback], "cases": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--local-packages", type=Path, help="reuse local dependency Git objects")
    parser.add_argument("--local-assets", type=Path, help="reuse independently checked local release archives")
    args = parser.parse_args()
    native = {"Linux": "linux-arm64", "Darwin": "macos-arm64"}.get(platform.system())
    require(native and platform.machine() in ("arm64", "aarch64"), "this replay requires a native ARM64 host")
    require(os.environ.get("REPLAY_PLATFORM", native) == native, "runner platform differs from requested matrix leg")
    if native == "macos-arm64":
        require(cmd("sysctl", "-n", "hw.optional.arm64").strip() == b"1", "ARM64 hardware required")
    config = json.loads((HERE / "config.json").read_bytes())
    args.out.mkdir(parents=True)
    with tempfile.TemporaryDirectory(prefix="compiler-layer-host-", dir=os.environ.get("RUNNER_TEMP")) as directory:
        result = replay(config, args.out, Path(directory), native, args.local_packages, args.local_assets)
    result.update(platform=native, machine=platform.machine(), lane=config["lane"], base=config["base"],
                  source=config["head"], historical=config["historical"],
                  workflow=os.environ.get("GITHUB_WORKFLOW_SHA"), run=os.environ.get("GITHUB_RUN_ID"),
                  attempt=os.environ.get("GITHUB_RUN_ATTEMPT"),
                  lean=cmd("lean", "--version", cwd=HERE / "candidate").decode().strip(),
                  dotnet=cmd("dotnet", "--version").decode().strip(),
                  mise=cmd("mise", "--version").decode().strip())
    save(args.out / "receipt.json", result)


if __name__ == "__main__":
    main()
