"""Exercise published native Admission and issued StrataLint in the same Git checkout."""
import argparse
import contextlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import runpy
import shutil
import struct
import subprocess
import tarfile
import tempfile
import tomllib

from contract import (
    BINARY, GUIDE, KEY, MAIN, NEW, OLD, ORIGINAL_HOSTS, PIN, PROFILE, REGISTRY, ROLLBACK,
    RUNNERS, TOOLS, guide_command, policy_paths, profile_bytes, read_json, release_identity,
    require, sha, write_json,
)

HERE = Path(__file__).resolve().parent
REPLAY = HERE / "replay_route.py"
if not REPLAY.exists():
    REPLAY = HERE.parent / "original/replay_route.py"
lib = runpy.run_path(str(REPLAY))
SCOPE = lib["SCOPE"] + [f"/{PROFILE}"]
PROJECT, DLL = lib["PROJECT"], lib["DLL"]
ROLLBACK_USAGE = (b"INFRASTRUCTURE_FAILURE USAGE: check-current [--scope-base SHA] | "
                  b"check-delta --protected-base SHA. Supply --changed-paths-from FILE [--scoped-reports-from FILE]\n")
run, git, invoke = (lib[key] for key in ("run", "git", "invoke"))


def download(url, path):
    subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                    "--max-time", "180", "--output", str(path), url], check=True)


def clone_scope(root, revision, env, object_source=None):
    root.mkdir()
    git(root, env, "init", "--quiet")
    if object_source is not None:
        objects = git(object_source, env, "rev-parse", "--path-format=absolute",
                      "--git-path", "objects").decode().strip()
        (root / ".git/objects/info/alternates").write_text(objects + "\n")
    remote = f"https://github.com/{MAIN}.git"
    git(root, env, "remote", "add", "origin", remote)
    local, _, _ = run(["git", "cat-file", "-e", revision + "^{commit}"], root, env, check=False)
    if local:
        # A shallow controller cannot provide the boundary parents of a historical checkout.
        # Negotiate its independent fetch with an empty object database.
        if object_source is not None:
            (root / ".git/objects/info/alternates").unlink()
        git(root, env, "fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none",
            "origin", revision, timeout=180)
    git(root, env, "sparse-checkout", "set", "--no-cone", "--stdin",
        data=("\n".join(SCOPE) + "\n").encode())
    git(root, env, "checkout", "--quiet", "--detach", revision, timeout=240)
    require(git(root, env, "rev-parse", "HEAD").decode().strip() == revision, "checkout revision differs")
    required = (GUIDE, REGISTRY, ROLLBACK, PIN, "Meta/domains.yaml", "global.json")
    if not all((root / path).is_file() for path in required) and object_source is not None:
        shutil.rmtree(root)
        clone_scope(root, revision, env)
        return
    require(all((root / path).is_file() for path in required), "checkout lacks a required policy or pin file")


def download_tools(root, work, env, pin):
    version, digest, source = (pin[key] for key in ("version", "sha256", "source_sha"))
    archive = root / "build/tools-releases" / f"{digest}.tar.gz"
    archive.parent.mkdir(parents=True)
    download(f"https://github.com/{TOOLS}/releases/download/{version}/trureturing-tools.tar.gz", archive)
    require(sha(archive.read_bytes()) == digest, "Tools archive digest differs from the actual host pin")
    checkout = work / "tools-source"
    checkout.mkdir()
    git(checkout, env, "init", "--quiet")
    git(checkout, env, "fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none",
        f"https://github.com/{TOOLS}.git", source, timeout=180)
    entries = {}
    for entry in git(checkout, env, "ls-tree", "-rz", source, "--", "LICENSE", "tools").split(b"\0"):
        if entry:
            metadata, raw_name = entry.split(b"\t", 1)
            mode, kind, oid = metadata.decode().split()
            require(kind == "blob", "unexpected Tools tree entry")
            name = raw_name.decode()
            entries["tools/LICENSE" if name == "LICENSE" else name] = (mode, oid)
    with tarfile.open(archive) as tar:
        members = tar.getmembers()
        require(sorted(member.name for member in members) == sorted(entries), "Tools archive tree differs")
        require(sum(member.size for member in members) < 50 * 1024 * 1024, "oversized Tools archive")
        for member in members:
            name = PurePosixPath(member.name)
            require(member.isfile() and name.parts[0] == "tools" and ".." not in name.parts,
                    f"invalid Tools archive member: {name}")
            raw = tar.extractfile(member).read()
            mode, oid = entries[member.name]
            blob = subprocess.check_output(["git", "hash-object", "--stdin"], input=raw).decode().strip()
            require(oid == blob and mode == f"{0o100000 + member.mode:o}", f"Tools source differs: {name}")
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
            path.chmod(member.mode)
    # These are the matching build inputs of all three original adopted pins.
    for name in ("Directory.Build.props", "Directory.Packages.props", "global.json"):
        expected = git(checkout, env, "rev-parse", f"{source}:{name}")
        require(git(root, env, "hash-object", name) == expected, f"Tools build input differs: {name}")
    return archive, len(entries)


def result_dir(output, label):
    directory = output / label
    directory.mkdir()
    return directory


@contextlib.contextmanager
def temporarily(path, value):
    original = path.read_bytes()
    try:
        path.write_bytes(value)
        yield
    finally:
        path.write_bytes(original)


def run_suite(root, env, output, command, archive=None):
    cases = lib["case_inputs"]()
    records = [invoke(root, env, output, command, case) for case in cases]
    if archive is not None:
        try:
            records.extend(lib["extra_cases"](root, env, output, command, archive))
        finally:
            for dirname in ("D5/S0/Carrier", "Blueprint/D5/S0/Carrier"):
                shutil.rmtree(root / dirname / "RouteBoundaryFixture", ignore_errors=True)
    return {row["case"]: row for row in records}


def run_subset(root, env, output, command):
    names = {"formal-file-existing", "formal-stdin", "formal-real-overfull",
             "formal-real-recovery", "formal-stdin-selector"}
    return {case[0]: invoke(root, env, output, command, case)
            for case in lib["case_inputs"]() if case[0] in names}


def command_for(raw, expected):
    command = guide_command(raw, expected).removesuffix(" route")
    return ["bash", "-c", 'exec ' + command + ' "$@"', "documented-route"]


def native_format(raw, system):
    if system == "Linux":
        require(raw[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<H", raw, 18)[0] == 183,
                "installed route is not Linux aarch64 ELF")
    else:
        require(raw[:4] == b"\xcf\xfa\xed\xfe" and struct.unpack_from("<I", raw, 4)[0] == 0x100000C,
                "installed route is not macOS arm64 Mach-O")
    return sha(raw)


def install(root, env, work, platform_key, system):
    config = tomllib.loads((root / PROFILE).read_text())["tools"][KEY]["platforms"][platform_key]
    package = work / "native.tar.gz"
    download(config["url"], package)
    digest = sha(package.read_bytes())
    require(config["checksum"] == "sha256:" + digest, "native download differs from route profile")
    with tarfile.open(package) as tar:
        candidates = [member for member in tar.getmembers()
                      if member.isfile() and PurePosixPath(member.name).name == BINARY]
        target, = candidates
        require(target.mode & 0o111, "archive does not contain an executable")
        archived = tar.extractfile(target).read()
    route_dir = str(Path(PROFILE).parent)
    run(["mise", "--quiet", "-C", route_dir, "install", KEY], root, env, timeout=240)
    _, path, _ = run(["mise", "--quiet", "-C", route_dir, "which", BINARY], root, env)
    installed = Path(os.fsdecode(path).strip()).resolve()
    require(installed.is_relative_to(Path(env["MISE_DATA_DIR"]).resolve()) and installed.read_bytes() == archived,
            "mise selected a binary different from the published artifact")
    return {"url": config["url"], "archive_sha256": digest, "binary_sha256": native_format(archived, system)}


def compare(left, right, label):
    require(set(right) <= set(left), f"{label}: missing oracle cases")
    for name, row in right.items():
        a = left[name]
        for field in ("exit", "input_sha256", "stdout_sha256", "stderr_sha256"):
            require(a[field] == row[field], f"{label}/{name}: {field} differs")


def historical_oracle(records, directory, expected):
    require(set(records) == set(expected), "historical case coverage differs")
    for name, row in records.items():
        for key in ("exit", "input_sha256", "stdout_sha256"):
            require(row[key] == expected[name][key], f"historical case changed: {name}/{key}")
        stderr = (directory / f"{name}.stderr").read_bytes()
        if name in {"missing-file", "archive-digest-refusal"}:
            if name == "missing-file":
                pattern = rb"INFRASTRUCTURE_FAILURE Could not find file '/[^\n]+/build/route-inputs/missing-file\.manifest'\.\n"
            else:
                pattern = rb"INFRASTRUCTURE_FAILURE tools release digest mismatch: /[^\n]+/build/tools-releases/[a-f0-9]{64}\.tar\.gz\n"
            require(re.fullmatch(pattern, stderr), f"unexpected path diagnostic: {name}")
        else:
            require(row["stderr_sha256"] == expected[name]["stderr_sha256"], f"historical stderr changed: {name}")


def old_build(root, env, output):
    build = ["dotnet", "build", PROJECT, "--configuration", "Release", "--disable-build-servers",
             "-maxcpucount:1", "-p:UseSharedCompilation=false", "-p:RestoreLockedMode=true"]
    status, stdout, stderr = run(build, root, env, timeout=600, check=False)
    (output / "build.stdout").write_bytes(stdout)
    (output / "build.stderr").write_bytes(stderr)
    require(status == 0, f"managed build failed: {root}; {stdout[-4000:]!r}; {stderr[-1000:]!r}")
    dll = (root / DLL).read_bytes()
    require(dll[:2] == b"MZ", "missing built managed oracle")
    (output / "managed.dll").write_bytes(dll)
    version = run(["dotnet", "--version"], root, env)[1].decode().strip()
    return {"argv": build, "exit": status, "dll_sha256": sha(dll), "sdk": version}


def old_and_new(root, env, work, output, identity, platform_key, system, historical=None):
    old_guide = (root / GUIDE).read_bytes()
    if historical:
        old_command = command_for(old_guide, OLD)
    else:
        # The candidate guide contains the new command. Its base guide is recorded in its controller.
        old_command = command_for((HERE / "base-guide.md").read_bytes(), OLD)
    new_command = command_for((root / GUIDE).read_bytes(), NEW) if not historical else command_for(
        (HERE / "candidate-guide.md").read_bytes(), NEW)
    pin = read_json(root / PIN)
    folder = result_dir(output, "managed")
    archive, members = download_tools(root, work, env, pin)
    compilation = old_build(root, env, folder)
    old = run_suite(root, env, result_dir(output, "old"), ["dotnet", DLL], archive)
    doc = run_subset(root, env, result_dir(output, "documented-old"), old_command)
    compare(old, doc, "documented StrataLint")
    require(all(row["verified"] for row in old.values()), "original semantic case expectation failed")
    if historical:
        expected = read_json(HERE / "original-oracle.json")[historical]
        historical_oracle(old, output / "old", expected["cases"])
        historical_oracle(doc, output / "documented-old", expected["documented"])
        require(pin == expected["pin"] and members == expected["archive_members"], "historical source inventory changed")
    if historical:
        (root / PROFILE).parent.mkdir()
        (root / PROFILE).write_bytes(profile_bytes(identity))
    installed = install(root, env, work, platform_key, system)
    native = run_suite(root, env, result_dir(output, "native"), new_command, archive)
    compare(old, native, "native with Tools pin")
    documented_native = run_subset(root, env, result_dir(output, "documented-native"), new_command)
    compare(doc, documented_native, "documented native route")
    phases = {"old": old, "documented-old": doc, "native": native, "documented-native": documented_native}
    details = {"tools_pin": pin, "archive_members": members, "managed": compilation, "installed": installed}
    if historical:
        return details | {"phases": phases}
    profile = root / PROFILE
    rollback = (root / ROLLBACK).read_bytes()
    verify_before = {name: sha((root / name).read_bytes()) for name in (GUIDE, REGISTRY, PROFILE, ROLLBACK, PIN)}
    # This disposable checkout models removal of the aggregate on the retirement candidate.
    for path in (root / PIN, root / "tools", archive.parent):
        if path.is_dir():
            shutil.rmtree(path)
        else:
            path.unlink()
    absent = (PIN, "tools", "build/tools-releases")
    require(all(not (root / name).exists() for name in absent), "aggregate was not withdrawn")
    cold = run_suite(root, env, result_dir(output, "cold"), new_command)
    compare(old, cold, "native without aggregate")
    with temporarily(profile, rollback):
        rolled_binary = install(root, env, work, platform_key, system)
        rolled = run_subset(root, env, result_dir(output, "rollback"), new_command)
        require(all(row["exit"] == 2 and row["stdout_sha256"] == sha(b"") and
                    row["stderr_sha256"] == sha(ROLLBACK_USAGE) for row in rolled.values()),
                "isolated rollback did not return previous Admission usage")
        verify_during = {name: sha((root / name).read_bytes()) for name in (GUIDE, REGISTRY, PROFILE, ROLLBACK)}
    restored_binary = install(root, env, work, platform_key, system)
    require(installed == restored_binary, "rollback recovery installed a different native binary")
    restored = run_subset(root, env, result_dir(output, "restored"), new_command)
    compare(cold, restored, "restored route")
    verify_after = {name: sha((root / name).read_bytes()) for name in (GUIDE, REGISTRY, PROFILE, ROLLBACK)}
    require(all(not (root / name).exists() for name in absent), "aggregate reappeared during the route test")
    return details | {
        "phases": phases | {"cold": cold, "rollback": rolled, "restored": restored},
        "isolation": {"absent": list(absent), "before": verify_before, "during": verify_during,
                      "after": verify_after, "rollback": rolled_binary, "restored": restored_binary},
    }



def fresh_landing(root, env, work, output, revision, identity, platform_key, system):
    """Materialize the landing again at the same path so diagnostic bytes can be compared directly."""
    root.rename(work / "replayed-host")
    clone_scope(root, revision, env, Path.cwd())
    require((root / PROFILE).read_bytes() == profile_bytes(identity), "fresh landing profile differs")
    (root / PIN).unlink()
    absent = (PIN, "tools", "build/tools-releases")
    isolated = env | {key: str(work / folder) for key, folder in (
        ("MISE_DATA_DIR", "fresh-data"), ("MISE_CONFIG_DIR", "fresh-config"),
        ("MISE_CACHE_DIR", "fresh-cache"), ("MISE_STATE_DIR", "fresh-state"),
    )}
    require(all(not (root / name).exists() for name in absent), "fresh landing contains aggregate material")
    fresh = result_dir(output, "fresh")
    binary = install(root, isolated, work, platform_key, system)
    command = command_for((root / GUIDE).read_bytes(), NEW)
    records = run_suite(root, isolated, fresh, command)
    require(all(not (root / name).exists() for name in absent), "fresh guide run bootstrapped the aggregate")
    return records, {"native": binary, "absent": list(absent)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("mode", choices=("candidate", "landing"))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    system, machine = platform.system(), platform.machine()
    runner, platform_key = next((name, key) for name, (os_name, arch, key) in RUNNERS.items()
                                if (os_name, arch) == (system, machine))
    identity = release_identity(read_json(HERE / "release.json"))
    with tempfile.TemporaryDirectory(prefix="manifest-route-", dir=output.parent) as tmp:
        scratch = Path(tmp).resolve()
        env = os.environ | {
            "DOTNET_CLI_HOME": str(scratch / "dotnet"), "NUGET_PACKAGES": str(scratch / "nuget"),
            "DOTNET_NOLOGO": "1", "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_CLI_UI_LANGUAGE": "en",
            "DOTNET_CLI_WORKLOAD_UPDATE_NOTIFY_DISABLE": "true", "DOTNET_PROCESSOR_COUNT": "2",
            "MSBUILDDISABLENODEREUSE": "1", "UseSharedCompilation": "false",
            "NuGetAudit": "false", "RestoreLockedMode": "true",
            "GIT_TERMINAL_PROMPT": "0", "LC_ALL": "en_US.UTF-8",
            "MISE_YES": "1", "MISE_DATA_DIR": str(scratch / "mise-data"),
            "MISE_CONFIG_DIR": str(scratch / "mise-config"), "MISE_CACHE_DIR": str(scratch / "mise-cache"),
            "MISE_STATE_DIR": str(scratch / "mise-state"),
        }
        revision_map = {"host": args.revision}
        if args.mode == "candidate":
            revision_map |= {issue: row[0] for issue, row in ORIGINAL_HOSTS.items()}
        observed = {}
        for label, revision in revision_map.items():
            print(f"Running documented route on {runner}, {label} at {revision}", flush=True)
            work = scratch / label
            work.mkdir()
            root = work / "host"
            current_env = env | {"MISE_TRUSTED_CONFIG_PATHS": str(root), "MISE_CEILING_PATHS": str(root.parent)}
            clone_scope(root, revision, current_env, Path.cwd())
            if label == "host":
                require((root / PROFILE).read_bytes() == profile_bytes(identity), "host profile differs from release")
            directory = result_dir(output, label)
            material = {path: sha((root / path).read_bytes())
                        for path in policy_paths((root / REGISTRY).read_bytes())}
            if label != "host":
                _, version, source, digest = ORIGINAL_HOSTS[label]
                pin = read_json(root / PIN)
                require((pin["version"], pin["source_sha"], pin["sha256"]) == (version, source, digest),
                        "wrong historical pin")
            result = old_and_new(root, current_env, work, directory, identity, platform_key, system,
                                 historical=None if label == "host" else label)
            if args.mode == "landing":
                records, proof = fresh_landing(root, current_env, work, directory, revision, identity, platform_key, system)
                compare(result["phases"]["old"], records, "fresh landing")
                result["phases"]["fresh"] = records
                result["fresh_checkout"] = proof
            observed[label] = {"revision": revision, "materials": material} | result
    write_json(output / "result.json", {
        "schema": "manifest-route-arm-qualification-v1", "mode": args.mode, "runner": runner,
        "system": system, "arch": machine, "platform_key": platform_key, "release": identity,
        "revision": args.revision, "observed": observed,
        "controller": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
    })


if __name__ == "__main__":
    main()
