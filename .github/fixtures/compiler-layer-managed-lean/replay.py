#!/opt/homebrew/bin/python3
"""Run the original build and the managed selection through real Lean stage compilation."""

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tarfile
import tempfile
import tomllib

from fixture import MODULE, prepare_dependency, record

ACTION = ".github/actions/lean-compile-layer/action.yml"
PROFILE = "Meta/compile-layer-managed-lean/mise.toml"
SELECTOR = "Meta/compile-layer-managed-lean-selector/mise.toml"
TOOL = "http:trureturing-compiled-judge-runtime"
DLL = "StrataLint.Lean.dll"
BUILD = "make -C tools dotnet DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj"
# The fixture already ran the exact pinned-archive installer.
ENSURE = "make -o install-tools lean-cache-ensure FULL_BUILD=1"
CHECKPOINT = ".github/actions/lean-compile-checkpoint/run.mjs"
MODULES = tuple(f"D5.LayerFixture{index}" for index in range(4))
STAGES = ("common", "0", "1", "2", "3")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def run(argv, root, env, log=None, code=0):
    result = subprocess.run(argv, cwd=root, env=env, capture_output=True, text=True, timeout=900)
    output = result.stdout + result.stderr
    if log:
        log.write_text(output)
    require(result.returncode == code if code is not None else result.returncode != 0,
            f"{argv} returned {result.returncode}, expected {code}\n{output[-7000:]}")
    return result.returncode, result.stdout.strip(), output


def selector(action, root):
    match, = re.findall(r"(?m)^    - name: Select the published StrataLint.Lean assembly\n"
                        r"      shell: bash\n      env:\n((?:        [^\n]+\n)+)"
                        r"      run: \|\n((?:        [^\n]+\n)+)", action)
    inputs = {}
    for line in match[0].splitlines():
        key, value = line.strip().split(": ", 1)
        inputs[key] = value.strip('"').replace("${{ github.workspace }}", str(root))
    return inputs, "\n".join(line[8:] for line in match[1].splitlines())


def setup(payload, root, env, packages, short_package):
    shutil.copytree(payload / "baseline", root)
    pin_path = root / "Meta/tools-release.json"
    pin = json.loads(pin_path.read_text())
    archive = payload / "fixture-tools.tar.gz"
    local_digest = short_package["sha256"]
    require(pin == short_package["issuer"] and digest(archive) == local_digest
            and archive.stat().st_size == short_package["bytes"], "fixture package differs from plan")
    # The compiler verifies Lean source inventory against the locally pinned
    # archive. Use a fixture pin for the exact compact archive it reads.
    pin_path.write_text(json.dumps(pin | {"sha256": local_digest}, indent=2) + "\n")
    cache = root / "build/tools-releases"
    cache.mkdir(parents=True)
    shutil.copyfile(archive, cache / f"{local_digest}.tar.gz")
    for name in MODULES:
        source = root / (name.replace(".", "/") + ".lean")
        source.parent.mkdir(exist_ok=True)
        source.write_text(f"import {MODULE}\n")
    run(("git", "init", "-q"), root, env)
    os.environ.update(env)
    record(root, "Register the real compiler layer fixture")
    (root / ".lake/packages").mkdir(parents=True)
    for package in json.loads((root / "Reg/lake-manifest.json").read_text())["packages"]:
        if package["type"] == "git":
            prepare_dependency(root, package, packages)
    profile = root / ".config/mise/conf.d"
    interface = "http:trureturing-interface-inventory"
    scoped = env | {"MISE_OVERRIDE_CONFIG_FILENAMES": "reg-interface.toml",
                    "MISE_CEILING_PATHS": str(profile.parent), "MISE_TRUSTED_CONFIG_PATHS": str(profile)}
    mise = ("mise", "-C", profile)
    run((*mise, "install", interface), root, scoped)
    for key, name in (("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest"),
                      ("TRURETURING_INTERFACE_INVENTORY", "trureturing-interface-inventory")):
        env[key] = run((*mise, "which", name, "--tool", interface), root, scoped)[1]
    workspace = "http:trureturing-reg-workspace"
    workspace_scope = scoped | {"MISE_OVERRIDE_CONFIG_FILENAMES": "reg-workspace.toml"}
    run((*mise, "install", workspace), root, workspace_scope)
    with tarfile.open(archive) as tools:
        tools.extractall(root, filter="data")
    owner = run((*mise, "which", workspace.removeprefix("http:"), "--tool", workspace),
                root, workspace_scope)[1]
    run((owner, "prepare", root), root, env)
    # Installation is modeled only in the fixture. The archived scripts,
    # source project and consumer invocations run with their original bytes.
    (root / "tools/.release-sha256").write_text(local_digest + "\n")
    return pin


def install_trace(scratch, env):
    shims = scratch / "bin"
    shims.mkdir()
    (shims / "dotnet").write_text("""#!/bin/bash
printf '%s\n' "$*" >> "$DOTNET_TRACE"
exec "$REAL_DOTNET" "$@"
""")
    (shims / "gh").write_text("""#!/bin/sh
case "$*" in
  'api --paginate --slurp repos/fixture/local/actions/runs/1/artifacts?per_page=100')
    printf '[{"artifacts":[]}]\n' ;;
  *) exit 96 ;;
esac
""")
    (shims / "make").write_text("""#!/bin/bash
exec "$REAL_MAKE" -o install-tools "$@"
""")
    for path in shims.iterdir():
        path.chmod(0o755)
    env["REAL_DOTNET"] = shutil.which("dotnet", path=env["PATH"])
    env["REAL_MAKE"] = shutil.which("make", path=env["PATH"])
    env["PATH"] = str(shims) + os.pathsep + env["PATH"]


def checkpoint(scratch, root):
    # The fixture artifact service has no prior attempts. The production
    # supervisor, progress helper, compiler and packer execute their real code.
    sdk = "import { DefaultArtifactClient } from '@actions/artifact';"
    body = (root / CHECKPOINT).read_text()
    require(body.count(sdk) == 1, "checkpoint SDK import changed")
    target = scratch / "checkpoint.mjs"
    companion = (root / CHECKPOINT).with_name("progress.mjs")
    if companion.exists():
        shutil.copyfile(companion, target.with_name(companion.name))
    target.write_text(body.replace(sdk, "class DefaultArtifactClient {}"))
    return target


def archive_result(path):
    with tarfile.open(path) as archive:
        manifest = json.load(archive.extractfile("compile-layer.json"))
        require(set(archive.getnames()) == set(manifest["files"]) | {"compile-layer.json"},
                f"archive manifest does not cover {path}")
        for name, expected in manifest["files"].items():
            require(hashlib.sha256(archive.extractfile(name).read()).hexdigest() == expected,
                    f"archive payload hash differs at {name}")
    return {"sha256": digest(path), "identity": manifest["identity"], "files": manifest["files"]}


@contextmanager
def parked(path, scratch):
    backup = scratch / ("parked-" + path.name)
    path.rename(backup)
    try:
        yield
        require(not path.exists(), f"{path} was recreated")
    finally:
        if not path.exists():
            backup.rename(path)


def execute(args, payload, out, scratch):
    plan = json.loads((payload / "config.json").read_text())
    root = scratch / "host"
    env = dict(os.environ)
    for key in ("MISE_DATA_DIR", "MISE_CACHE_DIR", "MISE_STATE_DIR", "NUGET_PACKAGES",
                "DOTNET_CLI_HOME", "XDG_CACHE_HOME", "XDG_STATE_HOME"):
        env[key] = str(scratch / key.lower())
        Path(env[key]).mkdir()
    if args.nuget_cache:
        args.nuget_cache.mkdir(parents=True, exist_ok=True)
        env["NUGET_PACKAGES"] = str(args.nuget_cache)
    env.pop("STRATALINT_LEAN_PRODUCER_DLL", None)
    env.update(GITHUB_WORKSPACE=str(root), GITHUB_REPOSITORY="fixture/local", GITHUB_RUN_ID="1",
               GITHUB_RUN_ATTEMPT="1", RUNNER_TEMP=str(scratch), MISE_YES="1", MISE_AUTO_INSTALL="0",
               STRATALINT_ACCEPT_COLD_BUILD="1", STRATALINT_CACHE_WRITES="false",
               STRATALINT_SUPERVISOR_ROOT=str(scratch / "supervisor"),
               MISE_TRUSTED_CONFIG_PATHS=str(root), DOTNET_CLI_TELEMETRY_OPTOUT="1",
               PYTHONDONTWRITEBYTECODE="1")
    pin = setup(payload, root, env, args.local_packages, plan["short_package"])
    install_trace(scratch, env)
    child = checkpoint(scratch, root)
    arch = {"Darwin": "macos-arm64", "Linux": "linux-arm64"}[platform.system()]
    require(platform.machine() in ("aarch64", "arm64"), "native ARM64 fixture required")
    require(os.environ.get("REPLAY_PLATFORM", arch) == arch, "runner platform differs")
    old = (root / ACTION).read_text()
    require(old.count(f"      run: {BUILD}\n") == 1, "baseline build differs")
    selection_env, selection = selector((payload / "candidate/action.yml").read_text(), root)
    selector_profile = root / SELECTOR
    selector_profile.parent.mkdir(parents=True)
    shutil.copyfile(payload / "candidate/selector.toml", selector_profile)
    # On a host with the independent build pin the stage worker supplies its own
    # managed DLL. Preparation still consumes the value exported by this action.
    worker_profile = root / "Meta/compile-layer-build"
    build_selector = root / "Meta/compile-layer-build-selector"
    if (build_selector / "mise.toml").is_file():
        scope = env | {"MISE_OVERRIDE_CONFIG_FILENAMES": "mise.toml",
                       "MISE_CEILING_PATHS": str(root / "Meta"), "MISE_TRUSTED_CONFIG_PATHS": str(build_selector)}
        run(("mise", "-C", build_selector, "install", TOOL), root, scope)
    worker_dll = None
    if (worker_profile / "mise.toml").exists():
        worker_env = env | {"MISE_OVERRIDE_CONFIG_FILENAMES": "mise.toml",
                            "MISE_CEILING_PATHS": str(root / "Meta"), "MISE_TRUSTED_CONFIG_PATHS": str(worker_profile)}
        run(("mise", "-C", worker_profile, "install", TOOL), root, worker_env)
        program = run(("mise", "-C", worker_profile, "which", TOOL.removeprefix("http:"), "--tool", TOOL),
                      root, worker_env)[1]
        worker_dll = Path(program).resolve().parent / "managed/StrataLint.Lean.dll"
        require(worker_dll.is_file(), "stage worker's bundled managed assembly is missing")
    rows = {}

    def case(label, argv, extra=None, code=0, bash=False):
        trace = out / (label + ".argv")
        trace.write_text("")
        if bash:
            argv = ("bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", argv)
        log = out / (label + ".log")
        rc, _, output = run(argv, root, env | (extra or {}) | {"DOTNET_TRACE": str(trace)}, log, code)
        rows[label] = {"exit": rc, "dotnet_argv": trace.read_text().splitlines(), "log_sha256": digest(log)}
        print(f"{label} exit {rc}", flush=True)
        return output

    def activate(label, profile_file, code=0):
        path = root / PROFILE
        path.parent.mkdir(exist_ok=True)
        shutil.copyfile(profile_file, path)
        env_file = out / (label + ".env")
        env_file.write_text("")
        case(label, selection, selection_env | {"GITHUB_ENV": str(env_file)}, code=code, bash=True)
        if code:
            require(not env_file.read_bytes() and not rows[label]["dotnet_argv"],
                    "selector failure exported a producer or reached dotnet")
            return None
        binding, = env_file.read_text().splitlines()
        name, value = binding.split("=", 1)
        dll = Path(value)
        require(name == "STRATALINT_LEAN_PRODUCER_DLL" and dll.is_absolute() and dll.is_file(),
                "selection did not export the absolute managed assembly")
        info = tomllib.loads(path.read_text())["tools"][TOOL]
        runtime = Path(run(("mise", "-C", path.parent, "which", TOOL.removeprefix("http:"),
                            "--tool", TOOL), root, env | selection_env)[1])
        product = run(("file", "-b", runtime), root, env)[1]
        require(("Mach-O" in product and "arm64" in product) if arch == "macos-arm64"
                else ("ELF" in product and "ARM aarch64" in product), product)
        rows[label].update(version=info["version"], asset=info["platforms"][arch], dll=str(dll),
                           selector_pin=digest(selector_profile), dll_sha256=digest(dll),
                           provenance=json.loads((runtime.parent / "provenance.json").read_text()))
        return dll, {name: value}

    def layers(label, binding, dll=None, bad=False):
        shutil.rmtree(root / ".lake/build", ignore_errors=True)
        shutil.rmtree(scratch / "lean-compile", ignore_errors=True)
        values = binding | {"LEAN_LAYER_TARGETS": " ".join(MODULES)}
        result = {}
        for stage in ("common",) if bad else STAGES:
            archive = scratch / "lean-compile" / f"{stage}.tar.gz"
            stage_label = f"{label}-{stage}"
            text = case(stage_label, ("node", child), values | {"STAGE": stage}, code=None if bad else 0)
            if bad:
                require(not archive.exists() and "layer compilation failed" in text,
                        "corrupt input escaped the checkpoint")
            else:
                require(f"LEAN_COMPILE_LAYER stage={stage}" in text, "checkpoint did not run the compiler")
                result[stage] = archive_result(archive)
                if label in ("original", "selected", "rollback", "restore"):
                    products = out / label
                    products.mkdir(exist_ok=True)
                    shutil.copyfile(archive, products / archive.name)
            owner = worker_dll or dll
            if owner:
                require(any(line.startswith(f"{owner} with-cache-reader") for line in rows[stage_label]["dotnet_argv"]),
                        f"{stage_label} did not execute the assigned assembly")
        if not bad:
            require(all(any(name.endswith(".olean") for name in result[stage]["files"]) for stage in STAGES),
                    "shared and four exclusive stages must contain real oleans")
        return result

    def dependency(label, binding, dll=None):
        output = case(label, ("bash", ".github/actions/lean-compile-layer/prepare-dependencies.sh"),
                      binding, code=None)
        argv = rows[label]["dotnet_argv"]
        require("Cache/Main.lean" in output and any("ensure-cache" in line for line in argv)
                and any("with-cache-reader -- lake exe cache get" in line for line in argv),
                "dependency shell did not exercise its sparse guarded fallback")
        if dll:
            require(all(line.startswith(f"{dll} ") for line in argv),
                    "dependency fallback did not use the selected assembly")

    legacy = root / "tools/StrataLint.Lean"
    case("original-build", BUILD, bash=True)
    historical_hash = digest(legacy / "bin/Release/net10.0" / DLL)
    case("original-ensure", ENSURE, bash=True)
    dependency("original-dependency-fallback", {})
    original = layers("original", {})
    require(worker_dll or any(line.startswith("run --project") for line in rows["original-0"]["dotnet_argv"]),
            "baseline stage did not execute the legacy managed project")
    profile = payload / "candidate/profile.toml"
    with parked(legacy, scratch):
        case("deleted-only-ensure", ENSURE, code=None, bash=True)
        if worker_dll:
            require(layers("deleted-only", {}) == original, "removing the source assembly changed the independent stage worker")
        else:
            layers("deleted-only", {}, bad=True)
        dll, selected = activate("select", profile)
        case("selected-ensure", ENSURE, selected, bash=True)
        require(rows["selected-ensure"]["dotnet_argv"][0] == f"{dll} ensure-cache",
                "dependency preparation did not execute the selected assembly")
        dependency("selected-dependency-fallback", selected, dll)
        require(rows["selected-dependency-fallback"]["exit"] == rows["original-dependency-fallback"]["exit"],
                "selected guarded fallback returned a different status")
        new = layers("selected", selected, dll)
        sidecar = dll.with_suffix(".deps.json")
        with parked(sidecar, scratch):
            activate("missing-sidecar", profile, code=1)
        corrupt = scratch / "corrupt"
        shutil.copytree(dll.parent, corrupt)
        bad_dll = corrupt / DLL
        bad_dll.write_bytes(b"invalid managed assembly\n")
        broken = {"STRATALINT_LEAN_PRODUCER_DLL": str(bad_dll)}
        case("corrupt-ensure", ENSURE, broken, code=None, bash=True)
        if worker_dll:
            require(layers("corrupt", broken) == original, "corrupt preparation input changed the independent build worker")
        else:
            layers("corrupt", broken, bad_dll, bad=True)
        previous, rollback = activate("rollback", payload / "candidate/rollback.toml")
        require(previous != dll, "rollback resolved the same installation")
        case("rollback-ensure", ENSURE, rollback, bash=True)
        rolled = layers("rollback", rollback, previous)
        restored, resume = activate("restore", profile)
        require(restored == dll, "restore resolved a different installation")
        case("restore-ensure", ENSURE, resume, bash=True)
        resumed = layers("restore", resume, restored)
    require(original == new == rolled == resumed, "compile archives differ between managed routes")
    return {"platform": arch, "identity": args.identity, "base": plan["base"], "head": plan["head"],
            "aggregate": pin, "short_package": plan["short_package"],
            "fixture_sha": run(("git", "rev-parse", "HEAD"), root, env)[1],
            "historical_dll_sha256": historical_hash, "cases": rows, "archives": original}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("payload", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--local-packages", type=lambda path: Path(path).resolve(strict=True))
    parser.add_argument("--nuget-cache", type=lambda path: Path(path).resolve())
    args = parser.parse_args()
    args.identity = {var: os.environ.get(var) for var in
                     ("GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")}
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out, prefix="fixture-") as temp:
        receipt = execute(args, args.payload.resolve(), out, Path(temp))
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
