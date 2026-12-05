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
TOOL = "http:trureturing-compiled-judge-runtime"
DLL = "StrataLint.Lean.dll"
BUILD = "make -C tools dotnet DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj"
# The fixture already ran the exact pinned-archive installer.
ENSURE = "make -o install-tools lean-cache-ensure FULL_BUILD=1"
CHECKPOINT = ".github/actions/lean-compile-checkpoint/run.mjs"
MODULES = ("D5.LayerFixtureLeft", "D5.LayerFixtureRight")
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


def setup(payload, root, env, scratch, packages, aggregate):
    shutil.copytree(payload / "baseline", root)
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
    pin = json.loads((root / "Meta/tools-release.json").read_text())
    if aggregate is None:
        aggregate = scratch / "aggregate.tar.gz"
        tag = pin["version"]
        url = f"https://github.com/the-omega-institute/trureturing-tools/releases/download/{tag}/trureturing-tools.tar.gz"
        run(("curl", "-fsSL", url, "-o", aggregate), root, env)
    require(digest(aggregate) == pin["sha256"], "aggregate archive differs from selected checkout")
    run(("python3", "-I", "-B", ".github/scripts/install-tools.py", "--archive", aggregate), root, env)
    require((root / "tools/.release-sha256").read_text().strip() == pin["sha256"],
            "aggregate issuer stamp differs")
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
    for path in shims.iterdir():
        path.chmod(0o755)
    env["REAL_DOTNET"] = shutil.which("dotnet", path=env["PATH"])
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
    env.pop("STRATALINT_LEAN_PRODUCER_DLL", None)
    env.update(GITHUB_WORKSPACE=str(root), GITHUB_REPOSITORY="fixture/local", GITHUB_RUN_ID="1",
               GITHUB_RUN_ATTEMPT="1", RUNNER_TEMP=str(scratch), MISE_YES="1", MISE_AUTO_INSTALL="0",
               STRATALINT_ACCEPT_COLD_BUILD="1", STRATALINT_CACHE_WRITES="false",
               STRATALINT_SUPERVISOR_ROOT=str(scratch / "supervisor"),
               MISE_TRUSTED_CONFIG_PATHS=str(root), DOTNET_CLI_TELEMETRY_OPTOUT="1",
               PYTHONDONTWRITEBYTECODE="1")
    pin = setup(payload, root, env, scratch, args.local_packages, args.aggregate)
    install_trace(scratch, env)
    child = checkpoint(scratch, root)
    arch = {"Darwin": "macos-arm64", "Linux": "linux-arm64"}[platform.system()]
    require(platform.machine() in ("aarch64", "arm64"), "native ARM64 fixture required")
    require(os.environ.get("REPLAY_PLATFORM", arch) == arch, "runner platform differs")
    old = (root / ACTION).read_text()
    require(old.count(f"      run: {BUILD}\n") == 1, "baseline build differs")
    selection_env, selection = selector((payload / "candidate/action.yml").read_text(), root)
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

    def activate(label, profile_file):
        path = root / PROFILE
        path.parent.mkdir(exist_ok=True)
        shutil.copyfile(profile_file, path)
        env_file = out / (label + ".env")
        env_file.write_text("")
        case(label, selection, selection_env | {"GITHUB_ENV": str(env_file)}, bash=True)
        binding, = env_file.read_text().splitlines()
        name, value = binding.split("=", 1)
        dll = Path(value)
        require(name == "STRATALINT_LEAN_PRODUCER_DLL" and dll.is_absolute() and dll.is_file(),
                "selection did not export the absolute managed assembly")
        info = tomllib.loads(path.read_text())["tools"][TOOL]
        runtime = dll.parents[1] / TOOL.removeprefix("http:")
        product = run(("file", "-b", runtime), root, env)[1]
        require(("Mach-O" in product and "arm64" in product) if arch == "macos-arm64"
                else ("ELF" in product and "ARM aarch64" in product), product)
        rows[label].update(version=info["version"], asset=info["platforms"][arch], dll_sha256=digest(dll),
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
                if label in ("original", "restore"):
                    products = out / label
                    products.mkdir(exist_ok=True)
                    shutil.copyfile(archive, products / archive.name)
            if dll and (bad or stage in ("common", "0", "1")):
                require(any(line.startswith(f"{dll} with-cache-reader") for line in rows[stage_label]["dotnet_argv"]),
                        f"{stage_label} did not execute the assigned assembly")
        if not bad:
            require(all(any(name.endswith(".olean") for name in result[stage]["files"]) for stage in STAGES[:3]),
                    "shared and two exclusive stages must contain real oleans")
        return result

    legacy = root / "tools/StrataLint.Lean"
    case("original-build", BUILD, bash=True)
    historical_hash = digest(legacy / "bin/Release/net10.0" / DLL)
    case("original-ensure", ENSURE, bash=True)
    original = layers("original", {})
    require(any(line.startswith("run --project") for line in rows["original-0"]["dotnet_argv"]),
            "baseline stage did not execute the legacy managed project")
    profile = payload / "candidate/profile.toml"
    with parked(legacy, scratch):
        case("deleted-only-ensure", ENSURE, code=None, bash=True)
        layers("deleted-only", {}, bad=True)
        dll, selected = activate("select", profile)
        case("selected-ensure", ENSURE, selected, bash=True)
        require(rows["selected-ensure"]["dotnet_argv"][0] == f"{dll} ensure-cache",
                "dependency preparation did not execute the selected assembly")
        new = layers("selected", selected, dll)
        corrupt = scratch / "corrupt"
        shutil.copytree(dll.parent, corrupt)
        bad_dll = corrupt / DLL
        bad_dll.write_bytes(b"invalid managed assembly\n")
        broken = {"STRATALINT_LEAN_PRODUCER_DLL": str(bad_dll)}
        case("corrupt-ensure", ENSURE, broken, code=None, bash=True)
        layers("corrupt", broken, bad_dll, bad=True)
        previous, rollback = activate("rollback", payload / "candidate/rollback.toml")
        require(previous != dll, "rollback resolved the same installation")
        rolled = layers("rollback", rollback, previous)
        restored, resume = activate("restore", profile)
        require(restored == dll, "restore resolved a different installation")
        resumed = layers("restore", resume, restored)
    require(original == new == rolled == resumed, "compile archives differ between managed routes")
    return {"platform": arch, "identity": args.identity, "base": plan["base"], "head": plan["head"],
            "aggregate": pin, "fixture_sha": run(("git", "rev-parse", "HEAD"), root, env)[1],
            "historical_dll_sha256": historical_hash, "cases": rows, "archives": original}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("payload", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--local-packages", type=lambda path: Path(path).resolve(strict=True))
    parser.add_argument("--aggregate", type=lambda path: Path(path).resolve(strict=True))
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
