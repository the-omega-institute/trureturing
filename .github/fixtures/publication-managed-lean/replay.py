#!/opt/homebrew/bin/python3
"""Run the actual workflow shell and cache-seed verifier with a small real Lake graph."""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import tempfile
import tomllib

from fixture import MODULE, prepare_dependency, record

WORKFLOW = ".github/workflows/ci-publication-verify.yml"
SEED = ".github/actions/lean-cache-release-seed/action.yml"
PIN = "Meta/tools-release.json"
PROFILE = "Meta/publication-managed-lean/mise.toml"
SELECTOR = "Meta/publication-managed-lean-selector/mise.toml"
DEPS = ".github/actions/lean-compile-layer/prepare-dependencies.sh"
TOOL = "http:trureturing-compiled-judge-runtime"
BIN = TOOL.removeprefix("http:")
DLL = "StrataLint.Lean.dll"
OLD = "tools/StrataLint.Lean"
OLEAN = Path(".lake/build/lib/lean/D5Checks/CompareLocalDecls.olean")
BUILD = "make -C tools dotnet DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def command(*args, root, env, log=None, code=0):
    result = subprocess.run(args, cwd=root, env=env, capture_output=True, text=True, timeout=1200)
    text = result.stdout + result.stderr
    if log:
        log.write_text(text)
    require(result.returncode == code, f"{args} returned {result.returncode}, expected {code}\n{text[-8000:]}")
    return result.stdout.strip(), text


def shell(text, root, env, **kwargs):
    return command("bash", "-eo", "pipefail", "-c", text, root=root, env=env, **kwargs)


def parse_step(workflow):
    match, = re.findall(r"^      - name: Select the published StrataLint.Lean assembly\n"
                        r"        if: steps.entry.outputs.hit == 'true'\n"
                        r"        env:\n((?:          [^\n]+\n)+)"
                        r"        run: \|\n((?:          [^\n]+\n)+)", workflow, re.M)
    inputs, body = match
    env = {}
    for line in inputs.splitlines():
        key, value = line.strip().split(": ", 1)
        env[key] = value.strip('"').replace("${{ github.workspace }}", "{root}")
    return env, "\n".join(line[10:] for line in body.splitlines())


@contextmanager
def parked(path, scratch):
    dest = scratch / ("parked-" + path.name)
    path.rename(dest)
    try:
        yield
        require(not path.exists(), f"the action recreated {path}")
    finally:
        if not path.exists():
            dest.rename(path)


def setup(payload, root, env, scratch, local_packages):
    shutil.copytree(payload / "baseline", root)
    for name in ("D5/LayerFixtureLeft", "D5/LayerFixtureRight", "Reg/LayerFixture"):
        source = root / (name + ".lean")
        source.parent.mkdir(exist_ok=True)
        source.write_text(f"import {MODULE}\n")
    command("git", "init", "-q", root=root, env=env)
    record(root, "Register the publication layer replay input")
    (root / ".lake/packages").mkdir(parents=True)
    # The original fixture's dependency preparer uses the process environment.
    os.environ.update(env)
    for package in json.loads((root / "Reg/lake-manifest.json").read_text())["packages"]:
        if package["type"] == "git":
            prepare_dependency(root, package, local_packages)
    tool = "http:trureturing-interface-inventory"
    profile = root / ".config/mise/conf.d"
    scoped = dict(env, MISE_OVERRIDE_CONFIG_FILENAMES="reg-interface.toml",
                  MISE_CEILING_PATHS=str(root / ".config/mise"), MISE_TRUSTED_CONFIG_PATHS=str(profile))
    mise = ("mise", "-C", profile)
    command(*mise, "install", tool, root=root, env=scoped)
    for variable, binary in (("TRURETURING_INTERFACE_INVENTORY", "trureturing-interface-inventory"),
                             ("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest")):
        env[variable] = command(*mise, "which", binary, "--tool", tool, root=root, env=scoped)[0]

    pin = json.loads((root / PIN).read_bytes())
    archive = scratch / "aggregate.tar.gz"
    url = ("https://github.com/the-omega-institute/trureturing-tools/releases/download/"
           + pin["version"] + "/trureturing-tools.tar.gz")
    command("curl", "-fsSL", url, "-o", archive, root=root, env=env)
    require(digest(archive) == pin["sha256"], "historical archive checksum differs")
    command("python3", "-I", "-B", ".github/scripts/install-tools.py", "--archive", archive,
            root=root, env=env)
    require((root / "tools/.release-sha256").read_text().strip() == pin["sha256"],
            "historical aggregate installer did not set the source-bound stamp")
    command("lake", "-d", "Reg", "build", "@reg/+Reg.LayerFixture:olean",
            "@trureturing/+D5.LayerFixtureLeft:olean", "@trureturing/+D5.LayerFixtureRight:olean",
            root=root, env=env)
    return pin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("payload", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--local-packages", type=Path)
    parser.add_argument("--candidate-only", action="store_true",
                        help="Use the existing historic receipts for the original source build")
    args = parser.parse_args()
    payload, out = args.payload.resolve(), args.out.resolve()
    packages = args.local_packages.resolve(strict=True) if args.local_packages else None
    config_path = payload / "config.json"
    config = json.loads((config_path if config_path.exists() else payload / "plan.json").read_text())
    native = {"Darwin": "macos-arm64", "Linux": "linux-arm64"}[platform.system()]
    require(platform.machine() in {"arm64", "aarch64"}, "a native ARM64 process is required")
    require(os.environ.get("REPLAY_PLATFORM", native) == native, "runner platform differs")
    out.mkdir(parents=True, exist_ok=True)
    old_workflow = (payload / "baseline" / WORKFLOW).read_text()
    require(old_workflow.count(f"        run: {BUILD}\n") == 1, "historical build step drifted")
    selection_env, selection = parse_step((payload / "candidate/workflow.yml").read_text())
    seed = (payload / "baseline" / SEED).read_text()
    seed_verify, = re.findall(
        r"^      run: ((?:python3 tools/scripts/worktree/lean_compile_layers\.py verify|"
        r"bash \.github/actions/lean-compile-layer/verify\.sh) --artifacts .+)$", seed, re.M
    )
    independent = seed_verify.startswith("bash ")
    verify = seed_verify.replace("bash .github/actions/lean-compile-layer/verify.sh",
                                 "python3 tools/scripts/worktree/lean_compile_layers.py verify")
    olean_hashes = {}
    rows = {}
    identity = {key: os.environ.get(var) for key, var in (
        ("source", "GITHUB_SHA"), ("workflow", "GITHUB_WORKFLOW_SHA"),
        ("run", "GITHUB_RUN_ID"), ("attempt", "GITHUB_RUN_ATTEMPT"))}
    with tempfile.TemporaryDirectory(dir=out, prefix="fixture-") as temporary:
        scratch = Path(temporary)
        root = scratch / "host"
        environ = dict(os.environ)
        environ.pop("STRATALINT_LEAN_PRODUCER_DLL", None)
        for name in ("MISE_DATA", "MISE_CACHE", "MISE_STATE", "XDG_CACHE", "XDG_STATE", "NUGET_PACKAGES",
                     "DOTNET_CLI_HOME", "TMPDIR"):
            dest = scratch / name.lower()
            dest.mkdir()
            key = name + "_DIR" if name.startswith(("MISE_", "XDG_")) else name
            environ[key] = str(dest)
        environ.update(RUNNER_TEMP=str(scratch), GITHUB_WORKSPACE=str(root),
                       MISE_YES="1", MISE_AUTO_INSTALL="0", STRATALINT_ACCEPT_COLD_BUILD="1",
                       STRATALINT_CACHE_WRITES="false", DOTNET_CLI_TELEMETRY_OPTOUT="1",
                       PYTHONDONTWRITEBYTECODE="1", GIT_CONFIG_NOSYSTEM="1")
        pin = setup(payload, root, environ, scratch, packages)
        sha = command("git", "rev-parse", "HEAD", root=root, env=environ)[0]
        shim = scratch / "shim"
        shim.mkdir()
        dotnet = shim / "dotnet"
        dotnet.write_text("""#!/bin/bash
printf '%s\\n' "$*" >> "$DOTNET_ARGV_LOG"
if [[ "${REQUIRE_MANAGED_DLL:-0}" == 1 && "${1:-}" != */managed/StrataLint.Lean.dll ]]; then
  echo 'unexpected dotnet invocation' >&2
  exit 97
fi
exec "$REAL_DOTNET" "$@"
""")
        dotnet.chmod(0o755)
        environ["REAL_DOTNET"] = shutil.which("dotnet", path=environ["PATH"])
        environ["REAL_MAKE"] = shutil.which("make", path=environ["PATH"])
        dependency_make = shim / "make"
        dependency_make.write_text(
            '#!/bin/bash\nexec "$REAL_MAKE" -o install-tools "$@"\n'
        )
        dependency_make.chmod(0o755)
        environ["PATH"] = str(shim) + os.pathsep + environ["PATH"]
        olean_hashes["before"] = digest(root / OLEAN)

        def case(name, script, extra=None, code=0):
            log = out / (name + ".log")
            argv = out / (name + ".argv")
            argv.write_text("")
            env = dict(environ, DOTNET_ARGV_LOG=str(argv), **(extra or {}))
            _, text = shell(script, root, env, log=log, code=code)
            rows[name] = {"exit": code, "log_sha256": digest(log), "argv_sha256": digest(argv),
                          "dotnet_argv": argv.read_text().splitlines(),
                          "verified": re.findall(r"LEAN_COMPILE_LAYER verified=.*", text)}
            print(f"{name} exit {code}", flush=True)
            return text

        def activate(name, profile_path):
            destination = root / PROFILE
            destination.parent.mkdir(exist_ok=True)
            shutil.copyfile(profile_path, destination)
            env_path = out / (name + ".env")
            env_path.write_text("")
            values = {key: value.format(root=root) for key, value in selection_env.items()}
            case(name, selection, values | {"GITHUB_ENV": str(env_path)})
            line, = env_path.read_text().splitlines()
            key, value = line.split("=", 1)
            require(key == "STRATALINT_LEAN_PRODUCER_DLL", "workflow exported the wrong binding")
            dll = Path(value).resolve(strict=True)
            runtime = dll.parents[1] / BIN
            require(dll.is_relative_to(Path(environ["MISE_DATA_DIR"])), "runtime is outside its private install")
            executable_type = command("file", "-b", runtime, root=root, env=environ)[0]
            require(("Mach-O" in executable_type and "arm64" in executable_type)
                    if native == "macos-arm64" else ("ELF" in executable_type and "ARM aarch64" in executable_type),
                    f"wrong native runtime: {executable_type}")
            profile = tomllib.loads(destination.read_text())["tools"][TOOL]
            rows[name].update(version=profile["version"], asset=profile["platforms"][native],
                              dll_sha256=digest(dll), file=executable_type,
                              provenance=json.loads((runtime.parent / "provenance.json").read_text()))
            return dll, runtime, {key: value, "REQUIRE_MANAGED_DLL": "1"}

        historical_hash = None
        if not args.candidate_only:
            case("old-build", BUILD)
            old_dll = root / OLD / "bin/Release/net10.0" / DLL
            historical_hash = digest(old_dll)
            good = case("old-verify", verify)
            require("roots=4" in good and any(line.startswith("run --project ") for line in rows["old-verify"]["dotnet_argv"]),
                    "historical verifier did not invoke its managed project")
            with parked(root / OLEAN, scratch):
                bad = case("old-bad", verify, code=1)
                require("needs to be rebuilt" in bad, "old verifier did not propagate the missing artifact")
        shutil.move(root / OLD, scratch / "old-project")
        stable = root / SELECTOR
        stable.parent.mkdir()
        shutil.copyfile(payload / "candidate/prepare-dependencies.sh", root / DEPS)
        shutil.copyfile(payload / "candidate/selector.toml", stable)
        stable_digest = digest(stable)
        case("removed-step-verify", verify, {"REQUIRE_MANAGED_DLL": "1"}, code=97)
        require(any(line.startswith("run --project ") for line in rows["removed-step-verify"]["dotnet_argv"]),
                "removing the eager step no longer triggers a source-build request")
        case("removed-step-dependencies", f"bash {DEPS}", {"REQUIRE_MANAGED_DLL": "1"}, code=2)
        require(any(line.startswith("run --project ") for line in rows["removed-step-dependencies"]["dotnet_argv"]),
                "dependency preparation no longer triggers a source-build request")
        profile = payload / "candidate/profile.toml"
        dll, runtime, selected = activate("select", profile)
        good = case("new-verify", verify, selected)
        require("roots=4" in good, "candidate verifier did not check four roots")
        with parked(root / OLEAN, scratch):
            bad = case("new-bad", verify, selected, code=1)
            require("needs to be rebuilt" in bad, "candidate verifier did not propagate the missing artifact")
        if not args.candidate_only:
            require(rows["new-verify"]["verified"] == rows["old-verify"]["verified"], "verified output differs")
        require(any(line.startswith(str(dll) + " with-cache-reader ") for line in rows["new-verify"]["dotnet_argv"]),
                "the literal consumer did not execute the selected managed reader")

        previous, previous_runtime, rolled_back = activate("rollback", payload / "candidate/rollback.toml")
        require(previous != dll, "rollback resolved the same installation")
        old_refusal = case("rollback-binary-selector-refusal",
                           shlex.join([str(previous_runtime), "managed-lean-path"]), code=2)
        require("Usage:" in old_refusal, "the earlier binary did not refuse the selector command")
        case("rollback-verify", verify, rolled_back)
        require(rows["rollback-verify"]["verified"] == rows["new-verify"]["verified"], "rollback output differs")
        _, _, restored = activate("restore", profile)
        case("restore-verify", verify, restored)
        require(rows["restore-verify"]["verified"] == rows["new-verify"]["verified"], "restored output differs")
        require(digest(stable) == stable_digest, "the payload rollback changed the selector pin")
        paired = [runtime, "--host-root", root, "verify-compile-layer", "--artifacts", scratch / "lean-compile"]
        paired_call = seed_verify if independent else shlex.join(map(str, paired))
        result = case("paired-independent-reader", paired_call, {"REQUIRE_MANAGED_DLL": "1"})
        require(f"source={sha} roots=4" in result, "independent reader did not verify the paired host")
        invalid = paired_call + " --target " + shlex.quote(MODULE + ".Missing")
        result = case("paired-invalid-source", invalid, {"REQUIRE_MANAGED_DLL": "1"}, code=1)
        require("unknown Lean modules" in result, "independent reader did not reject the invalid target")

        # The literal historical shell and the current aggregate-owned consumer
        # both have explicit missing-tree boundaries on a retired host.
        with parked(root / "tools", scratch), parked(root / PIN, scratch):
            case("retired-old-build", BUILD, code=2)
            case("retired-old-consumer", verify, code=2)
            _, runtime, selected = activate("retired-select", profile)
            case("retired-original-consumer", verify, selected, code=2)
            require(not (root / "tools").exists(), "the selection accessed or recreated the aggregate tree")
            command("git", "rm", "--cached", "-q", PIN, root=root, env=environ)
            command("git", "-c", "user.name=Compiler CI", "-c", "user.email=compiler-ci@invalid",
                    "commit", "-qm", "Retire the aggregate pin from the fixture", root=root, env=environ)
            retired_sha = command("git", "rev-parse", "HEAD", root=root, env=environ)[0]
            call = [runtime, "--host-root", root, "verify-compile-layer", "--artifacts", scratch / "lean-compile"]
            try:
                result = case("retired-component-consumer", shlex.join(map(str, call)), selected)
                require(f"source={retired_sha} roots=4" in result, "retired component did not verify the real fixture")
                require(not (root / OLD).exists(), "retired consumer restored the C# project")
            finally:
                if (root / "tools").exists():
                    (root / "tools").rename(scratch / "component-workspace-tools")
        olean_hashes["after"] = digest(root / OLEAN)
        require(olean_hashes["before"] == olean_hashes["after"], "verifier rewrote the inspected olean")
        (out / "receipt.json").write_text(json.dumps(dict(
            native=native, lane=config["lane"], base=config["base"], head=config["head"],
            fixture=sha, retired_fixture=retired_sha, aggregate=pin, historical_dll_sha256=historical_hash,
            olean_sha256=olean_hashes, identity=identity, results=rows), indent=2) + "\n")


if __name__ == "__main__":
    main()
