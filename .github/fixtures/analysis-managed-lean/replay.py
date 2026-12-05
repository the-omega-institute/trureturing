"""Compare the original source build and the exact workflow selector on a small real Lake package."""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import posixpath
import shlex
import shutil
import subprocess
import tarfile
import tempfile
import tomllib

BINDING = "STRATALINT_LEAN_PRODUCER_DLL"
TOOL = "http:trureturing-compiled-judge-runtime"
BIN = TOOL.removeprefix("http:")
STEP = "Select the published StrataLint.Lean assembly"
TRACKED = Path("src/D5Checks/CompareLocalDecls.lean")
REPORT = "D5.S0.Rewriting.TalmageListReversalRefutation"
SOURCE_BIN = Path("tools/StrataLint.Lean/bin")
MODULE = "D5Checks.CompareLocalDecls"
CACHE = "bash tools/scripts/worktree/lean-cache-run.sh lake --log-level=error build "
INSPECTOR = """
import sys
from pathlib import Path
sys.path.insert(0, 'tools/lean-inspector')
import build_inputs
import scoped
entry = scoped.Entry('.', sys.argv[2], sys.argv[2], driver='direct')
entry.producer = build_inputs.prepare_producer()
entry.provision()
out = entry.phase('utility', ['dotnet', entry.producer, 'lean-utility-input',
                              '--with-scope', '--targets', sys.argv[1]])
print(out.read_text(), end='')
"""


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def step(workflow, name):
    body = workflow.split(f"      - name: {name}\n", 1)[1].split("\n      - ", 1)[0]
    header, shell = body.split("        run: |\n", 1)
    env = dict(line.strip().split(": ", 1) for line in header.split("        env:\n", 1)[1].splitlines())
    return {key: value.strip('"') for key, value in env.items()}, "\n".join(line[10:] for line in shell.splitlines())


@contextmanager
def parked(path, temp):
    target = temp / ("parked-" + path.name)
    path.rename(target)
    try:
        yield
        require(not path.exists(), f"The caller rebuilt {path}")
    finally:
        target.rename(path)



def local_workspaces(root, temp):
    """Write the small workspace shape used by the real cache reader."""
    dependency = temp / "mathlib"
    dependency.mkdir()
    (dependency / "lakefile.toml").write_text('name = "mathlib"\n[[lean_lib]]\nname = "Mathlib"\n')
    (dependency / "Mathlib.lean").write_text("def analysisReplayBoundary : Nat := 220\n")
    # A local Git pin makes Lake materialize a real dependency without importing Mathlib.
    record = ("git -c user.name=Replay -c user.email=replay@invalid commit -qm fixture")
    revision = subprocess.check_output(
        ["bash", "-e", "-c", "git init -q && git add . && " + record + " && git rev-parse HEAD"],
        cwd=dependency, text=True).strip()
    (root / "lakefile.toml").write_text(f'''name = "trureturing"
[[require]]
name = "mathlib"
git = "{dependency.as_uri()}"
rev = "{revision}"
[[lean_lib]]
name = "D5Checks"
srcDir = "src"
''')
    configs = {
        "tools/lean-inspector-interface/lakefile.toml": '''name = "leanInspectorInterface"
packagesDir = "../../.lake/packages"
[[require]]
name = "trureturing"
path = "../.."
''',
        "tools/lean-inspector/lakefile.lean": '''import Lake
open Lake DSL
package leanInspector where
  packagesDir := "../../.lake/packages"
require trureturing from "../.."
require leanInspectorInterface from "../lean-inspector-interface"
''',
        "Reg/lakefile.toml": '''name = "reg"
packagesDir = "../.lake/packages"
[[require]]
name = "trureturing"
path = ".."
[[require]]
name = "leanInspectorInterface"
path = "../tools/lean-inspector-interface"
''',
        "tools/lean-inspector-reg/lakefile.toml": '''name = "regInspector"
packagesDir = "../../.lake/packages"
[[require]]
name = "reg"
path = "../../Reg"
[[require]]
name = "leanInspector"
path = "../lean-inspector"
''',
    }
    for name, content in configs.items():
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("payload", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--nuget-cache", type=Path, help="Existing read-only NuGet package seeds")
    args = p.parse_args()
    payload, out = args.payload.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    (out / "receipt.json").unlink(missing_ok=True)
    plan_path = payload / "config.json"
    plan = json.loads((plan_path if plan_path.exists() else payload / "plan.json").read_bytes())
    native = {"Darwin": "macos-arm64", "Linux": "linux-arm64"}[platform.system()]
    require(platform.machine() in {"arm64", "aarch64"} and os.environ.get("REPLAY_PLATFORM", native) == native,
            "A matching physical ARM64 host is required")
    workflow = (payload / "candidate.yml").read_text()
    workflow_env, selector = step(workflow, STEP)
    historical = payload / "historical-workflow.yml"
    require(digest(historical) == plan["historical"]["workflow_sha256"], "Wrong historical workflow bytes")
    original_step = historical.read_text().split("      - name: Build the candidate cache owner with locked dependencies\n", 1)[1]
    build = original_step.splitlines()[0].removeprefix("        run: ")
    require(build.startswith("make -C tools dotnet DOTNET_PROJECT="), "Wrong original build")
    assert digest(payload / "fixture.tar.gz") == plan["fixture"]["sha256"]
    results = {}

    with tempfile.TemporaryDirectory(prefix="r-", dir=out.parent) as job:
        temp = Path(job).resolve()
        root = temp / "src"
        root.mkdir()
        with tarfile.open(payload / "fixture.tar.gz") as package:
            package.extractall(root, filter="data")
        variables = {name: str(temp / name.lower()) for name in
                     ("MISE_DATA_DIR", "MISE_CACHE_DIR", "MISE_STATE_DIR", "NUGET_PACKAGES",
                      "DOTNET_CLI_HOME", "XDG_CACHE_HOME", "XDG_STATE_HOME", "TMPDIR", "LAKE_CACHE_DIR")}
        for path in variables.values():
            Path(path).mkdir()
        if args.nuget_cache:
            for package in args.nuget_cache.resolve(strict=True).iterdir():
                if package.is_dir():
                    (Path(variables["NUGET_PACKAGES"]) / package.name).symlink_to(package)
        env = os.environ | variables | {
            "MISE_YES": "1", "MISE_AUTO_INSTALL": "0", "RUNNER_TEMP": str(temp),
            "GITHUB_WORKSPACE": str(root), "STRATALINT_ACCEPT_COLD_BUILD": "1",
            "STRATALINT_CACHE_WRITES": "false", "LAKE_ARTIFACT_CACHE": "false",
            "LAKE_RESTORE_ARTIFACTS": "false", "DOTNET_CLI_TELEMETRY_OPTOUT": "1",
            "DOTNET_EnableDiagnostics": "0", "DOTNET_CLI_USE_MSBUILD_SERVER": "0",
            "MSBUILDDISABLENODEREUSE": "1", "PYTHONDONTWRITEBYTECODE": "1",
        }
        env.pop(BINDING, None)
        real = shutil.which("dotnet")
        require(real is not None, "Missing pinned .NET SDK")
        shim = temp / "bin"
        shim.mkdir()
        trace = shim / "dotnet"
        trace.write_text("""#!/usr/bin/env python3
import json, os, sys
with open(os.environ['DOTNET_ARGV_LOG'], 'a') as log:
    print(json.dumps(sys.argv[1:]), file=log)
expected = os.environ.get('REPLAY_ONLY_DLL')
if expected and sys.argv[1:2] != [expected]:
    print('Unexpected source-build entry: ' + repr(sys.argv[1:]), file=sys.stderr)
    raise SystemExit(97)
os.execv(os.environ['REAL_DOTNET'], [os.environ['REAL_DOTNET'], *sys.argv[1:]])
""")
        trace.chmod(0o755)
        env.update(PATH=str(shim) + os.pathsep + env["PATH"], REAL_DOTNET=real)
        select_env = {key: value.replace("${{ github.workspace }}", str(root))
                      for key, value in workflow_env.items()}

        def act(name, command, code=0, extra=None):
            argv = out / (name + ".argv.jsonl")
            argv.write_text("")
            response = subprocess.run(("bash", "-eo", "pipefail", "-c", command), cwd=root,
                                      env=env | {"DOTNET_ARGV_LOG": str(argv)} | (extra or {}),
                                      capture_output=True, timeout=1200)
            stdout, stderr = out / (name + ".stdout"), out / (name + ".stderr")
            stdout.write_bytes(response.stdout)
            stderr.write_bytes(response.stderr)
            require(response.returncode == code, f"{name}: exit {response.returncode}, expected {code}\n"
                    + (response.stdout + response.stderr).decode(errors="replace")[-5000:])
            calls = [json.loads(row) for row in argv.read_text().splitlines()]
            results[name] = dict(exit=code, argv=calls, files={p.name: digest(p) for p in (argv, stdout, stderr)})
            print(name, code, flush=True)
            return response

        local_workspaces(root, temp)
        profiles = [root / "Meta" / part / "mise.toml" for part in
                    ("analysis-managed-lean", "analysis-managed-lean-selector")]
        for profile in profiles:
            profile.parent.mkdir()
            shutil.copyfile(payload / "profile.toml", profile)
        act("lake-manifest", "lake update && lake -d tools/lean-inspector-interface update && "
            "lake -d Reg update && lake -d tools/lean-inspector update && lake -d tools/lean-inspector-reg update")
        manifest = root / "tools/lean-inspector-reg/lake-manifest.json"
        data = json.loads(manifest.read_bytes())
        for entry in data["packages"]:
            if entry["type"] == "path":
                entry["dir"] = posixpath.normpath(entry["dir"])
        manifest.write_text(json.dumps(data) + "\n")
        act("fixture-git", 'git init -q && git add . && git -c user.name=Replay -c user.email=replay@invalid commit -qm fixture')
        sdk = act("sdk", "dotnet --version").stdout.decode().strip()
        require(sdk == json.loads((root / "global.json").read_bytes())["sdk"]["version"], "Wrong .NET SDK")
        act("source-build", build)
        source_dll = str(root / SOURCE_BIN / "Release/net10.0/StrataLint.Lean.dll")
        source_binding = {BINDING: source_dll}
        olean = root / ".lake/build/lib/lean/D5Checks/CompareLocalDecls.olean"

        def cache_case(name, binding=None):
            response = act(name, CACHE + f"+{MODULE}:olean", extra=binding)
            receipts = [json.loads(line.removeprefix("LEAN_CACHE "))
                        for line in response.stdout.decode().splitlines() if line.startswith("LEAN_CACHE ")]
            require(len(receipts) == 1 and receipts[0]["status"] == "ready", "No real cache admission receipt")
            require(any("with-cache-reader" in argv for argv in results[name]["argv"]), "Cache reader was bypassed")
            results[name].update(cache=receipts[0], olean_sha256=digest(olean))

        def inspector_case(name, binding):
            logs = out / (name + "-phases")
            logs.mkdir(exist_ok=True)
            response = act(name, shlex.join(("python3", "-B", "-c", INSPECTOR, REPORT, str(logs))), extra=binding)
            utility, scope = [json.loads(line) for line in response.stdout.splitlines()]
            report = REPORT.replace(".", "/") + ".lean"
            require(len(utility) == 1 and utility[0]["modulePath"] == report
                    and utility[0]["claimSourceSha256"] == "sha256:" + digest(root / report),
                    "Wrong real Inspector utility obligation")
            require(scope == [{"inputModules": [REPORT], "modulePath": report}], "Wrong Inspector scope")
            return response.stdout

        def failures(prefix, binding):
            cache = act(prefix + "-bad-cache", CACHE + "+D5Checks.AbsentAnalysisReplay:olean", 1, binding)
            utility = act(prefix + "-bad-utility", shlex.join(("dotnet", binding[BINDING],
                          "lean-utility-input", "--with-scope", "--targets", "D5.AbsentAnalysisReplay")), 2, binding).stderr
            require(b"D5Checks.AbsentAnalysisReplay" in cache.stdout and b"no such file or directory" in cache.stdout
                    and b"error: build failed" in cache.stderr
                    and b"LEAN_UTILITY_INPUT_INVALID" in utility, "Wrong developer diagnostics")
            return cache.stdout, cache.stderr, utility

        def activate(name, code=0):
            assignment = out / (name + ".env")
            assignment.write_bytes(b"")
            response = act(name, selector, code, select_env | {"GITHUB_ENV": str(assignment)})
            results[name]["files"][assignment.name] = digest(assignment)
            if code:
                require(not assignment.read_bytes(), "Failed selection exported a binding")
                return response
            key, path = assignment.read_text().rstrip("\n").split("=", 1)
            dll = Path(path)
            require(key == BINDING and dll.is_absolute() and dll.is_relative_to(Path(env["MISE_DATA_DIR"])),
                    "Workflow emitted an unexpected binding")
            version = tomllib.loads(profiles[0].read_text())["tools"][TOOL]["version"]
            require(f"Using published StrataLint.Lean from {version}".encode() in response.stdout,
                    "Workflow reported the wrong release")
            results[name].update(version=version, dll_sha256=digest(dll))
            return {BINDING: path, "REPLAY_ONLY_DLL": path}

        cache_case("source-cache-cold")
        cache_case("source-cache")
        old_utility = inspector_case("source-inspector", source_binding)
        old_errors = failures("source", source_binding)
        with parked(root / SOURCE_BIN, temp):
            current = activate("select")
            cache_case("selected-cache", current)
            require(inspector_case("selected-inspector", current) == old_utility, "Inspector output changed")
            require(failures("selected", current) == old_errors, "Developer diagnostics changed")

            runtime = Path(act("runtime-location", shlex.join(("mise", "-C", str(profiles[0].parent),
                           "which", BIN, "--tool", TOOL)), extra=select_env).stdout.decode().strip())
            kind = act("runtime-architecture", shlex.join(("file", "-b", str(runtime)))).stdout.decode()
            require(("Mach-O" in kind and "arm64" in kind) if native == "macos-arm64"
                    else ("ELF" in kind and "aarch64" in kind), f"Wrong runtime architecture {kind}")
            missing = Path(current[BINDING]).with_suffix(".deps.json")
            with parked(missing, temp):
                negative = activate("selector-rejects-incomplete", 1)
                require(missing.name.encode() in negative.stderr, "Missing component's diagnostic was lost")

            shutil.copyfile(payload / "rollback.toml", profiles[0])
            previous = activate("payload-rollback")
            require(previous[BINDING] != current[BINDING], "Rollback selected the same installation")
            cache_case("rollback-cache", previous)
            require(inspector_case("rollback-inspector", previous) == old_utility, "Rollback Inspector output changed")

            shutil.copyfile(payload / "profile.toml", profiles[0])
            restored = activate("payload-restore")
            require(restored == current, "Restoration selected a different path")
            cache_case("restored-cache", restored)
            require(inspector_case("restored-inspector", restored) == old_utility, "Restored Inspector output changed")
        for label in ("selected-cache", "rollback-cache", "restored-cache"):
            require(all(results[label][key] == results["source-cache"][key] for key in ("cache", "olean_sha256")),
                    f"{label} differs from the source build receipt")
        identity = {key: os.environ.get(var) for key, var in (("source", "GITHUB_SHA"),
                    ("workflow", "GITHUB_WORKFLOW_SHA"), ("run", "GITHUB_RUN_ID"), ("attempt", "GITHUB_RUN_ATTEMPT"))}
        receipt = {key: plan[key] for key in ("lane", "parent", "source", "head", "rollback", "restored",
                   "fixture", "historical")}
        receipt.update(native=native, sdk=sdk, identity=identity, architecture=kind.strip(),
                       tracked_lean_sha256=digest(root / TRACKED), results=results)
        (out / "receipt.tmp").write_text(json.dumps(receipt, indent=2) + "\n")
        (out / "receipt.tmp").replace(out / "receipt.json")


if __name__ == "__main__":
    main()
