#!/opt/homebrew/bin/python3
"""Compare real cache admission and Inspector utility requests in a small checkout."""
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
import tarfile
import tempfile
import tomllib

from lake_fixture import prepare_dependency, record

PIN = Path("Meta/tools-release.json")
PROJECT = Path("tools/StrataLint.Lean")
TOOL = "http:trureturing-compiled-judge-runtime"
DLL = "StrataLint.Lean.dll"
BUILD = "make -C tools dotnet DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj"
REPORT_ROOT = "D5.S0.Rewriting.TalmageListReversalRefutation"
TRACKED_LEAN = "src/D5Checks/CompareLocalDecls.lean"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def shell(script, **kwargs):
    return subprocess.run(["bash", "-eo", "pipefail", "-c", script], **kwargs)


def step(workflow, name):
    part = workflow.split(f"      - name: {name}\n", 1)[1].split("\n      - ", 1)[0]
    header, body = part.split("        run: |\n", 1)
    env = {}
    if "        env:\n" in header:
        for row in header.split("        env:\n", 1)[1].splitlines():
            key, value = row.strip().split(": ", 1)
            env[key] = value.strip('"')
    return env, "\n".join(line[10:] for line in body.splitlines())


@contextmanager
def parked(path, scratch):
    dest = scratch / ("parked-" + path.name)
    path.rename(dest)
    try:
        yield
        require(not path.exists(), f"consumer recreated {path}")
    finally:
        dest.rename(path)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("payload", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--archives", type=Path)
    p.add_argument("--packages", type=Path)
    args = p.parse_args()
    payload, out = args.payload.resolve(), args.out.resolve()
    config_path = payload / "config.json"
    plan = json.loads((config_path if config_path.exists() else payload / "plan.json").read_bytes())
    out.mkdir(parents=True, exist_ok=True)
    native = {"Darwin": "macos-arm64", "Linux": "linux-arm64"}[platform.system()]
    require(platform.machine() in {"arm64", "aarch64"} and os.environ.get("REPLAY_PLATFORM", native) == native,
            "a matching native ARM64 runner is required")
    workflow = (payload / "candidate.yml").read_text()
    selector_env, selector = step(workflow, "Select the published StrataLint.Lean assembly")
    historical = (payload / "historical-workflow.yml").read_text()
    require(f"        run: {BUILD}\n" in historical, "historical project build changed")
    results = {}

    with tempfile.TemporaryDirectory(dir=out, prefix="host-") as directory:
        scratch = Path(directory)
        root = scratch / "checkout"
        root.mkdir()
        with tarfile.open(payload / "baseline.tar") as archive:
            archive.extractall(root, filter="data")
        baseline = (root / ".github/workflows/lean-analysis-fixtures.yml").read_text()
        require(f"        run: {BUILD}\n" in baseline and BUILD not in workflow, "wrong workflow step")
        for name in ("MISE_DATA_DIR", "MISE_CACHE_DIR", "MISE_STATE_DIR", "NUGET_PACKAGES",
                     "DOTNET_CLI_HOME", "XDG_CACHE_HOME", "XDG_STATE_HOME", "TMPDIR", "LAKE_CACHE_DIR"):
            folder = scratch / name.lower()
            folder.mkdir()
            os.environ[name] = str(folder)
        os.environ.update(MISE_YES="1", MISE_AUTO_INSTALL="0", RUNNER_TEMP=str(scratch),
                          GITHUB_WORKSPACE=str(root), STRATALINT_ACCEPT_COLD_BUILD="1",
                          STRATALINT_CACHE_WRITES="false", LAKE_ARTIFACT_CACHE="false", LAKE_RESTORE_ARTIFACTS="false",
                          DOTNET_CLI_TELEMETRY_OPTOUT="1", DOTNET_CLI_USE_MSBUILD_SERVER="0",
                          MSBUILDDISABLENODEREUSE="1", PYTHONDONTWRITEBYTECODE="1")
        os.environ.pop("STRATALINT_LEAN_PRODUCER_DLL", None)
        env = os.environ.copy()
        real = shutil.which("dotnet")
        require(real is not None, "missing pinned .NET SDK")
        shim = scratch / "bin"
        shim.mkdir()
        trace = shim / "dotnet"
        trace.write_text("""#!/usr/bin/env python3
import json, os, sys
with open(os.environ["DOTNET_ARGV_LOG"], "a") as log:
    print(json.dumps(sys.argv[1:]), file=log)
if os.environ.get("ONLY_SELECTED_DLL") and sys.argv[1:2] != [os.environ["ONLY_SELECTED_DLL"]]:
    print("unexpected dotnet entry", file=sys.stderr)
    raise SystemExit(97)
os.execv(os.environ["REAL_DOTNET"], [os.environ["REAL_DOTNET"], *sys.argv[1:]])
""")
        trace.chmod(0o755)
        env.update(PATH=str(shim) + os.pathsep + env["PATH"], REAL_DOTNET=real)

        def act(name, script, code=0, extra=None):
            argv = out / (name + ".argv.jsonl")
            argv.write_text("")
            run = shell(script, cwd=root, env=env | {"DOTNET_ARGV_LOG": str(argv)} | (extra or {}),
                        capture_output=True, timeout=1800)
            stdout, stderr = out / (name + ".stdout"), out / (name + ".stderr")
            stdout.write_bytes(run.stdout)
            stderr.write_bytes(run.stderr)
            require(run.returncode == code, f"{name}: exit {run.returncode}, expected {code}\n"
                    + (run.stdout + run.stderr).decode(errors="replace")[-6500:])
            results[name] = dict(exit=code, argv=[json.loads(row) for row in argv.read_text().splitlines()],
                                 files={p.name: digest(p) for p in (argv, stdout, stderr)})
            print(name, code, flush=True)
            return run.stdout

        pin = json.loads((root / PIN).read_bytes())
        profile = root / plan["profile"]
        profile.parent.mkdir(exist_ok=True)
        shutil.copyfile(payload / "profile.toml", profile)
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        record(root, "Track the source-bound analysis replay inputs")
        fixture = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        sdk = act("sdk", "dotnet --version").decode().strip()
        require(sdk == json.loads((root / "global.json").read_bytes())["sdk"]["version"], "wrong .NET SDK")
        act("clean-build", BUILD, 2)

        def activate(name, source="profile.toml"):
            shutil.copyfile(payload / source, profile)
            assignment = out / (name + ".env")
            assignment.write_bytes(b"")
            values = {k: v.replace("${{ github.workspace }}", str(root)) for k, v in selector_env.items()}
            act(name, selector, extra=values | {"GITHUB_ENV": str(assignment)})
            key, value = assignment.read_text().strip().split("=", 1)
            require(key == "STRATALINT_LEAN_PRODUCER_DLL", "unexpected exported environment")
            dll = Path(value).resolve(strict=True)
            runtime = dll.parents[1] / TOOL.removeprefix("http:")
            kind = subprocess.check_output(["file", "-b", runtime], text=True)
            require(("Mach-O" in kind and "arm64" in kind) if native == "macos-arm64"
                    else ("ELF" in kind and "aarch64" in kind), f"unexpected runtime architecture {kind}")
            selected = tomllib.loads(profile.read_text())["tools"][TOOL]
            require(dll.is_relative_to(Path(env["MISE_DATA_DIR"])), "resolution escaped the private install")
            results[name].update(version=selected["version"], dll_sha256=digest(dll), architecture=kind.strip(),
                                 provenance=json.loads((runtime.parent / "provenance.json").read_bytes()))
            return dll, {key: value, "ONLY_SELECTED_DLL": value}

        selected_dll, selected = activate("clean-select")
        require(not (root / "tools").exists(), "selector created aggregate files")
        utility = "lean-utility-input --with-scope --targets " + REPORT_ROOT
        direct = shlex.join(("dotnet", str(selected_dll)))
        act("clean-pinned-cli", direct + " " + utility, 2, selected)
        require(pin["sha256"] + ".tar.gz" in (out / "clean-pinned-cli.stderr").read_text(),
                "pin-bearing checkout failed at a different boundary")
        act("retire-fixture-pin", "git rm -q -- " + str(PIN))
        try:
            preinstall_cli = act("clean-cli", direct + " " + utility, extra=selected)
        finally:
            act("restore-fixture-pin", "git restore --source=HEAD --staged --worktree -- " + str(PIN))
        cache = shlex.join(("bash", "tools/scripts/worktree/lean-cache-run.sh"))
        act("clean-aggregate-consumer", cache + " -- true", 127, selected)

        archive = (args.archives.resolve() if args.archives else scratch) / (pin["sha256"] + ".tar.gz")
        if not archive.exists():
            url = ("https://github.com/the-omega-institute/trureturing-tools/releases/download/"
                   + pin["version"] + "/trureturing-tools.tar.gz")
            act("download-aggregate", shlex.join(("curl", "-fsSL", url, "-o", str(archive))))
        require(digest(archive) == pin["sha256"], "aggregate digest differs")
        act("bootstrap", shlex.join(("python3", "-I", "-B", ".github/scripts/install-tools.py", "--archive", str(archive))))
        require((root / "tools/.release-sha256").read_text().strip() == pin["sha256"], "wrong installed aggregate")
        act("old-build", BUILD)
        legacy = root / PROJECT / "bin/Release/net10.0" / DLL
        old_hash = digest(legacy)
        entry_code = ("import sys; sys.path.insert(0,'tools/lean-inspector'); import build_inputs; "
                      "import scoped; print(build_inputs.prepare_producer()); "
                      "entry=scoped.Entry('.', '.', '"
                      + str(out) + "',driver='direct'); entry.provision(); "
                      "entry.phase('utility', ['dotnet',entry.producer,'lean-utility-input',"
                      "'--with-scope','--targets',sys.argv[1]])")
        inspector = shlex.join(("python3", "-B", "-c", entry_code, REPORT_ROOT))

        def inspector_case(label, override=None):
            act(label, inspector, extra=override)
            result = (out / "utility.stdout.log").read_bytes()
            require(len(result.splitlines()) == 2 and all(isinstance(json.loads(s), list)
                                                         for s in result.splitlines()), "invalid Inspector output")
            (out / (label + ".utility.jsonl")).write_bytes(result)
            results[label]["files"][label + ".utility.jsonl"] = digest(out / (label + ".utility.jsonl"))
            return result

        original_utility = inspector_case("old-inspector")
        obligation, scope = (json.loads(line) for line in original_utility.splitlines())
        source_path = REPORT_ROOT.replace(".", "/") + ".lean"
        require(len(obligation) == 1 and obligation[0]["modulePath"] == source_path
                and obligation[0]["claimSourceSha256"] == "sha256:" + digest(root / source_path),
                "the tracked fixture produced no bound utility obligation")
        require(scope == [{"inputModules": [REPORT_ROOT], "modulePath": source_path}],
                "the tracked fixture produced a different utility scope")
        require(preinstall_cli == original_utility, "Inspector utility documents differ")
        missing = utility.replace(REPORT_ROOT, "D5.AbsentAnalysisReplay")
        old_cli = shlex.join(("dotnet", str(legacy)))
        act("old-bad-utility", old_cli + " " + missing, 2)
        # A pinned real package workspace allows the cache owner to perform its normal admission.
        (root / ".lake/packages").mkdir(parents=True)
        local_packages = args.packages.resolve() if args.packages else None
        for package in json.loads((root / "Reg/lake-manifest.json").read_bytes())["packages"]:
            if package["type"] == "git":
                prepare_dependency(root, package, local_packages)
        tool = "http:trureturing-interface-inventory"
        reg_profile = root / ".config/mise/conf.d"
        reg_env = dict(MISE_OVERRIDE_CONFIG_FILENAMES="reg-interface.toml",
                       MISE_CEILING_PATHS=str(root / ".config/mise"), MISE_TRUSTED_CONFIG_PATHS=str(reg_profile))
        prefix = ("mise", "-C", str(reg_profile))
        act("install-reg-interface", shlex.join((*prefix, "install", tool)), extra=reg_env)
        for key, binary in (("TRURETURING_INTERFACE_INVENTORY", "trureturing-interface-inventory"),
                            ("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest")):
            env[key] = act(binary, shlex.join((*prefix, "which", binary, "--tool", tool)), extra=reg_env).decode().strip()
        # Real cache-reader command with a repository-tracked input and pinned Lake.
        compile_one = cache + " lake --log-level=error build +D5Checks.CompareLocalDecls:olean"
        olean = root / ".lake/build/lib/lean/D5Checks/CompareLocalDecls.olean"

        def cache_case(label, override=None):
            raw = act(label, compile_one, extra=override)
            receipts = [json.loads(line.removeprefix(b"LEAN_CACHE ")) for line in raw.splitlines()
                        if line.startswith(b"LEAN_CACHE ")]
            require(len(receipts) == 1 and receipts[0]["status"] == "ready", "cache admission was absent")
            results[label].update(cache=receipts[0], olean_sha256=digest(olean))
            require(any("with-cache-reader" in call for call in results[label]["argv"]), "missing managed cache reader")

        cache_case("old-cache-cold")
        cache_case("old-cache")
        missing_lean = cache + " lake --log-level=error build +D5Checks.AbsentAnalysisReplay:olean"
        act("old-bad-cache", missing_lean, 1)
        with parked(root / PROJECT / "bin", scratch):
            active_dll, active = activate("select")
            require(active_dll == selected_dll, "clean and installed selector paths differ")
            require(inspector_case("new-inspector", active) == original_utility, "selected Inspector output differs")
            act("new-bad-utility", direct + " " + missing, 2, active)
            require((out / "old-bad-utility.stderr").read_bytes() == (out / "new-bad-utility.stderr").read_bytes(),
                    "bad utility diagnostic differs")
            cache_case("new-cache", active)
            act("new-bad-cache", missing_lean, 1, active)
            require((out / "old-bad-cache.stderr").read_bytes() == (out / "new-bad-cache.stderr").read_bytes(),
                    "bad cache request diagnostic differs")
            act("invalid-binding", compile_one, 2, {"STRATALINT_LEAN_PRODUCER_DLL": "relative.dll"})
            previous, older = activate("profile-rollback", "rollback.toml")
            require(previous != active_dll, "rollback used the same installation")
            require(inspector_case("profile-rollback-inspector", older) == original_utility,
                    "previous published profile changed Inspector output")
            cache_case("profile-rollback-cache", older)
            activate("profile-restore")
        # The analysis-only rollback restores the literal prior step on the same installed tree.
        act("workflow-rollback-build", BUILD)
        cache_case("workflow-rollback-cache")
        for label in ("new-cache", "profile-rollback-cache", "workflow-rollback-cache"):
            require(results[label]["olean_sha256"] == results["old-cache"]["olean_sha256"],
                    "scoped Lake artifacts differ")
            require(results[label]["cache"] == results["old-cache"]["cache"],
                    "warm cache admission receipts differ")
        require(Path(root / TRACKED_LEAN).is_file(), "the tracked input is missing")
        identity = {key: os.environ.get(var) for key, var in (("source", "GITHUB_SHA"),
                    ("workflow", "GITHUB_WORKFLOW_SHA"), ("run", "GITHUB_RUN_ID"), ("attempt", "GITHUB_RUN_ATTEMPT"))}
        receipt = dict(lane=plan["lane"], base=plan["base"], head=plan["head"], rollback=plan["rollback"],
                       native=native, identity=identity, fixture=fixture, sdk=sdk, aggregate=pin,
                       historical_dll_sha256=old_hash, tracked_lean_sha256=digest(root / TRACKED_LEAN), results=results)
        (out / "receipt.tmp").write_text(json.dumps(receipt, indent=2) + "\n")
        (out / "receipt.tmp").replace(out / "receipt.json")


if __name__ == "__main__":
    main()
