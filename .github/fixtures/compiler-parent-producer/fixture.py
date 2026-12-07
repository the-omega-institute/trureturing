"""Run the rendered shell steps with authentic Git checkouts, parent bytes, and released programs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile
import tomllib
import zipfile

from render import (FALLBACK, GROUP, HAS_LOCK, INSTALL, INSTALL_PRECONDITION, LOCK, MANAGED, PRODUCER, PROFILE,
                    RUNTIME, SELECTOR, TOOL, WORKFLOW, block, body, release_profile, require)

DLL = "StrataLint.Lean.dll"
APP = "trureturing-compiler-publication"
RUNTIME_APP = "trureturing-compiled-judge-runtime"
RUNTIME_TOOL = "http:" + RUNTIME_APP
SOURCE_PATH = "D5/S0/Rewriting/TalmageListReversalRefutation.lean"
UNKNOWN = "usage: trureturing-compiler-publication checkout|environment|recheck|release|compiler"
FALLBACK_CONDITION = f"if: {FALLBACK} && (inputs.kind == 'report' || hashFiles('Meta/tools-release.json') != '')"


def git(folder, *args):
    return subprocess.check_output(["git", "-C", folder, *args])


def show(folder, revision, path):
    return git(folder, "show", f"{revision}:{path}")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def download(url, path):
    subprocess.run(["curl", "-fsSL", "--retry", "3", "--proto", "=https", url, "-o", path], check=True)


def stream_digest(stream):
    with stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main(plan_path, repo, archive, out, dev_binary=None):
    require(not out.exists(), f"Use a new receipt directory: {out}")
    out.mkdir(parents=True)
    plan = json.loads(plan_path.read_bytes())
    identity = ("historical", "retired", "original", "head", "withdrawn", "restored")
    for label in identity:
        require(git(repo, "rev-parse", f"{plan[label]}^{{commit}}").decode().strip() == plan[label], label)
    require(digest(archive) == plan["artifact_sha256"], "Parent artifact digest differs")
    before = show(repo, plan["base"], PROFILE)
    after = release_profile(plan["release"]).encode()
    workflow = {label: show(repo, plan[label], WORKFLOW).decode()
                for label in ("original", "head", "withdrawn", "restored")}
    require(workflow["head"] == workflow["withdrawn"] == workflow["restored"], "Rollback changed worker behavior")
    for label, pin in (("original", before), ("head", after), ("withdrawn", before), ("restored", after)):
        require(show(repo, plan[label], PROFILE) == pin, f"Wrong {label} producer pin")
    require(git(repo, "rev-parse", f"{plan['head']}^{{tree}}") ==
            git(repo, "rev-parse", f"{plan['restored']}^{{tree}}"), "Restored tree differs")
    require(git(repo, "diff-tree", "-r", "--name-only", plan["head"], plan["withdrawn"]).decode().splitlines()
            == [PROFILE], "Withdrawal changes paths outside the component pin")

    host_platform = {"Darwin": "macos-arm64", "Linux": "linux-arm64"}[platform.system()]
    require(platform.machine() in ("arm64", "aarch64"), "Expected a native ARM64 runner")
    require(os.environ.get("REPLAY_PLATFORM", host_platform) == host_platform, "Wrong runner")
    steps = {label: block(content, "name: " + PRODUCER) for label, content in workflow.items()}
    fallback = block(workflow["head"], FALLBACK_CONDITION)
    managed = block(workflow["head"], "name: " + MANAGED)
    require(body(block(workflow["original"], "if: " + FALLBACK)) == body(fallback),
            "Historical Make and report fallback have different shell bodies")
    require(f"        if: {GROUP}\n" in steps["head"]
            and f"        if: {GROUP} && steps.producer.outputs.ready != 'true' && {HAS_LOCK.replace('!=', '==')}\n" in managed,
            "Producer conditions changed")
    install = block(workflow["head"], "name: " + INSTALL)
    require(any(f"        if: {condition}\n" in install for condition in (INSTALL_PRECONDITION, HAS_LOCK)),
            "Source tools guard does not allow the retired compiler checkout to reach selection")
    require(body(install) == body(block(workflow["original"], "name: " + INSTALL)), "Source installer commands changed")
    rows = {}
    dotnet = shutil.which("dotnet")
    require(dotnet is not None, ".NET SDK missing")

    with tempfile.TemporaryDirectory(dir=out.parent, prefix="fixture scratch ") as directory:
        scratch = Path(directory)
        roots = {}
        for label in ("historical", "retired"):
            root = scratch / label
            git(repo, "worktree", "add", "--quiet", "--detach", "--no-checkout", root, plan[label])
            roots[label] = root
        try:
            for label, root in roots.items():
                paths = ["/.github/scripts/install-tools.py", "/.editorconfig", "/.gitignore",
                         "/global.json", "/Directory.Build.props", "/Directory.Packages.props",
                         "/lean-report-inputs.json", "/lean-toolchain", "/lakefile.toml", "/lake-manifest.json",
                         "/Meta/", "/Reg/", f"/{SOURCE_PATH}"]
                git(root, "sparse-checkout", "set", "--no-cone", *paths)
                git(root, "checkout", "--quiet", "--detach", plan[label])
                require(git(root, "status", "--porcelain") == b"", f"Selected {label} checkout is dirty")
                require((root / LOCK).is_file() == (label == "historical"), "Unexpected source lock")
            env = os.environ.copy()
            for key in ("STRATALINT_LEAN_PRODUCER_DLL", "MISE_OVERRIDE_CONFIG_FILENAMES", "MISE_TRUSTED_CONFIG_PATHS",
                        "MISE_CEILING_PATHS", "GIT_DIR", "GIT_WORK_TREE"):
                env.pop(key, None)
            env.update(MISE_YES="1", MISE_AUTO_INSTALL="0", MSBUILDDISABLENODEREUSE="1",
                       DOTNET_CLI_TELEMETRY_OPTOUT="1", DOTNET_SKIP_FIRST_TIME_EXPERIENCE="1",
                       RUNNER_TEMP=str(scratch), COMPILER_PARENT_RUN=str(plan["parent_run"]),
                       COMPILER_PARENT_ATTEMPT=str(plan["parent_attempt"]), COMPILER_BATCH_PHASE="units")
            for variable in ("MISE_DATA_DIR", "MISE_CACHE_DIR", "MISE_STATE_DIR"):
                env[variable] = str(scratch / variable.lower())
            native_path = env["PATH"]
            gnubin = Path("/opt/homebrew/opt/coreutils/libexec/gnubin")
            if host_platform == "macos-arm64" and gnubin.is_dir():
                native_path = str(gnubin) + os.pathsep + native_path
            shim = scratch / "observers"
            shim.mkdir()
            observe = shim / "dotnet"
            observe.write_text("""#!/usr/bin/env python3
import json, os, sys
with open(os.environ["DOTNET_ARGV"], "a") as trace:
    trace.write(json.dumps(sys.argv[1:]) + "\\n")
os.execv(os.environ["ACTUAL_DOTNET"], [os.environ["ACTUAL_DOTNET"], *sys.argv[1:]])
""")
            observe.chmod(0o755)
            env.update(PATH=str(shim) + os.pathsep + native_path, ACTUAL_DOTNET=dotnet)

            def record(label, argv, root, extra=None, status=0, script=None):
                logs = {key: out / f"{label}.{key}" for key in ("stdout", "stderr", "env", "outputs", "dotnet")}
                for key in ("env", "outputs", "dotnet"):
                    logs[key].touch()
                values = env | dict(GITHUB_WORKSPACE=str(root), GITHUB_ENV=str(logs["env"]),
                                    GITHUB_OUTPUT=str(logs["outputs"]), DOTNET_ARGV=str(logs["dotnet"])) | (extra or {})
                with logs["stdout"].open("wb") as stdout, logs["stderr"].open("wb") as stderr:
                    result = subprocess.run(argv, cwd=root, env=values, input=script, text=True,
                                            stdout=stdout, stderr=stderr, timeout=900)
                rows[label] = {key: path.read_text().splitlines() for key, path in logs.items()}
                rows[label] |= {"exit": result.returncode, "source": git(root, "rev-parse", "HEAD").decode().strip(),
                                "artifacts": {key: digest(path) for key, path in logs.items()}}
                print(f"{label} exit {result.returncode}", flush=True)
                require(result.returncode == status, f"{label} ended {result.returncode}: {rows[label]['stderr'][-12:]}")
                return rows[label]

            def shell(label, step, root, status=0, extra=None):
                values = {}
                if "\n        env:\n" in step:
                    assignments = step.split("\n        env:\n", 1)[1].split("\n        run: |\n", 1)[0]
                    for line in assignments.splitlines():
                        key, value = line.strip().split(": ", 1)
                        values[key] = value.replace("${{ github.workspace }}", str(root)).strip('"')
                return record(label, ["bash", "--noprofile", "--norc", "-eo", "pipefail"], root,
                              values | (extra or {}), status=status, script=body(step))

            def activate(root, revision):
                directory = root / "reg-interface-workflow"
                for relative in (PROFILE, RUNTIME, SELECTOR):
                    path = directory / relative
                    path.parent.mkdir(parents=True, exist_ok=True)
                    profile_rev = plan["base"] if revision == plan["original"] and relative != PROFILE else revision
                    path.write_bytes(show(repo, profile_rev, relative))

            def chosen(row):
                name, sep, value = "\n".join(row["env"]).partition("=")
                path = Path(value)
                require(name == "STRATALINT_LEAN_PRODUCER_DLL" and sep and path.is_absolute() and path.is_file(),
                        "Missing actual DLL in worker environment output")
                row["dll_sha256"] = digest(path)
                return path

            historical, retired = roots["historical"], roots["retired"]
            bundle = scratch / "compiler-parent/compiler-resume-plan-1/compiler-producer"
            bundle.parent.mkdir(parents=True)
            with zipfile.ZipFile(archive) as contents:
                names = [name for name in contents.namelist() if name.startswith("compiler-producer/")]
                require(all(".." not in Path(name).parts for name in names), "Invalid parent member")
                contents.extractall(bundle.parent, names)
            require((bundle / "source").read_text().strip() == plan["historical"], "Artifact belongs to a different selected source")
            require((bundle / "parent-run").read_text().strip() == str(plan["parent_run"]) and
                    (bundle / "parent-attempt").read_text().strip() == str(plan["parent_attempt"]), "Wrong parent coordinates")
            dll = bundle / DLL
            artifact_dll = digest(dll)

            for phase, root in (("original", historical), ("head", historical), ("withdrawn", historical),
                                ("restored", historical), ("retired", retired)):
                revision = plan["head" if phase == "retired" else phase]
                activate(root, revision)
                profile = root / "reg-interface-workflow" / Path(PROFILE).parent
                mise = ["mise", "-C", str(profile)]
                config = dict(MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml", MISE_CEILING_PATHS=str(profile.parent),
                              MISE_TRUSTED_CONFIG_PATHS=str(profile))
                record(f"{phase}-install", [*mise, "install", TOOL], root, config)
                locate = record(f"{phase}-binary", [*mise, "which", APP, "--tool", TOOL], root, config)
                binary = Path(locate["stdout"][-1])
                locate["binary_sha256"] = digest(binary)
                selected_pin = tomllib.loads((profile / "mise.toml").read_text())["tools"][TOOL]
                asset = selected_pin["platforms"][host_platform]
                download(asset["url"], scratch / "compiler-publication.tar.gz")
                require("sha256:" + digest(scratch / "compiler-publication.tar.gz") == asset["checksum"],
                        "Release asset bytes differ from the workflow pin")
                with tarfile.open(scratch / "compiler-publication.tar.gz") as package:
                    member = package.extractfile("trureturing-compiler-cache/bin/" + APP)
                    require(stream_digest(member) == digest(binary), "mise executed a different compiler release binary")
                locate["asset"] = asset
                if dev_binary and phase == "head":
                    direct = record("development-binary", [dev_binary, "admit-parent-producer", bundle, root,
                                     str(plan["parent_run"]), str(plan["parent_attempt"])], root)
                    require(direct["stdout"] == [str(dll)], "Locally built candidate differs")
                label = phase + "-genuine"
                pick = shell(label, steps["head" if phase == "retired" else phase], root,
                             status=1 if phase == "withdrawn" else 0, extra=config if phase == "original" else None)
                pick["workflow"] = revision
                if phase in ("original", "head", "restored"):
                    require(chosen(pick) == dll and pick["outputs"] == ["ready=true"]
                            and [str(dll)] in [json.loads(line) for line in pick["dotnet"]], "Genuine bundle did not run its real probe")
                else:
                    require(not pick["env"] and not pick["outputs"] and not pick["dotnet"], "An unselected bundle ran")
                    if phase == "withdrawn":
                        require(not pick["stdout"] and pick["stderr"][-1:] == [UNKNOWN], "Withdrawn shell did not propagate the CLI failure")
                        direct = record("withdrawn-protocol", [binary, "admit-parent-producer", bundle, root,
                                        str(plan["parent_run"]), str(plan["parent_attempt"])], root, status=1)
                        require(not direct["stdout"] and direct["stderr"] == [UNKNOWN], "Old CLI protocol differs")

            activate(historical, plan["head"])
            aggregate = json.loads((historical / LOCK).read_bytes())
            aggregate_file = scratch / "historical-tools.tar.gz"
            download(f"https://github.com/the-omega-institute/trureturing-tools/releases/download/{aggregate['version']}/trureturing-tools.tar.gz",
                     aggregate_file)
            require(digest(aggregate_file) == aggregate["sha256"], "Historical aggregate bytes differ")
            record("historical-install-tools", ["python3", "-B", ".github/scripts/install-tools.py",
                   "--archive-only", "--archive", aggregate_file], historical)
            for case, file in (("wrong-source", "source"), ("wrong-pin", "tools-pin"), ("wrong-run", "parent-run"),
                               ("wrong-attempt", "parent-attempt"), ("wrong-digest", DLL), ("absent", None)):
                if file is None:
                    bundle.rename(bundle.with_suffix(".parked"))
                else:
                    changed = bundle / file
                    initial = changed.read_bytes()
                    changed.write_bytes(initial + b"changed\n")
                try:
                    declined = shell(case + "-select", steps["head"], historical)
                    require(not declined["env"] and not declined["outputs"] and not declined["dotnet"]
                            and not declined["stdout"], f"{case} did not reach the fallback")
                    built = chosen(shell(case + "-make", fallback, historical))
                    require(built == historical / "tools/StrataLint.Lean/bin/Release/net10.0" / DLL, "Wrong historical build output")
                finally:
                    if file is None:
                        bundle.with_suffix(".parked").rename(bundle)
                    else:
                        changed.write_bytes(initial)

            active = chosen(shell("retired-managed", managed, retired))
            require(active != dll and digest(dll) == artifact_dll, "Historical artifact was selected or altered")
            runtime_profile = tomllib.loads(show(repo, plan["head"], RUNTIME).decode())["tools"][RUNTIME_TOOL]
            runtime_asset = runtime_profile["platforms"][host_platform]
            runtime_archive = scratch / "managed-runtime.tar.gz"
            download(runtime_asset["url"], runtime_archive)
            require("sha256:" + digest(runtime_archive) == runtime_asset["checksum"], "Independent runtime digest differs")
            with tarfile.open(runtime_archive) as package:
                require(stream_digest(package.extractfile("managed/" + DLL)) == digest(active),
                        "Selected managed DLL is not the one packaged by the independent pin")
            rows["retired-managed"]["asset"] = runtime_asset
            require(not (retired / LOCK).exists() and not (retired / "tools").exists(), "Retired replay installed the aggregate")
            target = SOURCE_PATH.removesuffix(".lean").replace("/", ".")
            consumption = record("retired-consumer", ["bash", "--noprofile", "--norc", "-e"], retired,
                                 {"STRATALINT_LEAN_PRODUCER_DLL": str(active), "UTILITY_TARGET": target},
                                 script='dotnet "$STRATALINT_LEAN_PRODUCER_DLL" lean-utility-input --targets "$UTILITY_TARGET"\n')
            require([str(active), "lean-utility-input", "--targets", target] in
                    [json.loads(line) for line in consumption["dotnet"]], "The consumer ran a different assembly")
            utility = json.loads("\n".join(consumption["stdout"]))
            entry, = utility
            require(entry["modulePath"] == entry["claimSourcePath"] == SOURCE_PATH
                    and entry["claimSourceSha256"] == "sha256:" + digest(retired / SOURCE_PATH),
                    "Managed utility output differs from the selected source")
            consumption["utility_rows"] = len(utility)
            shutil.rmtree(retired / "reg-interface-workflow")
            require(git(retired, "status", "--porcelain", "--untracked-files=normal") == b"", "Retired source became dirty")
            proof = dict(head=plan["head"], base=plan["base"], historical=plan["historical"], retired=plan["retired"],
                         original=plan["original"], withdrawn=plan["withdrawn"], restored=plan["restored"],
                         parent_run=plan["parent_run"], parent_attempt=plan["parent_attempt"],
                         fixture_sha256=digest(plan_path), archive_sha256=digest(archive), artifact_dll_sha256=artifact_dll,
                         platform=host_platform, system=platform.system(), machine=platform.machine(), cases=rows)
            (out / "receipt.json").write_text(json.dumps(proof, indent=2, sort_keys=True) + "\n")
        finally:
            for root in roots.values():
                git(repo, "worktree", "remove", "--force", root)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("plan", "repo", "archive", "out"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--development-binary", type=Path)
    args = parser.parse_args()
    main(args.plan.resolve(), args.repo.resolve(), args.archive.resolve(), args.out.resolve(),
         args.development_binary.resolve() if args.development_binary else None)
