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

from prepared_dependencies import prepare_dependency
from render import (APP, DRIVER, DRIVER_TOOL, FALLBACK, GROUP, HAS_LOCK, INSTALL, LOCK, MAKE_CONDITION,
                    MANAGED, MANAGED_COMMAND, MANAGED_CONDITION, PARENT_COMMAND, PRODUCER, PROFILE, RUNTIME,
                    SELECTOR, TOOL, WORKFLOW, block, body, release_profile, require)

DLL = "StrataLint.Lean.dll"
RUNTIME_APP = "trureturing-compiled-judge-runtime"
RUNTIME_TOOL = "http:" + RUNTIME_APP
SOURCE_PATH = "D5/S0/Rewriting/TalmageListReversalRefutation.lean"
UNKNOWN = "usage: trureturing-compiler-publication checkout|environment|recheck|release|compiler"
FIXTURE = ".github/fixtures/compiler-parent-producer"
TOOLCHAIN = "Meta/analysis-toolchain/mise.toml"
PREPARE = ".github/actions/lean-compile-layer/prepare-dependencies.sh"
PAYLOAD_PHASES = ("head", "withdrawn", "restored")
SELECTOR_PHASES = ("selector_withdrawn", "selector_restored")
PHASES = ("original", *PAYLOAD_PHASES, *SELECTOR_PHASES)
STREAMS = ("stdout", "stderr", "env", "outputs", "dotnet", "mise")


def git(folder, *args, metadata=False):
    env = os.environ | {"GIT_NO_LAZY_FETCH": "1"} if metadata else None
    return subprocess.check_output(["git", "-C", folder, *args], env=env)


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


def main(plan_path, repo, archive, out, controller, local_packages=None):
    require(not out.exists(), f"Use a new receipt directory: {out}")
    out.mkdir(parents=True)
    plan = json.loads(plan_path.read_bytes())
    harness = {WORKFLOW: hashlib.sha256(show(repo, controller, WORKFLOW)).hexdigest()}
    files = (plan_path, *(Path(__file__).with_name(name) for name in
                          ("fixture.py", "render.py", "prepared_dependencies.py")))
    for file in files:
        path = f"{FIXTURE}/{file.name}"
        require(file.read_bytes() == show(repo, controller, path), f"Executed bytes differ from controller: {path}")
        harness[path] = digest(file)
    revisions = {"historical": plan["historical"], "retired": plan["retired"],
                 "protected": plan["base"], "original": plan["original"]}
    for label, sources in plan["source_inputs"].items():
        for path, expected in sources.items():
            require(hashlib.sha256(show(repo, revisions[label], path)).hexdigest() == expected,
                    f"Input changed at {label}:{path}")
    identity = ("historical", "retired", *PHASES)
    for label in identity:
        require(git(repo, "rev-parse", f"{plan[label]}^{{commit}}", metadata=True).decode().strip() == plan[label], label)
    require(digest(archive) == plan["artifact_sha256"], "Parent artifact digest differs")
    before = show(repo, plan["base"], PROFILE)
    require(hashlib.sha256(before).hexdigest() == plan["predecessor_profile_sha256"], "Wrong predecessor profile bytes")
    after = release_profile(plan["release"]).encode()
    driver = release_profile(plan["selector_release"], DRIVER_TOOL).encode()
    old_driver = release_profile(plan["selector_rollback_release"], DRIVER_TOOL).encode()
    workflow = {label: show(repo, plan[label], WORKFLOW).decode() for label in PHASES}
    for label in (*PAYLOAD_PHASES, *SELECTOR_PHASES):
        require(workflow[label] == workflow["head"], "Rollback changed worker behavior")
        require(show(repo, plan[label], PROFILE) == (before if label == "withdrawn" else after),
                f"Wrong {label} producer pin")
        require(show(repo, plan[label], DRIVER) == (old_driver if label == "selector_withdrawn" else driver),
                f"Wrong {label} worker selector pin")
    require(show(repo, plan["original"], PROFILE) == before, "Original producer pin differs")
    for old, new, pin in (("head", "withdrawn", PROFILE), ("withdrawn", "restored", PROFILE),
                          ("restored", "selector_withdrawn", DRIVER), ("selector_withdrawn", "selector_restored", DRIVER)):
        names = git(repo, "diff-tree", "-r", "--name-only", plan[old], plan[new], metadata=True).decode().splitlines()
        require(names == [pin], f"{new} changed paths outside {pin}")
    for label in ("restored", "selector_restored"):
        require(git(repo, "rev-parse", f"{plan['head']}^{{tree}}", metadata=True) ==
                git(repo, "rev-parse", f"{plan[label]}^{{tree}}", metadata=True), "Restored tree differs")
    for path, expected in plan["production_files"].items():
        require(hashlib.sha256(show(repo, plan["head"], path)).hexdigest() == expected, f"Wrong production {path}")

    host_platform = {"Darwin": "macos-arm64", "Linux": "linux-arm64"}[platform.system()]
    require(platform.machine() in ("arm64", "aarch64"), "Expected a native ARM64 runner")
    require(os.environ.get("REPLAY_PLATFORM", host_platform) == host_platform, "Wrong runner")
    steps = {label: block(content, "name: " + PRODUCER) for label, content in workflow.items()}
    fallback = block(workflow["head"], f"if: {MAKE_CONDITION}")
    managed = block(workflow["head"], "name: " + MANAGED)
    require(body(block(workflow["original"], "if: " + FALLBACK)) == body(fallback),
            "Historical Make and report fallback have different shell bodies")
    require(f"        if: {GROUP}\n" in steps["head"]
            and f"        if: {MANAGED_CONDITION}\n" in managed,
            "Producer conditions changed")
    install = block(workflow["head"], "name: " + INSTALL)
    require([line for line in install.splitlines() if line.startswith("        if:")] == [f"        if: {HAS_LOCK}"],
            "Source tools guard does not allow the retired compiler checkout to reach selection")
    rows = {}
    dotnet = shutil.which("dotnet")
    mise = shutil.which("mise")
    require(dotnet is not None and mise is not None, ".NET SDK or mise missing")

    with tempfile.TemporaryDirectory(dir=out.parent, prefix="fixture-") as directory:
        scratch = Path(directory)
        roots = {}
        for label in ("historical", "retired"):
            root = scratch / label
            # Match the standalone repository shape used by Actions checkout.
            git(scratch, "init", "--quiet", str(root))
            (root / ".git/objects/info/alternates").write_text(str(repo / "objects") + "\n")
            git(root, "remote", "add", "origin", git(repo, "remote", "get-url", "origin").decode().strip())
            git(root, "config", "remote.origin.promisor", "true")
            git(root, "config", "remote.origin.partialclonefilter", "blob:none")
            roots[label] = root
        for label, root in roots.items():
            paths = ["/.github/scripts/install-tools.py", "/.editorconfig", "/.gitignore",
                     "/global.json", "/Directory.Build.props", "/Directory.Packages.props",
                     "/lean-report-inputs.json", "/lean-toolchain", "/lakefile.toml", "/lake-manifest.json",
                     "/Makefile", "/.config/mise/conf.d/", f"/{PREPARE}", "/Meta/", "/Reg/", f"/{SOURCE_PATH}"]
            git(root, "sparse-checkout", "set", "--no-cone", *paths)
            git(root, "checkout", "--quiet", "--detach", plan[label])
            require(git(root, "status", "--porcelain", metadata=True) == b"", f"Selected {label} checkout is dirty")
            require((root / LOCK).is_file() == (label == "historical"), "Unexpected source lock")
        env = os.environ.copy()
        for key in ("STRATALINT_LEAN_PRODUCER_DLL", "MISE_OVERRIDE_CONFIG_FILENAMES", "MISE_TRUSTED_CONFIG_PATHS",
                    "MISE_CEILING_PATHS", "GIT_DIR", "GIT_WORK_TREE"):
            env.pop(key, None)
        env.update(MISE_YES="1", MISE_AUTO_INSTALL="0", MSBUILDDISABLENODEREUSE="1",
                   DOTNET_CLI_TELEMETRY_OPTOUT="1", DOTNET_SKIP_FIRST_TIME_EXPERIENCE="1",
                   STRATALINT_ACCEPT_COLD_BUILD="1", STRATALINT_CACHE_WRITES="false",
                   PYTHONDONTWRITEBYTECODE="1", RUNNER_TEMP=str(scratch), COMPILER_PARENT_RUN=str(plan["parent_run"]),
                   COMPILER_PARENT_ATTEMPT=str(plan["parent_attempt"]), COMPILER_BATCH_PHASE="units")
        for variable in ("MISE_DATA_DIR", "MISE_CACHE_DIR", "MISE_STATE_DIR"):
            env[variable] = str(scratch / variable.lower())
        native_path = env["PATH"]
        shim = scratch / "observers"
        shim.mkdir()
        for name, actual in (("dotnet", dotnet), ("mise", mise)):
            observe = shim / name
            observe.write_text("""#!/usr/bin/env python3
import json, os, sys
with open(os.environ[{trace!r}], "a") as trace:
    trace.write(json.dumps(sys.argv[1:]) + "\\n")
os.execv({binary!r}, [{binary!r}, *sys.argv[1:]])
""".format(trace=name.upper() + "_ARGV", binary=actual))
            observe.chmod(0o755)
        env["PATH"] = str(shim) + os.pathsep + native_path

        def record(label, argv, root, extra=None, status=0, script=None, workflow_revision=None):
            logs = {key: out / f"{label}.{key}" for key in STREAMS}
            for key in ("env", "outputs", "dotnet", "mise"):
                logs[key].touch()
            values = env | dict(GITHUB_WORKSPACE=str(root), GITHUB_ENV=str(logs["env"]),
                                GITHUB_OUTPUT=str(logs["outputs"]), DOTNET_ARGV=str(logs["dotnet"]),
                                MISE_ARGV=str(logs["mise"])) | (extra or {})
            with logs["stdout"].open("wb") as stdout, logs["stderr"].open("wb") as stderr:
                result = subprocess.run(argv, cwd=root, env=values, input=script, text=True,
                                        stdout=stdout, stderr=stderr, timeout=900)
            rows[label] = {key: path.read_text().splitlines() for key, path in logs.items()}
            rows[label] |= {"exit": result.returncode, "source": git(root, "rev-parse", "HEAD", metadata=True).decode().strip(),
                            "argv": [str(arg) for arg in argv],
                            "artifacts": {key: digest(path) for key, path in logs.items()}}
            if workflow_revision:
                rows[label]["workflow"] = workflow_revision
            if script:
                rows[label]["script_sha256"] = hashlib.sha256(script.encode()).hexdigest()
            print(f"{label} exit {result.returncode}", flush=True)
            require(result.returncode == status, f"{label} ended {result.returncode}: {rows[label]['stderr'][-12:]}")
            return rows[label]

        def shell(label, step, root, status=0, extra=None, revision=None):
            values = {}
            if "\n        env:\n" in step:
                assignments = step.split("\n        env:\n", 1)[1].split("\n        run: |\n", 1)[0]
                for line in assignments.splitlines():
                    key, value = line.strip().split(": ", 1)
                    values[key] = value.replace("${{ github.workspace }}", str(root)).strip('"')
            return record(label, ["bash", "--noprofile", "--norc", "-eo", "pipefail"], root,
                          values | (extra or {}), status=status, script=body(step), workflow_revision=revision)

        def activate(root, revision):
            directory = root / "reg-interface-workflow"
            original = revision == plan["original"]
            for relative in (DRIVER, PROFILE, SELECTOR, TOOLCHAIN):
                if original and relative == DRIVER:
                    continue
                path = directory / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                profile_rev = plan["base"] if original and relative != PROFILE else revision
                path.write_bytes(show(repo, profile_rev, relative))

        def profile_scope(profile):
            return dict(MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml", MISE_CEILING_PATHS=str(profile.parent),
                        MISE_TRUSTED_CONFIG_PATHS=str(profile))

        def verify_binary(label, phase, root, relative, tool, app=APP, install=False):
            profile = (root / relative).parent
            mise = ["mise", "-C", str(profile)]
            config = profile_scope(profile)
            if install:
                record(f"{phase}-install", [*mise, "install", tool], root, config, workflow_revision=plan[phase])
            locate = record(label, [*mise, "which", app, "--tool", tool], root, config,
                            workflow_revision=plan[phase])
            binary = Path(locate["stdout"][-1])
            selected_pin = tomllib.loads((profile / "mise.toml").read_text())["tools"][tool]
            asset = selected_pin["platforms"][host_platform]
            archive = scratch / (asset["checksum"].removeprefix("sha256:") + ".tar.gz")
            if not archive.exists():
                download(asset["url"], archive)
            require("sha256:" + digest(archive) == asset["checksum"], "Release asset bytes differ from their pin")
            member = "trureturing-compiler-cache/bin/" + app if app == APP else app
            with tarfile.open(archive) as package:
                require(stream_digest(package.extractfile(member)) == digest(binary),
                        "mise resolved a different executable than the published archive")
            locate.update(binary_sha256=digest(binary), profile=relative,
                          profile_sha256=digest(profile / "mise.toml"), asset=asset)
            return binary, archive

        def selected_by(row, root, command, *args):
            driver = root / "reg-interface-workflow" / Path(DRIVER).parent
            expected = ["-C", str(driver), "exec", DRIVER_TOOL, "--", "/usr/bin/env", "-C", str(root),
                        APP, command, *map(str, args)]
            require(expected in [json.loads(line) for line in row["mise"]],
                    f"Unexpected protected {command} invocation")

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
        manifest = bundle / "SHA256SUMS"
        original_manifest = manifest.read_bytes()
        require(b"  ./parent-attempt\n" not in original_manifest and
                all(b"  ./" + name + b"\n" in original_manifest for name in
                    (b"source", b"tools-pin", b"parent-run", DLL.encode())),
                "Unexpected parent builder checksum coverage")

        baseline = "/usr/bin:/bin:/usr/sbin:/sbin"
        checksum_script = 'command -v sha256sum && cd "$1" && sha256sum --check --status SHA256SUMS'
        baseline_has_sum = shutil.which("sha256sum", path=baseline) is not None
        record("baseline-sha256sum", ["/bin/bash", "-c", checksum_script, "bash", bundle], historical,
               {"PATH": baseline}, status=0 if baseline_has_sum else 1)
        if host_platform == "macos-arm64":
            record("apple-shasum", ["/bin/bash", "-e", "-c",
                   'command -v shasum; cd "$1"; shasum -a 256 --check --status SHA256SUMS', "bash", bundle],
                   historical, {"PATH": baseline})
        record("effective-sha256sum", ["/bin/bash", "-c", checksum_script, "bash", bundle], historical)

        aggregate = json.loads((historical / LOCK).read_bytes())
        aggregate_file = scratch / "historical-tools.tar.gz"
        download(f"https://github.com/the-omega-institute/trureturing-tools/releases/download/{aggregate['version']}/trureturing-tools.tar.gz",
                 aggregate_file)
        require(digest(aggregate_file) == aggregate["sha256"], "Historical aggregate bytes differ")
        record("historical-install-tools", ["python3", "-B", ".github/scripts/install-tools.py",
               "--archive-only", "--archive", aggregate_file], historical)
        expected_build = historical / "tools/StrataLint.Lean/bin/Release/net10.0" / DLL
        require(not expected_build.exists(), "Expected historical sources before Make builds the DLL")
        for phase in PHASES:
            root = historical
            revision = plan[phase]
            activate(root, revision)
            if phase == "original":
                binary, _ = verify_binary("original-binary", phase, root, "reg-interface-workflow/" + PROFILE,
                                          TOOL, install=True)
            profile = root / "reg-interface-workflow" / Path(PROFILE).parent
            pick = shell(phase + "-genuine", steps[phase], root, revision=revision,
                         extra=profile_scope(profile) if phase == "original" else None)
            if phase != "original":
                selected_by(pick, root, PARENT_COMMAND, profile, bundle, root, plan["parent_run"], plan["parent_attempt"])
                driver, _ = verify_binary(phase + "-selector-binary", phase, root,
                                          "reg-interface-workflow/" + DRIVER, DRIVER_TOOL)
            if phase in PAYLOAD_PHASES:
                binary, _ = verify_binary(phase + "-binary", phase, root, "reg-interface-workflow/" + PROFILE,
                                          TOOL, install=True)
            if phase == "withdrawn":
                require(not pick["env"] and not pick["outputs"] and not pick["dotnet"] and not pick["stdout"],
                        "Withdrawn payload did not emit an ordinary miss")
                direct = record("withdrawn-protocol", [binary, "admit-parent-producer", bundle, root,
                                str(plan["parent_run"]), str(plan["parent_attempt"])], root, status=1)
                require(not direct["stdout"] and direct["stderr"] == [UNKNOWN], "Old payload protocol differs")
                require(chosen(shell("withdrawn-historical-make", fallback, historical, revision=revision)) == expected_build,
                        "Withdrawal did not run the historical build")
                continue
            if phase == "selector_withdrawn":
                require(not pick["stdout"] and not pick["env"] and not pick["outputs"] and not pick["dotnet"],
                        "Selector compatibility baseline did not yield a clean parent miss")
                built = shell("selector-withdrawn-historical-make", fallback, historical, revision=revision)
                require(chosen(built) == expected_build, "Selector withdrawal did not run the historical build")
                continue
            require(chosen(pick) == dll and pick["outputs"] == ["ready=true"]
                    and [str(dll)] in [json.loads(line) for line in pick["dotnet"]],
                    "Genuine bundle did not run its real probe")

        activate(historical, plan["head"])
        for case, file, replacement in (("wrong-source", "source", b"0" * 40),
                ("wrong-pin", "tools-pin", b"0" * 64), ("wrong-run", "parent-run", str(plan["parent_run"] + 1).encode()),
                ("wrong-attempt", "parent-attempt", str(plan["parent_attempt"] + 1).encode()),
                ("wrong-digest", DLL, None), ("absent", None, None)):
            if file is None:
                bundle.rename(bundle.with_suffix(".parked"))
            else:
                changed = bundle / file
                initial = changed.read_bytes()
                changed.write_bytes(initial + b"changed\n" if replacement is None else replacement + b"\n")
                if file in ("source", "tools-pin", "parent-run"):
                    old_digest = hashlib.sha256(initial).hexdigest().encode()
                    member = b"  ./" + file.encode() + b"\n"
                    require(original_manifest.count(old_digest + member) == 1, "Missing unique original checksum entry")
                    manifest.write_bytes(original_manifest.replace(old_digest + member,
                                                               digest(changed).encode() + member))
            try:
                if file is not None:
                    check = record(case + "-checksum", ["bash", "-c", 'cd "$1"; sha256sum --check SHA256SUMS',
                                   "bash", bundle], historical, status=int(file == DLL))
                    failed = [line for line in check["stdout"] if line.endswith(": FAILED")]
                    require(failed == ([f"./{DLL}: FAILED"] if file == DLL else []), "Unexpected checksum failure set")
                declined = shell(case + "-select", steps["head"], historical, revision=plan["head"])
                profile = historical / "reg-interface-workflow" / Path(PROFILE).parent
                selected_by(declined, historical, PARENT_COMMAND, profile, bundle, historical,
                            plan["parent_run"], plan["parent_attempt"])
                require(not declined["env"] and not declined["outputs"] and not declined["dotnet"]
                        and not declined["stdout"], f"{case} did not reach the fallback")
                built = chosen(shell(case + "-make", fallback, historical))
                require(built == expected_build, "Wrong historical build output")
            finally:
                if file is None:
                    bundle.with_suffix(".parked").rename(bundle)
                else:
                    changed.write_bytes(initial)
                    manifest.write_bytes(original_manifest)

        require(not (retired / "tools").exists(), "Retired checkout started with materialized tools")
        activate(retired, plan["head"])
        elan_bin = shutil.which("lake", path=env["PATH"])
        if elan_bin is None:
            toolchain = retired / "reg-interface-workflow" / Path(TOOLCHAIN).parent
            config = {"MISE_OVERRIDE_CONFIG_FILENAMES": "mise.toml", "MISE_CEILING_PATHS": str(toolchain.parent),
                      "MISE_TRUSTED_CONFIG_PATHS": str(toolchain)}
            toolchain_mise = ["mise", "-C", str(toolchain)]
            record("toolchain-install-tools", [*toolchain_mise, "install", "http:trureturing-lean-toolchain", "http:elan-init"],
                   retired, config)
            gh_path = scratch / "toolchain-path"
            record("toolchain-install-lean", [*toolchain_mise, "exec", "http:trureturing-lean-toolchain", "http:elan-init",
                    "--", "/usr/bin/env", "-C", retired, "trureturing-lean-toolchain", "lean-toolchain",
                    "--github-path", gh_path], retired, config)
            env["PATH"] = os.pathsep.join(gh_path.read_text().splitlines() + [env["PATH"]])
        record("retired-lake-version", ["lake", "--version"], retired)
        manifests = ("lake-manifest.json", "Reg/lake-manifest.json")
        package_root = retired / ".lake/packages"
        package_root.mkdir(parents=True)
        dependencies = {}
        for manifest_path in manifests:
            for package in json.loads((retired / manifest_path).read_bytes())["packages"]:
                if package["type"] != "git":
                    continue
                previous = dependencies.setdefault(package["name"], package)
                require(previous["rev"] == package["rev"], f"Lake manifest conflict for {package['name']}")
        for name, package in dependencies.items():
            prepare_dependency(retired, package, local_packages if local_packages and (local_packages / name).is_dir() else None)
            require(git(package_root / name, "rev-parse", "HEAD", metadata=True).decode().strip() == package["rev"],
                    f"Prepared dependency {name} differs from selected source")
        runtime_profile = tomllib.loads((retired / RUNTIME).read_text())["tools"][RUNTIME_TOOL]
        runtime_asset = runtime_profile["platforms"][host_platform]
        active = None
        for phase in (*PAYLOAD_PHASES, *SELECTOR_PHASES):
            revision = plan[phase]
            activate(retired, revision)
            label = phase + "-retired"
            pick = shell(label + "-select", steps[phase], retired, revision=revision)
            profile = retired / "reg-interface-workflow" / Path(PROFILE).parent
            selected_by(pick, retired, PARENT_COMMAND, profile, bundle, retired,
                        plan["parent_run"], plan["parent_attempt"])
            require(not pick["env"] and not pick["outputs"] and not pick["dotnet"] and not pick["stdout"],
                    f"{label} exported an unexpected parent DLL")
            runtime_path = (retired / RUNTIME).parent
            selector_path = (retired / "reg-interface-workflow" / SELECTOR).parent
            row = shell(label + "-managed", managed, retired, revision=revision)
            selected_by(row, retired, MANAGED_COMMAND, runtime_path, selector_path)
            selected = chosen(row)
            require(selected != dll and (active is None or selected == active), "Retired producer changed across pin rollback")
            active = selected
            runtime, runtime_archive = verify_binary(label + "-runtime-binary", phase, retired, RUNTIME,
                                                      RUNTIME_TOOL, RUNTIME_APP)
            verify_binary(label + "-compiled-selector-binary", phase, retired, "reg-interface-workflow/" + SELECTOR,
                          RUNTIME_TOOL, RUNTIME_APP)
            with tarfile.open(runtime_archive) as package:
                require(stream_digest(package.extractfile("managed/" + DLL)) == digest(active) and
                        runtime == active.parents[1] / RUNTIME_APP,
                        "Selected DLL differs from its source profile asset")
            row.update(asset=runtime_asset, source_profile=RUNTIME, runtime_version=runtime_profile["version"],
                       runtime_binary_sha256=digest(runtime))
            consume = record(label + "-ensure", ["make", "lean-cache-ensure", "FULL_BUILD=1"], retired, {
                "STRATALINT_LEAN_PRODUCER_DLL": str(active), "MISE_TRUSTED_CONFIG_PATHS": str(retired),
            }, workflow_revision=revision)
            argv = [json.loads(line) for line in consume["dotnet"]]
            require(any(args[:2] == [str(active), "ensure-cache"] for args in argv),
                    "Production make did not run the selected DLL with ensure-cache")
            receipts = [json.loads(line.removeprefix("LEAN_CACHE ")) for line in consume["stdout"]
                        if line.startswith("LEAN_CACHE ")]
            require(receipts and Path(receipts[-1]["worktree"]) == retired, "Missing actual selected source cache receipt")
            consume["lean_cache"] = receipts[-1]
        activate(retired, plan["head"])
        runtime_file = retired / RUNTIME
        runtime_bytes = runtime_file.read_bytes()
        pinned = f'checksum = "{runtime_asset["checksum"]}"'.encode()
        require(runtime_bytes.count(pinned) == 1, "Missing unique selected platform checksum control")
        try:
            runtime_file.unlink()
            missing = shell("missing-runtime-profile", managed, retired, status=1, revision=plan["head"])
            runtime_file.write_bytes(runtime_bytes.replace(pinned, b"", 1))
            unpinned = shell("missing-runtime-checksum", managed, retired, status=1, revision=plan["head"])
            require(str(runtime_file) in "\n".join(missing["stderr"])
                    and "pin a SHA-256" in "\n".join(unpinned["stderr"]),
                    "Managed selector did not diagnose the selected source profile")
            for rejected in (missing, unpinned):
                selected_by(rejected, retired, MANAGED_COMMAND, runtime_file.parent,
                            (retired / "reg-interface-workflow" / SELECTOR).parent)
                require(len(rejected["mise"]) == 1 and not rejected["env"] and not rejected["outputs"],
                        "Invalid selected source triggered an install or exported a DLL")
        finally:
            runtime_file.write_bytes(runtime_bytes)
        require(active is not None and digest(dll) == artifact_dll, "Historical artifact was altered")
        require(not (retired / LOCK).exists(), "Cache preparation added an aggregate lock")
        report = record("retired-report-source-ensure", ["make", "lean-cache-ensure", "FULL_BUILD=1"], retired,
                        {"MISE_TRUSTED_CONFIG_PATHS": str(retired)})
        require(any(json.loads(line)[:2] == [str(active), "ensure-cache"] for line in report["dotnet"]),
                "Retired report preparation did not select its bundled DLL without an override")
        target = SOURCE_PATH.removesuffix(".lean").replace("/", ".")
        consumption = record("retired-supplemental-parser",
                             ["dotnet", str(active), "lean-utility-input", "--targets", target], retired)
        require([str(active), "lean-utility-input", "--targets", target] in
                [json.loads(line) for line in consumption["dotnet"]], "The consumer ran a different assembly")
        utility = json.loads("\n".join(consumption["stdout"]))
        entry, = utility
        require(entry["modulePath"] == entry["claimSourcePath"] == SOURCE_PATH
                and entry["claimSourceSha256"] == "sha256:" + digest(retired / SOURCE_PATH),
                "Managed utility output differs from the selected source")
        consumption["utility_rows"] = len(utility)
        report["runtime_materialized_tools"] = sorted(path.name for path in (retired / "tools").glob("*"))
        require(git(historical, "status", "--porcelain", "--untracked-files=no", metadata=True) == b"", "Historical source became dirty")
        shutil.rmtree(retired / "reg-interface-workflow")
        require(git(retired, "status", "--porcelain", "--untracked-files=normal", metadata=True) == b"", "Retired source became dirty")
        expected_cases = set(plan["comparison_cases"])
        if host_platform != "macos-arm64":
            expected_cases.remove("apple-shasum")
        require(expected_cases <= set(rows), "Final replay omitted a revision 3 observation")
        proof = dict(head=plan["head"], base=plan["base"], historical=plan["historical"], retired=plan["retired"],
                     controller=controller, fixture_files=harness, source_inputs=plan["source_inputs"],
                     dependency_revisions={name: package["rev"] for name, package in dependencies.items()},
                     original=plan["original"], withdrawn=plan["withdrawn"], restored=plan["restored"],
                     selector_withdrawn=plan["selector_withdrawn"], selector_restored=plan["selector_restored"],
                     selector_release=plan["selector_release"]["source"],
                     selector_rollback_release=plan["selector_rollback_release"]["source"],
                     parent_run=plan["parent_run"], parent_attempt=plan["parent_attempt"],
                     archive_sha256=digest(archive), artifact_dll_sha256=artifact_dll,
                     platform=host_platform, system=platform.system(), machine=platform.machine(), cases=rows)
        (out / "receipt.json").write_text(json.dumps(proof, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("plan", "repo", "archive", "out"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--controller", required=True)
    parser.add_argument("--local-packages", type=Path)
    args = parser.parse_args()
    main(args.plan.resolve(), args.repo.resolve(), args.archive.resolve(), args.out.resolve(),
         args.controller, args.local_packages.resolve() if args.local_packages else None)
