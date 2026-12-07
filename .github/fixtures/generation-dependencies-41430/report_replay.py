#!/usr/bin/env python3
"""Replay the report worker's actual shell commands against production-pinned tools."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import tomllib

WORKFLOW = ".github/workflows/report-release-publish.yml"
PIN = "Meta/publication-dependency-cache/mise.toml"
PREPARE = ".github/actions/lean-compile-layer/prepare-dependencies.sh"
REG = ".config/mise/conf.d/reg-interface.toml"
INSTALL = ".github/scripts/install-tools.py"
TOOLS = "Meta/tools-release.json"
LEGACY = "tools/scripts/worktree/lean_actions.py"
ASSETS = (
    "Meta/FILEMAP.toml", "Meta/ci-cache-paths.json", PIN, PREPARE, REG, INSTALL,
    TOOLS, "lean-toolchain", "lake-manifest.json",
)
CONSUMED = ("dependency_key", "dependency_restore_prefix", "dependency_archive_path", "elan_key")
MODES = ("original", "candidate", "rollback", "restored")

def run(args, *, cwd, env=None):
    return subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)

def git(repository, *args):
    return subprocess.check_output(["git", "-C", repository, *args])

def source_projection(repository, revision, root, checkout=None):
    root.mkdir()
    if checkout:
        assert git(checkout, "rev-parse", "HEAD").decode().strip() == revision
        for path in ASSETS:
            src = checkout / path
            if src.is_file():
                dest = root / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dest)
    else:
        selected = git(repository, "ls-tree", "-r", "--name-only", revision, "--", *ASSETS).decode().splitlines()
        archive = git(repository, "archive", revision, "--", *selected)
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            tar.extractall(root, filter="data")
    git(root, "init", "--quiet")

def shell(revision, repository, marker):
    workflow = git(repository, "show", f"{revision}:{WORKFLOW}").decode()
    step = workflow.split(marker + "\n", 1)[1].split("\n      - ", 1)[0]
    return textwrap.dedent(step.split("        run: |\n", 1)[1])

def actions_outputs(text):
    lines = iter(text.splitlines())
    output = {}
    for line in lines:
        if "<<" in line:
            key, closer = line.split("<<", 1)
            values = []
            for body in lines:
                if body == closer:
                    break
                values.append(body)
            output[key] = "\n".join(values)
        else:
            key, value = line.split("=", 1)
            output[key] = value
    return output

def read_json(path):
    return json.loads(path.read_text()) if path.is_file() else None

def write_json(path, value):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temp.replace(path)

def capture(out, label, process):
    (out / (label + ".stdout")).write_text(process.stdout)
    (out / (label + ".stderr")).write_text(process.stderr)

def install_source(root, env, out, label, archives):
    assert not (root / LEGACY).exists()
    lock = read_json(root / TOOLS)
    installer = [sys.executable, "-I", "-B", INSTALL]
    if "--archive-only" in (root / INSTALL).read_text():
        installer += ["--archive-only"]
    archive = archives / (lock["sha256"] + ".tar.gz") if archives else None
    if archive and archive.is_file():
        installer += ["--archive", str(archive)]
    process = run(installer, cwd=root, env=env)
    capture(out, label + "-source-install", process)
    assert process.returncode == 0 and (root / LEGACY).is_file(), (label, process.stderr)
    return lock

def downstream(fake, root, env):
    fake.mkdir()
    for name, body in {
        "lake": '''printf 'lake %s\n' "$*" >> "$TRACE_FILE"
if [[ "$*" == '-d Reg env true' ]]; then exit "${REG_EXIT:-0}"; fi
test "$*" = 'exe cache get'
''',
        "make": '''printf 'make %s\n' "$*" >> "$TRACE_FILE"
test "$*" = 'lean-cache-ensure FULL_BUILD=1'
test "${PREPARE_EXIT:-0}" = 0
if [[ "${COLD_PREPARE:-0}" = 1 ]]; then
  printf 'LEAN_CACHE {"mathlib_missing_olean_files":1,"mathlib_olean_state":"partial"}\n'
else
  printf 'LEAN_CACHE {"mathlib_missing_olean_files":0,"mathlib_olean_state":"warm"}\n'
fi
''',
    }.items():
        file = fake / name
        file.write_text("#!/bin/bash\nset -e\n" + body)
        file.chmod(0o755)
    # Run the unmodified prepare-dependencies.sh and record its cold fallback boundary.
    cold = root / "tools/scripts/worktree/lean-cache-run.sh"
    cold.write_text('printf "cold %s\\n" "$*" >> "$TRACE_FILE"\n')
    return env | {"PATH": str(fake) + os.pathsep + env["PATH"]}

def replay(args, label, source, revisions):
    with tempfile.TemporaryDirectory(dir=args.output) as temp:
        scratch = Path(temp)
        root = scratch / "source"
        history = label == "historical"
        source_projection(args.repository, source, root, args.historical_tree if history else None)
        env = os.environ | {
            "GITHUB_WORKSPACE": str(root), "GITHUB_EVENT_NAME": "workflow_dispatch",
            "GITHUB_REF": "refs/heads/dev", "GITHUB_REF_PROTECTED": "true",
            "GITHUB_RUN_ID": "117", "GITHUB_RUN_ATTEMPT": "2", "WORKFLOW_SHA": revisions["candidate"],
            "SOURCE": source, "MISE_TRUSTED_CONFIG_PATHS": str(root),
            "MISE_CEILING_PATHS": str(root), "MISE_ACTIVATE_AGGRESSIVE": "1",
            "RUNNER_TEMP": str(scratch), "PYTHONDONTWRITEBYTECODE": "1",
            "GITHUB_OUTPUT": str(scratch / "actions-output"), "GITHUB_ENV": str(scratch / "actions-env"),
            "TRACE_FILE": str(scratch / "trace"),
        }
        env.pop("GITHUB_SHA", None)
        lock = install_source(root, env, args.output, label, args.archives)
        config = root / PIN
        pin_bytes = config.read_bytes() if config.exists() else None
        assert history == (pin_bytes is None)
        native = None
        if pin_bytes is not None:
            request = tomllib.loads(pin_bytes.decode())["tools"]["http:trureturing-dependency-cache"]
            version = request["version"]
            p = run(["mise", "-C", config.parent, "exec", f"http:trureturing-dependency-cache@{version}",
                     "--", "/usr/bin/env", "which", "trureturing-dependency-cache"], cwd=root, env=env)
            assert p.returncode == 0, p.stderr
            native = Path(p.stdout.strip())
            platform_key = ("macos" if sys.platform == "darwin" else "linux") + "-" + args.architecture
            assert "sha256:" + hashlib.sha256(native.read_bytes()).hexdigest() == request["platforms"][platform_key]["checksum"]

        env = downstream(scratch / "bin", root, env)
        key_outputs = {}
        for mode, workflow in revisions.items():
            keys = shell(workflow, args.repository, "      - id: keys")
            output = Path(env["GITHUB_OUTPUT"])
            output.write_text("")
            result = run(["bash", "-e", "-c", keys], cwd=root,
                         env=env | {"HISTORICAL_SOURCE": str(source != workflow and not config.exists()).lower()})
            capture(args.output, f"{label}-{mode}-keys", result)
            assert result.returncode == 0, (label, mode, result.stderr)
            values = actions_outputs(output.read_text())
            key_outputs[mode] = {name: values[name] for name in CONSUMED}
        assert len({json.dumps(value, sort_keys=True) for value in key_outputs.values()}) == 1
        inputs = key_outputs["candidate"]
        mathlib, = [item["rev"] for item in read_json(root / "lake-manifest.json")["packages"]
                    if item["name"] == "mathlib"]
        key_prefix = f"lean-dependency-v4-{mathlib}-{platform.system().lower()}-{args.architecture}-"
        assert inputs["dependency_restore_prefix"] == key_prefix
        assert inputs["dependency_key"] == key_prefix + "117-2"
        assert inputs["dependency_archive_path"] == ".lake/packages"
        assert inputs["elan_key"].endswith(hashlib.sha256((root / "lean-toolchain").read_bytes()).hexdigest())
        hosted = os.environ.get("REPLAY_CACHE_KEY")
        if hosted and label == "current":
            assert hosted == key_prefix + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"]
            assert os.environ["REPLAY_CACHE_VERSION"] == key_prefix
            assert os.environ["REPLAY_CACHE_ARCHIVE_PATH"] == inputs["dependency_archive_path"]
            assert os.environ["REPLAY_CACHE_MATCH"] == "" and os.environ["REPLAY_CACHE_OUTCOME"] == "success"

        cases = [
            ("exact", "success", inputs["dependency_key"], "valid", "restored"),
            ("prefix", "success", key_prefix + "116-1", "valid", "restored"),
            ("marker-missing", "success", inputs["dependency_key"], "missing-marker", "restored"),
            ("marker-bad", "success", inputs["dependency_key"], "bad-marker", "restored"),
            ("missing", "success", "", "absent", "miss"),
            ("archive-missing", "success", inputs["dependency_key"], "absent", "miss"),
            ("archive-bad", "failure", "", "partial", "miss"),
            ("archive-file", "success", inputs["dependency_key"], "file", "miss"),
            ("wrong-partition", "success", "obsolete-v3-116-1", "valid", "miss"),
            ("skipped", "skipped", "", "valid", "miss"),
            ("cancelled", "cancelled", inputs["dependency_key"], "partial", "miss"),
            ("cold-prepare", "success", "", "absent", "miss"),
            ("command-failure", "unexpected", inputs["dependency_key"], "valid", None),
            ("prepare-failure", "success", "", "absent", "miss"),
        ]
        if (root / REG).exists():
            cases.append(("reg-failure", "success", "", "absent", "miss"))
        if label == "current":
            cases.append(("legacy-script-absent", "success", "", "absent", "miss"))
        if pin_bytes is not None:
            cases.extend((case, "success", "", "absent", "miss") for case in
                         ("pin-missing", "pin-empty", "pin-malformed", "pin-declaration-missing", "pin-version-empty"))
        results = {}
        legacy = root / LEGACY
        legacy_code = legacy.read_bytes()
        stamp = root / ".lake/.stratalint-lean-cache-stamp.json"
        packages = root / ".lake/packages"
        record = root / "build/lean-cache/dependency-restored.json"
        record.parent.mkdir(parents=True, exist_ok=True)
        packages.parent.mkdir(exist_ok=True)
        for case, outcome, key, layout, expected in cases:
            group = {}
            for mode, workflow in revisions.items():
                if packages.is_dir():
                    shutil.rmtree(packages)
                else:
                    packages.unlink(missing_ok=True)
                stamp.unlink(missing_ok=True)
                Path(env["TRACE_FILE"]).write_text("")
                Path(env["GITHUB_ENV"]).write_text("")
                record.write_text('{"stale":true}')
                if layout == "file":
                    packages.write_text("invalid archive target\n")
                if layout not in ("file", "absent"):
                    packages.mkdir()
                    (packages / "present").write_text("dependency payload\n")
                    if layout in ("valid", "bad-marker"):
                        write_json(packages / ".stratalint-actions-inputs.json",
                                   {"inputs_sha256": "fa" * 32 if layout == "valid" else "broken"})
                if case == "legacy-script-absent":
                    legacy.unlink(missing_ok=True)
                else:
                    legacy.write_bytes(legacy_code)
                if pin_bytes is not None:
                    if case == "pin-missing":
                        config.unlink(missing_ok=True)
                    else:
                        config.write_bytes({
                            "pin-empty": b"", "pin-malformed": b"[invalid\n",
                            "pin-declaration-missing": b"[env]\nTEST_PIN = 'present'\n",
                            "pin-version-empty": b'[tools."http:trureturing-dependency-cache"]\nversion = ""\n',
                        }.get(case, pin_bytes))
                run_env = env | {
                    "HISTORICAL_SOURCE": str(source != workflow and not config.exists()).lower(),
                    "DEPENDENCY_OUTCOME": outcome, "DEPENDENCY_KEY": key,
                    "COLD_PREPARE": str(int(case == "cold-prepare")),
                    "REG_EXIT": "19" if case == "reg-failure" else "0",
                    "PREPARE_EXIT": "1" if case == "prepare-failure" else "0",
                }
                if case == "pin-missing":
                    # Model a current dispatch whose source and workflow SHA are identical.
                    run_env.update(HISTORICAL_SOURCE="false", SOURCE=workflow)
                command = shell(workflow, args.repository, "      - name: Prepare the pinned mathlib dependencies")
                result = run(["bash", "-e", "-c", command], cwd=root, env=run_env)
                capture(args.output, f"{label}-{case}-{mode}", result)
                receipt = [json.loads(line.split(" ", 1)[1]) for line in result.stdout.splitlines()
                           if line.startswith("LEAN_ACTIONS_CACHE ")]
                trace = Path(env["TRACE_FILE"]).read_text().splitlines()
                controlled = case.startswith("pin-") and mode in ("candidate", "restored")
                old_legacy = case == "legacy-script-absent" and mode in ("original", "rollback")
                if controlled or old_legacy:
                    assert result.returncode and not trace and not receipt
                    assert read_json(record) == {"stale": True}
                elif expected is None:
                    assert result.returncode == 2 and not trace and not receipt
                else:
                    assert len(receipt) == 1 and receipt[0]["status"] == expected
                    if expected == "restored":
                        assert read_json(stamp)["mathlib_revision"] == mathlib
                        if layout == "valid":
                            assert read_json(record)["matched_key"] == key
                        else:
                            assert not record.exists()
                    else:
                        assert not stamp.exists() and not record.exists()
                        assert packages.is_dir() == (layout == "valid" and case == "skipped")
                    expected_trace = ["lake -d Reg env true"] if (root / REG).exists() else []
                    if case != "reg-failure":
                        expected_trace.append("make lean-cache-ensure FULL_BUILD=1")
                    if case == "cold-prepare":
                        expected_trace.append("cold lake exe cache get")
                    assert trace == expected_trace, (label, case, mode, trace)
                    assert result.returncode == {"reg-failure": 19, "prepare-failure": 1}.get(case, 0)
                group[mode] = {
                    "exit": result.returncode, "trace": trace, "receipt": receipt,
                    "stamp": read_json(stamp), "record": read_json(record),
                    "packages": sorted(p.name for p in packages.iterdir()) if packages.is_dir() else None,
                    "env": Path(env["GITHUB_ENV"]).read_text(),
                }
            assert group["original"] == group["rollback"] and group["candidate"] == group["restored"]
            if not case.startswith("pin-") and case != "legacy-script-absent":
                assert group["candidate"] == group["original"], (label, case, group)
            results[case] = group
        return {"source": source, "tools": lock, "keys": inputs, "results": results,
                "binary": native.name if native is not None else None}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--historical-tree", type=Path)
    parser.add_argument("--archives", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    for name in ("output", "archives", "repository", "historical_tree"):
        value = getattr(args, name)
        if value is not None:
            setattr(args, name, value.resolve())
    args.architecture = {"aarch64": "arm64", "x86_64": "x64"}.get(platform.machine(), platform.machine())
    args.output.mkdir(parents=True, exist_ok=True)
    revisions = dict(zip(MODES, [os.environ["REPLAY_" + field] for field in ("BASE", "HEAD", "ROLLBACK", "RESTORED")]))
    historical = os.environ["REPLAY_HISTORICAL"]
    checks = {label: replay(args, label, source, revisions) for label, source in
              (("current", revisions["candidate"]), ("other-pinned-source", revisions["original"]),
               ("historical", historical))}
    rows = sum(len(item["results"]) * len(MODES) for item in checks.values())
    write_json(args.output / "results.json", {"revisions": revisions, "architecture": args.architecture,
               "system": platform.system().lower(), "rows": rows, "contexts": checks,
               "actions_cache_miss": bool(os.environ.get("REPLAY_CACHE_KEY"))})
    print(f"{rows} restore observations on {platform.system()} {args.architecture}")

if __name__ == "__main__":
    main()
