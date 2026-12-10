"""Exercise the checkpoint build child with real measurement and supervision."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from platform import machine, system
import tarfile

PROFILE = "Meta/compile-layer-build/mise.toml"
BUILD_SCRIPT = "tools/scripts/worktree/lean_compile_layers.py"
MEASURE = ".github/actions/lean-compile-layer/measure.sh"
PROGRESS = ".github/actions/lean-report-compile-checkpoint/progress.py"
SUPERVISOR_PIN = "Meta/compiler-supervisor/mise.toml"
PROGRESS_PIN = "Meta/compile-progress/mise.toml"
SELECTOR_PIN = "Meta/compile-layer-build-selector/mise.toml"
MODULE = "D5Checks.CompareLocalDecls"


def run_action(host, source, env, stage, targets, success):
    work = Path(env["RUNNER_TEMP"])
    script = work / "action.mjs"
    s = source.read_text()
    import_sdk = "import { DefaultArtifactClient } from '@actions/artifact';"
    assert s.count(import_sdk) == 1
    # Isolate the artifact service. Real child-process launches are intercepted only to record argv.
    script.write_text(s.replace(import_sdk, "class DefaultArtifactClient {}"))
    (work / "record.mjs").write_text("""
import cp from 'node:child_process';
import { syncBuiltinESMExports } from 'node:module';
import { appendFileSync } from 'node:fs';
const spawn = cp.spawn;
cp.spawn = (file, args, options) => {
  appendFileSync(process.env.STAGE_ARGV_LOG, JSON.stringify([file, ...args]) + '\\n');
  return spawn(file, args, options);
};
syncBuiltinESMExports();
""")
    recorded = work / "argv.jsonl"
    recorded.unlink(missing_ok=True)
    legacy_log = work / "legacy-child.jsonl"
    legacy_log.unlink(missing_ok=True)
    routed = "checkpoint-stage-build" in s
    call_env = env | {"STAGE": stage, "STAGE_ARGV_LOG": str(recorded)}
    call_env.pop("LEAN_LAYER_TARGETS", None)
    if targets is not None:
        call_env["LEAN_LAYER_TARGETS"] = targets
    archive = work / "lean-compile" / f"{stage}.tar.gz"
    archive.unlink(missing_ok=True)
    outcome = subprocess.run(["node", "--import", work / "record.mjs", script],
                             cwd=host, env=call_env, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
    print(outcome.stdout, end="", flush=True)
    assert (outcome.returncode == 0) == success, outcome.returncode
    argv = [json.loads(line) for line in recorded.read_text().splitlines()] if recorded.exists() else []
    assert bool(argv) == (success or routed), argv
    if argv:
        assert len(argv) == 1
        words = argv[0]
        assert words[:2] == ["bash", MEASURE], words
        role = words.index("--role")
        assert words[role:role+3] == ["--role", f"lean-layer-{stage}", "--"], words
        stage_arg = words.index("--stage", role + 3)
        expected = ["--stage", stage, "--artifacts", str(archive.parent)]
        if targets and targets.split():
            expected.extend(["--target", *targets.split()])
        assert words[stage_arg:] == expected, words
    result = {"exit": outcome.returncode, "argv": argv,
              "sha256": hashlib.sha256(archive.read_bytes()).hexdigest() if archive.exists() else None}
    if routed:
        assert "checkpoint-stage-build" in argv[0]
        result["legacy_child"] = [json.loads(line) for line in legacy_log.read_text().splitlines()] if legacy_log.exists() else []
        result["selected_runtime"] = "LEAN_COMPILE_LAYER_BUILD_RUNTIME stage=" + stage in outcome.stdout.splitlines()
        result["missing_profile"] = "Missing the compiler layer build profile at Meta/compile-layer-build/mise.toml" in outcome.stdout
    return result


def replay(host, data, work, retired, *, scoped_only=False):
    profiles = host / PROFILE
    profiles.parent.mkdir(parents=True, exist_ok=True)
    for name, destination in (("measure.sh", MEASURE), ("progress.py", PROGRESS),
                              (SUPERVISOR_PIN, SUPERVISOR_PIN), (PROGRESS_PIN, PROGRESS_PIN), (SELECTOR_PIN, SELECTOR_PIN)):
        source = data / name
        if source.is_file():
            target = host / destination
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
    pins = {path: hashlib.sha256((host / path).read_bytes()).hexdigest()
            for path in (SUPERVISOR_PIN, PROGRESS_PIN, SELECTOR_PIN) if (data / path).is_file()}
    progress_module = data / "progress.mjs"
    if progress_module.is_file():
        shutil.copyfile(progress_module, work / progress_module.name)
    mockbin = work / "bin"
    mockbin.mkdir(exist_ok=True)
    routed = SELECTOR_PIN in pins
    if routed:
        # Record the actual historical Python child, then exec the same interpreter.
        # All other Python commands pass straight through.
        interpreter = shutil.which("python3")
        assert interpreter
        python = mockbin / "python3"
        python.write_text("#!" + interpreter + "\n"
                          "import json, os, sys\n"
                          "if sys.argv[1:3] == ['tools/scripts/worktree/lean_compile_layers.py', 'build']:\n"
                          "    with open(os.path.join(os.environ['RUNNER_TEMP'], 'legacy-child.jsonl'), 'a') as out:\n"
                          "        print(json.dumps(sys.argv[1:]), file=out)\n"
                          "os.execv(" + repr(interpreter) + ", [" + repr(interpreter) + ", *sys.argv[1:]])\n")
        python.chmod(0o755)
    gh = mockbin / "gh"
    gh.write_text('#!/bin/sh\nprintf \'[{"artifacts":[]}]\\n\'\n')
    gh.chmod(0o755)
    env = os.environ | {
        "PATH": os.pathsep.join((str(mockbin), os.environ["PATH"])),
        "GITHUB_WORKSPACE": str(host), "RUNNER_TEMP": str(work),
        "GITHUB_REPOSITORY": "fixture/local", "GITHUB_RUN_ID": "1", "GITHUB_RUN_ATTEMPT": "1",
        "STRATALINT_SUPERVISOR_ROOT": str(work / "supervisor"),
        "MISE_TRUSTED_CONFIG_PATHS": str(host), "STRATALINT_ACCEPT_COLD_BUILD": "1",
    }
    original, candidate = (data / f"{name}.mjs" for name in ("original", "candidate"))
    if not retired:
        # The legacy launcher obtains these deployments from the Reg interface
        # profile when the caller supplies a prebuilt managed producer.
        config = host / ".config/mise/conf.d"
        tool = "http:trureturing-interface-inventory"
        scoped = env | {"MISE_OVERRIDE_CONFIG_FILENAMES": "reg-interface.toml",
                        "MISE_CEILING_PATHS": str(config.parent), "MISE_TRUSTED_CONFIG_PATHS": str(config)}
        mise = ["mise", "-C", config]
        subprocess.run([*mise, "install", tool], cwd=host, env=scoped, check=True)
        for key, binary in (("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest"),
                            ("TRURETURING_INTERFACE_INVENTORY", "trureturing-interface-inventory")):
            env[key] = subprocess.check_output([*mise, "which", binary, "--tool", tool],
                                               cwd=host, env=scoped, text=True).strip()
            assert os.access(env[key], os.X_OK), env[key]
        old = run_action(host, original, env, "0", MODULE, True)
    shutil.copyfile(data / "profile.toml", profiles)
    if not retired:
        legacy = host / BUILD_SCRIPT
        payload = legacy.read_bytes()
        legacy.write_text("raise SystemExit('POISONED_LEGACY_STAGE_BUILD')\n")
        launcher = legacy.with_name("lean-cache-run.sh")
        old_launcher = launcher.read_bytes()
        launcher.write_text("exit 97\n")
    selected = run_action(host, candidate, env, "0", MODULE, True)
    if not retired:
        assert selected["sha256"] == old["sha256"]
    elif (work / "lean-compile/0.tar.gz").exists():
        with tarfile.open(work / "lean-compile/0.tar.gz") as archive:
            assert "lib/lean/D5Checks/CompareLocalDecls.olean" in archive.getnames()
    profiles.unlink()
    if not retired:
        legacy.write_bytes(payload)
        launcher.write_bytes(old_launcher)
    rolled_back = run_action(host, candidate, env, "0", MODULE, not retired)
    if not retired:
        if routed:
            assert rolled_back["exit"] == old["exit"] and rolled_back["sha256"] == old["sha256"]
            assert rolled_back["legacy_child"] == [[BUILD_SCRIPT, "build", "--stage", "0", "--artifacts",
                                                   str(work / "lean-compile"), "--target", MODULE]]
            assert not rolled_back["selected_runtime"]
        else:
            assert rolled_back == old
        legacy.write_text("raise SystemExit('POISONED_LEGACY_STAGE_BUILD')\n")
        launcher.write_text("exit 97\n")
    shutil.copyfile(data / "profile.toml", profiles)
    resumed = run_action(host, candidate, env, "0", MODULE, True)
    assert resumed == selected
    if routed:
        assert selected["selected_runtime"] and not selected["legacy_child"]
        if retired:
            assert rolled_back["missing_profile"] and not rolled_back["legacy_child"] and not rolled_back["selected_runtime"]
    assert all(hashlib.sha256((host / path).read_bytes()).hexdigest() == digest
               for path, digest in pins.items())
    results = {"selected": selected, "rollback": rolled_back, "resumed": resumed,
               "pins": pins, "native": [system(), machine()]}
    if scoped_only:
        return results
    # Ordered modules are intentionally reverse sorted. Both empty and absent
    # variables select the historical default scope.
    multiple = run_action(host, candidate, env, "common", "D5.LayerFixtureRight D5.LayerFixtureLeft", True)
    empty = run_action(host, candidate, env, "common", "  \t", True)
    absent = run_action(host, candidate, env, "common", None, True)
    assert absent == empty
    results.update(multiple=multiple, empty=empty, absent=absent)
    return results


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("host", type=Path)
    cli.add_argument("data", type=Path)
    cli.add_argument("work", type=Path)
    cli.add_argument("--retired", action="store_true")
    args = cli.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    evidence = replay(args.host.resolve(), args.data.resolve(), args.work.resolve(), args.retired)
    (args.work / "receipt.json").write_text(json.dumps(evidence, indent=2) + "\n")
