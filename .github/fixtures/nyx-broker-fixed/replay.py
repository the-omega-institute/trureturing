"""Replay the selected Git sources with the archived suite and a local fake NyxID."""
import argparse
import importlib.util
import io
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch
from urllib.request import urlopen

from host_change import (
    CLAUDE, COMMANDS, INSTALLER, LEGACY, LEGACY_ASSET, LEGACY_TEST, LOCK, PLATFORMS,
    PROFILE, PROGRAM, REGISTRY, SITES, SPEC, STATE_ORDER, TOOL, argv_for, bad_profile, documented,
    digest, profile, read, save,
)

ARTIFACTS = ("", ".request.json", ".status.json", ".stream", ".stderr")
DIFFERENTIAL = ("complete", "reconnect", "broker-error", "usage", "pools", "pools-empty")


def git_blob(repo, ref, path):
    found = subprocess.check_output(["git", "-C", repo, "ls-tree", ref, "--", path])
    if not found:
        return None
    header, name = found.rstrip(b"\n").split(b"\t")
    mode, kind, oid = header.decode().split()
    assert name.decode() == path and kind == "blob" and mode in ("100644", "100755")
    contents = subprocess.check_output(["git", "-C", repo, "cat-file", "blob", oid])
    return contents


def checked_bytes(path, expected):
    contents = path.read_bytes()
    assert digest(contents) == expected, path
    return contents


def selected_asset():
    key = {"aarch64": "arm64", "x86_64": "x64"}.get(platform.machine(), platform.machine())
    system = "macos" if platform.system() == "Darwin" else platform.system().lower()
    return PLATFORMS[system + "-" + key]


def binary_digest(archive):
    with tarfile.open(archive, "r:gz") as package:
        executable, = package.getmembers()
        assert executable.isfile() and executable.name == PROGRAM and executable.mode & 0o111
        return digest(package.extractfile(executable).read())


def download(url, path, expected):
    if not path.exists():
        temp = path.with_suffix(".part")
        try:
            with urlopen(url, timeout=60) as response, temp.open("wb") as target:
                shutil.copyfileobj(response, target)
            checked_bytes(temp, expected)
            temp.replace(path)
        finally:
            temp.unlink(missing_ok=True)
    checked_bytes(path, expected)
    return path


def materialize(repo, ref, host):
    host.mkdir()
    init = ["git", "-C", host, "init", "--quiet"]
    subprocess.run(init, check=True)
    configs = subprocess.check_output(
        ["git", "-C", repo, "ls-tree", "-r", "-z", "--name-only", ref, "--", ".config/mise"]
    ).decode().split("\0")
    paths = {CLAUDE, SPEC, PROFILE, LOCK, INSTALLER, REGISTRY, LEGACY, LEGACY_TEST,
             "mise.toml", ".mise.toml", "mise.local.toml", ".mise.local.toml", ".tool-versions"}
    for path in sorted(paths | set(filter(None, configs))):
        data = git_blob(repo, ref, path)
        if data is not None:
            target = host / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    assert not (host / "tools").exists()
    assert git_blob(repo, ref, "Makefile") is not None


def isolated_env(host, parent):
    fixture = host / ".fixture"
    fixture.mkdir()
    fallback = fixture / "bin"
    fallback.mkdir()
    # Commands without an explicit fixture carrier must never reach an installed NyxID.
    deny = fallback / "nyxid"
    marker = fixture / "unexpected-nyxid"
    deny.write_text("#!/bin/sh\nprintf '%s\\n' forbidden > \"$NYX_FIXTURE_DENY\"\nexit 97\n")
    deny.chmod(0o755)
    mise = shutil.which("mise")
    assert mise is not None
    (fallback / "mise").symlink_to(Path(mise).resolve())
    (fallback / "python3").symlink_to(Path(sys.executable).resolve())
    return {
        "PATH": str(fallback) + os.pathsep + os.defpath,
        "HOME": str(fixture),
        "XDG_CONFIG_HOME": str(fixture / "config"),
        "XDG_DATA_HOME": str(fixture / "data"),
        "XDG_CACHE_HOME": str(fixture / "cache"),
        "MISE_DATA_DIR": str(fixture / "mise-data"),
        "MISE_CACHE_DIR": str(fixture / "mise-cache"),
        "MISE_STATE_DIR": str(fixture / "mise-state"),
        "MISE_TRUSTED_CONFIG_PATHS": str(host),
        "MISE_CEILING_PATHS": str(parent),
        "MISE_ACTIVATE_AGGRESSIVE": "1",
        "MISE_YES": "1",
        "NO_COLOR": "1",
        "TMPDIR": str(fixture),
        "NYX_FIXTURE_DENY": str(marker),
    }


def original_module(host, archive, selection, env):
    command = ["python3", "-I", "-B", INSTALLER, "--archive-only", "--archive", str(archive)]
    installed = subprocess.run(command, cwd=host, env=env, capture_output=True, check=True)
    pin = selection["legacy_pin"]
    assert (host / "tools/.release-sha256").read_text().strip() == pin["sha256"]
    with tarfile.open(archive, "r:gz") as package:
        for path in (LEGACY, LEGACY_TEST):
            expected = selection["baseline"]["original_sha256"][path]
            assert checked_bytes(host / path, expected) == package.extractfile(path).read()
    spec = importlib.util.spec_from_file_location("original_nyx_contracts", host / LEGACY_TEST)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    observation = {"argv": command[:-1] + [archive.name], "exit": installed.returncode,
                   "installer_sha256": digest((host / INSTALLER).read_bytes()),
                   "lock": pin, "archive_sha256": digest(archive.read_bytes()),
                   "scripts": selection["baseline"]["original_sha256"]}
    return original, observation


def command_runner(host, document, historical=False):
    raw = (host / document).read_bytes()

    def run(command, **kwargs):
        source = command[1]
        assert command[0] == sys.executable and Path(source).name == "nyx.py"
        args = command[2:]
        # The archived suite also probes malformed arity. Derive its verb
        # prefixes from the real rows, then forward the original malformed argv.
        if args and args[0] in COMMANDS:
            verb = args[0]
        else:
            verb = "ask"
        if args == ["pools"] or len(args) == 3 and args[0] == "ask":
            argv = argv_for(raw, document, verb, args[1:], historical=historical)
        else:
            seed = ("brief", "answer") if verb == "ask" else ()
            valid = argv_for(raw, document, verb, seed, historical=historical)
            argv = valid[:-(len(seed) + 1)] + tuple(args)
        if historical:
            # The archived contracts sometimes change cwd to test the carrier.
            # Preserve that behavior by anchoring only the historical script.
            argv = (argv[0], str(host / argv[1]), *argv[2:])
        return subprocess.run(argv, timeout=30, **kwargs)
    return run


def all_contracts(original, run, env, log, expected):
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(original.NyxContracts)
    names = [case._testMethodName for case in suite]
    assert names == expected
    transcript = io.StringIO()
    binding = type("Subprocess", (), {"run": staticmethod(run)})
    with (patch.dict(os.environ, env, clear=True), patch.object(original, "subprocess", binding),
          patch.object(tempfile, "tempdir", env["TMPDIR"])):
        result = unittest.TextTestRunner(stream=transcript, verbosity=2).run(suite)
    log.write_text(transcript.getvalue())
    assert result.wasSuccessful() and result.testsRun == 26 and not result.skipped, transcript.getvalue()
    return names


def capture_bytes(run, case, args, env):
    wrapped = type("Subprocess", (), {"run": staticmethod(run)})
    module = sys.modules.get(case.__class__.__module__)
    assert module is not None
    with patch.dict(os.environ, env, clear=True), patch.object(module, "subprocess", wrapped):
        completed = case.run_nyx(*args, cwd=case.work)
    outputs = {"stdout": completed.stdout, "stderr": completed.stderr}
    for suffix in ARTIFACTS:
        generated = case.out.with_name(case.out.name + suffix)
        if generated.exists():
            outputs["answer"+suffix] = generated.read_bytes()
            generated.unlink()
    for name in ("calls.jsonl", "request.seen"):
        path = case.fake / name
        if path.exists():
            outputs[name] = path.read_bytes()
            path.unlink()
    return completed.returncode, outputs


def differential(original, historical, run, env, name, output):
    with patch.object(tempfile, "tempdir", env["TMPDIR"]):
        # Both commands see the same fixture root and artifact names.
        case = original.NyxContracts()
        case.setUp()
    try:
        args = ("ask", "./brief.md", "./answer.txt")
        expected_exit = 0
        if name == "reconnect":
            case.set_attempt(1, original.sse(original.chunk("partial")), rc=1, stderr="disconnected\n")
            case.set_attempt(2, original.GOOD_STREAM, stderr="final carrier detail\n")
        elif name == "broker-error":
            expected_exit = 1
            case.set_stream(original.sse({"error": {"message": "synthetic queue"}}), stderr="carrier detail\n")
        elif name == "usage":
            expected_exit, args = 2, ("ask",)
        elif name in ("pools", "pools-empty"):
            args = ("pools",)
            case.set_listing(original.listing(("first", True, 2**70), ("second", True, 2**70)))
            if name == "pools-empty":
                expected_exit = 1
                case.set_listing(original.listing(("inactive", False, 5), ("zero", True, 0)))

        def invoke(entry):
            def wrapped(command, **kwargs):
                if name == "reconnect":
                    kwargs["env"]["NYX_RECONNECT_ATTEMPTS"] = "1"
                # The archived contracts use text mode. Collect bytes for parity.
                assert kwargs.pop("text")
                return entry(command, **kwargs)
            return capture_bytes(wrapped, case, args, env)

        before, after = invoke(historical), invoke(run)
        expected = before
        if name == "usage":
            code, files = before
            assert files.keys() == {"stdout", "stderr"} and files["stderr"].count(b"nyx.py") == 2
            expected = (code, files | {"stderr": files["stderr"].replace(b"nyx.py", PROGRAM.encode())})
        assert expected == after and after[0] == expected_exit, (name, before, after)
        if name in ("complete", "reconnect", "broker-error"):
            assert {"answer.request.json", "answer.status.json", "answer.stream",
                    "answer.stderr", "calls.jsonl", "request.seen"} <= after[1].keys()
        for kind, observation in (("historical", before), ("documented", after)):
            folder = output / kind
            folder.mkdir(parents=True)
            for artifact, data in observation[1].items():
                (folder / artifact).write_bytes(data)
        return {"exit": after[0], "files": {key: digest(data) for key, data in after[1].items()},
                "historical_files": {key: digest(data) for key, data in before[1].items()}}
    finally:
        case.doCleanups()


def negative(host, env, state, output):
    records = {}
    work = host / ".fixture"
    brief = work / "brief with spaces.md"
    brief.write_text("local fixture\n")
    target = work / "answer with spaces.txt"
    # Explicit failing carrier guards against accidental reachability even if
    # mise unexpectedly considers this installation or environment usable.
    env = env | {"NYX_CLI": str(work / "bin/nyxid")}
    for document in SITES:
        for verb in COMMANDS:
            name = ("claude" if document == CLAUDE else "spec") + "-" + verb
            argv = argv_for((host / document).read_bytes(), document, verb,
                            (brief, target) if verb == "ask" else ())
            failed = subprocess.run(argv, cwd=host, env=env, capture_output=True, timeout=90)
            stderr = failed.stderr.lower()
            assert failed.returncode != 0 and not failed.stdout and PROGRAM.encode() in stderr, failed
            if state == "bad-digest":
                assert b"checksum" in stderr or b"digest" in stderr, failed.stderr
            else:
                assert b"no such file or directory" in stderr or b"not found" in stderr, failed.stderr
            assert not list(work.glob("answer with spaces.txt*"))
            assert not (work / "unexpected-nyxid").exists()
            folder = output / name
            folder.mkdir()
            (folder / "stderr").write_bytes(failed.stderr)
            records[name] = {"argv": list(argv[:-2] if verb == "ask" else argv),
                             "exit": failed.returncode, "stderr": digest(failed.stderr)}
    return records


def document_argv(host, *, historical=False):
    return {path: {verb: documented((host / path).read_bytes(), path, verb, historical=historical)
                   for verb in COMMANDS} for path in SITES}


def exercise(repo, selection, archive, native_archive, parent, output):
    assert not output.exists()
    output.mkdir(parents=True)
    asset = selection["release"]["files"][selected_asset()]
    checked_bytes(native_archive, asset["sha256"])
    binary = binary_digest(native_archive)
    if "binary_sha256" in asset:
        assert binary == asset["binary_sha256"]
    contracts = [line.split("(")[0].strip() for line in selection["baseline"]["original_names"]]
    states = selection["states"]
    assert set(states) == set(STATE_ORDER)
    summary = {}
    historical = parent / "historical"
    materialize(repo, states["historical"], historical)
    historical_env = isolated_env(historical, parent)
    original, history = original_module(historical, archive, selection, historical_env)
    sys.modules[original.__name__] = original
    for state in STATE_ORDER:
        host = parent / state
        evidence = output / state
        evidence.mkdir()
        if state == "historical":
            results = {}
            for document in SITES:
                key = "claude" if document == CLAUDE else "spec"
                run = command_runner(host, document, historical=True)
                results[key] = all_contracts(original, run, historical_env,
                                             evidence / (key + ".log"), contracts)
            summary[state] = history | {"contracts": results, "argv": document_argv(host, historical=True)}
            continue
        materialize(repo, states[state], host)
        env = isolated_env(host, parent)
        has_lock = state == "candidate" and selection["aggregate"] is not None
        assert (host / LOCK).exists() == has_lock
        if has_lock:
            assert read(host / LOCK) == selection["aggregate"]
        if state == "withdrawn":
            assert not (host / PROFILE).exists()
        else:
            expected = profile(selection["release"], local=selection["local"])
            if state == "bad-digest":
                expected = bad_profile(expected)
            assert (host / PROFILE).read_bytes() == expected
        if state in ("withdrawn", "bad-digest"):
            summary[state] = {"negative": negative(host, env, state, evidence)}
            continue
        # Trigger installation through the documented entry, in an empty isolated mise store.
        sanity = original.NyxContracts()
        with patch.object(tempfile, "tempdir", env["TMPDIR"]):
            sanity.setUp()
        try:
            fake = sanity.fake
            command = argv_for((host / SPEC).read_bytes(), SPEC, "pools", ())
            first = subprocess.run(command, cwd=host, env=env | {"NYX_CLI": str(sanity.cli),
                                   "FAKE_DIR": str(fake)}, capture_output=True, timeout=120, check=True)
            assert b"NYX_POOLS chosen=big-pool" in first.stdout and not first.stderr
        finally:
            sanity.doCleanups()
        selected = subprocess.check_output(["mise", "--quiet", "exec", TOOL, "--", "which", PROGRAM],
                                          cwd=host, env=env, text=True).strip()
        executable = Path(selected).resolve()
        assert executable.is_relative_to(Path(env["MISE_DATA_DIR"])) and digest(executable.read_bytes()) == binary
        cases = {}
        for document in SITES:
            key = "claude" if document == CLAUDE else "spec"
            run = command_runner(host, document)
            legacy_run = command_runner(historical, document, historical=True)
            results = all_contracts(original, run, env, evidence / (key + ".log"), contracts)
            comparisons = {name: differential(original, legacy_run, run, env, name, evidence / key / name)
                           for name in DIFFERENTIAL}
            cases[key] = {"contracts": results, "parity": comparisons}
        assert not (host / "tools").exists() and not (host / ".fixture/unexpected-nyxid").exists()
        summary[state] = {"callers": cases, "archive_sha256": asset["sha256"], "binary_sha256": binary,
                          "aggregate_lock": has_lock, "installed_tools": False,
                          "argv": document_argv(host)}
    assert not (historical / ".fixture/unexpected-nyxid").exists()
    save(output / "results.json", {
        "lane": selection["lane"], "states": states, "head": selection["head"], "local": selection["local"],
        "runner": platform.system(), "arch": platform.machine(), "platform": selected_asset(),
        "binary_sha256": binary, "observations": summary,
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("repo", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--legacy-archive", type=Path)
    parser.add_argument("--native-archive", type=Path)
    args = parser.parse_args()
    selection = read(args.candidate)
    with tempfile.TemporaryDirectory(prefix="nyx-replay-", dir=args.output.parent) as temp:
        parent = Path(temp).resolve()
        pin = selection["legacy_pin"]
        legacy = args.legacy_archive or download(
            f'https://github.com/the-omega-institute/trureturing-tools/releases/download/{pin["version"]}/{LEGACY_ASSET}',
            parent / LEGACY_ASSET, pin["sha256"])
        checked_bytes(legacy, pin["sha256"])
        asset = selection["release"]["files"][selected_asset()]
        native = args.native_archive or download(asset["download"], parent / asset["asset"], asset["sha256"])
        exercise(args.repo, selection, legacy.resolve(), native.resolve(), parent, args.output)


if __name__ == "__main__":
    main()
