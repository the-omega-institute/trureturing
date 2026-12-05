#!/usr/bin/env python3
"""Replay the protected checkpoint commands with the released Lean and Reg owners."""
import argparse
from contextlib import contextmanager
import functools
import fcntl
import hashlib
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Thread
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
try:
    import checkpoint as fixture
except ModuleNotFoundError:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "adoption"))
    import replay as fixture

ACTION = ".github/actions/lean-cache-release-seed/action.yml"
PROFILE = "Meta/checkpoint-workspace/mise.toml"
CHECKPOINT = "Meta/release-checkpoint/mise.toml"
BUILD_PROFILE = "Meta/lean-build-workspace/mise.toml"
AGGREGATE = "Meta/tools-release.json"
RUNTIME = "trureturing-compiled-judge-runtime"
REG_TOOL = "trureturing-reg-workspace"
SCOPE = ".config/mise/conf.d"
CONDITION = "hashFiles('Meta/tools-release.json') == '' && (inputs.checkpoint-run != '' || inputs.checkpoint-seconds != '0')"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args, cwd, env, status=0, diagnostic=""):
    result = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=150)
    if result.returncode != status or diagnostic not in result.stderr + result.stdout:
        raise RuntimeError((args, status, result.returncode, diagnostic, result.stdout[-4000:], result.stderr[-4000:]))
    return result.stdout


def tree(path):
    return {name.relative_to(path).as_posix():
            [fixture.sha(name), name.stat().st_ino, name.stat().st_mtime_ns]
            for name in path.rglob("*") if name.is_file()}


def configuration(config):
    host = fixture.host
    base = host(ACTION)
    action = host(ACTION, config["head"])
    selected, = re.findall(rb"(?ms)^    - id: checkpoint_workspace\n.*?(?=^    - )", action)
    assert action.replace(selected, b"", 1) == base
    assert b"      if: " + CONDITION.encode() + b"\n" in selected
    assert action.index(b"Validate and install the dependency seed") < action.index(selected)
    assert action.index(selected) < action.index(b"Resolve the Reg interface") < action.index(b"    - id: resumed")
    assert fixture.bodies(base) == fixture.bodies(action)
    assert host(CHECKPOINT, config["head"]) == host(CHECKPOINT, config["rollback"]) == host(CHECKPOINT)
    assert sha(host(CHECKPOINT)) == config["checkpoint_sha256"]
    diff = subprocess.check_output(["git", "-C", fixture.REPO, "diff", "--name-only",
                                    config["head"], config["rollback"]], text=True).splitlines()
    assert diff == [PROFILE]
    step = selected.split(b"      run: |\n")[1]
    reg, = re.findall(rb"(?m)^      run: (lake -d Reg env true)\n", action)
    pin = host(PROFILE, config["head"])
    old = host(PROFILE, config["rollback"])
    assert sha(pin) == config["pin_sha256"] and sha(old) == config["rollback_sha256"]
    return "\n".join(line[8:] for line in step.decode().splitlines()), reg.decode(), pin, old


@contextmanager
def local_assets(path, work):
    if path is None:
        yield lambda data: data
        return
    checkpoint = path.parent
    roadmap = checkpoint.parent
    mac = "macos-aarch64"
    published = roadmap / "lean-optimize-mathlib/direct-command/adoption/publication/public"
    installed = roadmap / "compiler-layer-commands/coexistence/mise-data/installs"
    assets = {
        ("compiled-judge-runtime-v0.1.0-alpha.10.pr.196", f"{RUNTIME}-{mac}.tar.gz"):
            checkpoint / "assets/registered-runtime.tar.gz",
        ("compiled-judge-runtime-v0.1.0-beta.1.pr.205", f"{RUNTIME}-{mac}.tar.gz"):
            published / f"{RUNTIME}-{mac}.tar.gz",
        ("compiled-judge-runtime-v0.1.0-beta.3", f"{RUNTIME}-{mac}.tar.gz"):
            path / "scratch/candidate.tar.gz",
        ("compiler-cache-v0.1.0-alpha.15.pr.206", f"trureturing-compiler-cache-{mac}.tar.gz"):
            checkpoint / "publication/public" / f"trureturing-compiler-cache-{mac}.tar.gz",
        ("reg-workspace-v0.1.0-alpha.2.pr.81", f"{REG_TOOL}-{mac}"):
            installed / f"http-{REG_TOOL}/0.1.0-alpha.2.pr.81/{REG_TOOL}",
        ("inspector-v0.1.0-alpha.5.pr.123", f"trureturing-lean-report-{mac}.tar.gz"):
            checkpoint / "assets/inspector.tar.gz",
    }
    http = work / "assets"
    for (tag, filename), target in assets.items():
        (http / tag).mkdir(parents=True, exist_ok=True)
        (http / tag / filename).symlink_to(target)
    with ThreadingHTTPServer(("127.0.0.1", 0),
                             functools.partial(SimpleHTTPRequestHandler, directory=http)) as server:
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        def redirect(data):
            def replace(match):
                key = tuple(part.decode() for part in match.groups())
                if key[0].startswith("compiled-judge-runtime-v0.1.0-beta.3.local."):
                    key = ("compiled-judge-runtime-v0.1.0-beta.3", key[1])
                if key not in assets:
                    return match[0]
                return f"http://127.0.0.1:{server.server_port}/{'/'.join(key)}".encode()
            return re.sub(rb"https://github\.com/the-omega-institute/trureturing-harness-lean/releases/download/([^/\"\s]+)/([^/\"\s]+)", replace, data)
        try:
            yield redirect
        finally:
            server.shutdown()
            thread.join()


def exercise(work, config, redirect, aggregate, archive):
    app, write, products = fixture.fixture(work, aggregate=aggregate)
    register, resolve, current, previous = configuration(config)
    write(PROFILE, redirect(current))
    write(CHECKPOINT, redirect(fixture.host(CHECKPOINT)))
    write(BUILD_PROFILE, redirect(fixture.host(BUILD_PROFILE)))
    for file in ("reg-interface.toml", "reg-workspace.toml"):
        path = f"{SCOPE}/{file}"
        write(path, redirect(fixture.host(path)))
    env = fixture.isolated_env(app, work)
    # The worktree uses the production Reg pins even if the calling shell has a Reg override.
    for key in ("TRURETURING_REG_CONFIG_DIR", "TRURETURING_INTERFACE_INVENTORY", "TRURETURING_REG_MANIFEST"):
        env.pop(key, None)
    runner = work / "runner"
    runner.mkdir()
    sha_commit = fixture.git(app, "rev-parse", "HEAD")
    ref = "refs/heads/integration-ci-checkpoint-workspace-fixture-tests"
    repo = "the-omega-institute/trureturing"
    env |= dict(GITHUB_WORKSPACE=str(app), RUNNER_TEMP=str(runner), GITHUB_REPOSITORY=repo,
                GITHUB_REF=ref, GITHUB_REF_PROTECTED="true", GITHUB_EVENT_NAME="workflow_dispatch",
                GITHUB_WORKFLOW_REF=repo + "/.github/workflows/ci-publication-verify.yml@" + ref,
                STRATALINT_CACHE_SOURCE_VALIDATED="true", STRATALINT_CACHE_SOURCE_REF=ref,
                STRATALINT_CACHE_SOURCE_COMMIT=sha_commit, STRATALINT_CACHE_CHECKED_OUT_SHA=sha_commit,
                STRATALINT_CACHE_WRITES="true", STRATALINT_SHARD_VERIFICATION="release-none",
                GITHUB_RUN_ID="17", GITHUB_RUN_ATTEMPT="1", ANCHOR=sha_commit, RESUMED="0",
                PREVIOUS_RUN="17", PREVIOUS_ATTEMPT="1")
    checkpoint = fixture.bodies(fixture.host(ACTION, config["head"]))
    build = app / ".lake/build"
    artifact = runner / "lean-release-checkpoint-out"
    incoming = runner / "lean-release-checkpoint-in"
    module = build / "lib/lean/D5/Fixture.olean"
    traps = work / "forbidden"
    traps.mkdir()
    for name in ("lean", "lake", "dotnet", "make", "gh", "curl"):
        path = traps / name
        path.write_text("#!/bin/sh\necho unexpected command >&2\nexit 91\n")
        path.chmod(0o755)

    cases = []
    def shell(label, body, status=0, diagnostic="", updates=None):
        output = runner / (label + ".out")
        run(["bash", "-e", "-o", "pipefail", "-c", body], app,
            env | {"GITHUB_OUTPUT": str(output)} | (updates or {}), status, diagnostic)
        value = output.read_text() if output.exists() else ""
        cases.append({"name": label, "exit": status, "output": value})
        print(work.name, label, status, flush=True)
        return value

    def registration(label, status=0, diagnostic=""):
        before = tree(app / ".lake")
        result = shell(label, register, status, diagnostic, {"PATH": str(traps) + os.pathsep + env["PATH"]})
        assert tree(app / ".lake") == before, "registration changed compiled products or dependency checkout"
        return result

    def reg_interface():
        interface = fixture.install_asset(app, env, SCOPE, "http:trureturing-interface-inventory",
                                          "trureturing-interface-inventory", "reg-interface.toml")
        shell("lake-reg-interface", resolve)
        binding = json.loads(run([interface, app], app, env))
        assert binding["source_dir"].startswith(".lake/packages/leanInspectorInterface/") and binding["sources"]
        return {"interface_binary": fixture.sha(interface), "source_dir": binding["source_dir"],
                "sources": len(binding["sources"])}

    assert not (app / "tools").exists()
    module.parent.mkdir(parents=True, exist_ok=True)
    module.write_bytes(products["Fixture"])
    if aggregate:
        assert (app / AGGREGATE).is_file()
        run([sys.executable, ".github/scripts/install-tools.py", "--archive", archive], app, env)
        stamp = (app / "tools/.release-sha256").read_bytes()
    else:
        assert not (app / AGGREGATE).exists()
        registration("register-writer")
        assert not (app / "tools/StrataLint.Lean").exists() and not (app / "tools/.release-sha256").exists()
    reg = reg_interface()
    assert "available=1\n" in shell("pack", checkpoint["checkpoint"])
    archive_tree = fixture.tree(artifact)
    shutil.copytree(artifact, incoming)
    module.unlink()

    if not aggregate:
        shutil.rmtree(app / "tools")
        assert not (app / "tools").exists()
        original_incoming = fixture.tree(incoming)
        shell("missing-workspace", checkpoint["resumed"], 1, "incompatible Actions shard index binding",
              {"GITHUB_RUN_ATTEMPT": "2"})
        assert fixture.tree(incoming) == original_incoming and not module.exists()
        write(PROFILE, redirect(previous))
        registration("isolated-rollback", 2, "--host-root")
        assert fixture.tree(incoming) == original_incoming and not (app / "tools").exists()
        assert (app / CHECKPOINT).read_bytes() == redirect(fixture.host(CHECKPOINT))
        write(PROFILE, redirect(current))
        lock = app / "build/tools-releases/install.lock"
        with lock.open("a") as writer:
            fcntl.flock(writer, fcntl.LOCK_EX)
            registration("busy-install-lock", 1, "tools installation guard is busy")
        assert not (app / "tools").exists()
        registration("register-fresh-receiver")
        registration("register-warm-receiver")
        assert reg_interface() == reg
        owner = fixture.install_asset(app, env, SCOPE, "http:trureturing-reg-workspace",
                                      REG_TOOL, "reg-workspace.toml")
        pins = json.loads(run([owner, "check", app], app, env))
        assert pins.get("leanInspectorInterface") and pins.get("omegamath"), pins
        reg |= {"workspace_binary": fixture.sha(owner), "overrides": pins}
    restored = shell("restore", checkpoint["resumed"], updates={"GITHUB_RUN_ATTEMPT": "2"})
    assert "available=1\n" in restored and module.read_bytes() == products["Fixture"]
    assert not (incoming / "payload").exists()
    if aggregate:
        assert (app / "tools/.release-sha256").read_bytes() == stamp
    return {"cases": cases, "reg": reg, "fixture": sha_commit, "olean_sha256": fixture.sha(module),
            "checkpoint": archive_tree, "aggregate": aggregate}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("repository", type=Path)
    parser.add_argument("--local", type=Path)
    args = parser.parse_args()
    config = json.loads(args.config.read_bytes())
    fixture.CONFIG = config
    fixture.REPO = args.repository.resolve()
    local = args.local.resolve() if args.local else None
    fixture.LOCAL = local.parent if local else None
    assert config["local"] == bool(local)
    args.results.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="checkpoint-registration-", dir=os.environ.get("RUNNER_TEMP")) as temp:
        work = Path(temp)
        source = json.loads(fixture.host(AGGREGATE))
        archive = work / "aggregate.tar.gz"
        if local:
            for source_archive in (
                local.parent / "assets/historical-tools.tar.gz",
                local.parent.parent / "compiler-layer-commands/coexistence/current-archive/trureturing-tools.tar.gz",
            ):
                if fixture.sha(source_archive) == source["sha256"]:
                    archive.symlink_to(source_archive)
                    break
        fixture.download("https://github.com/the-omega-institute/trureturing-tools/releases/download/"
                         + source["version"] + "/trureturing-tools.tar.gz", archive, source["sha256"])
        with local_assets(local, work) as redirect:
            rows = {}
            for label, aggregate in (("fresh", False), ("aggregate", True)):
                case = work / label
                case.mkdir()
                rows[label] = exercise(case, config, redirect, aggregate, archive)
                shutil.rmtree(case)
    result = dict(config_sha256=sha(args.config.read_bytes()), host=config["head"], rollback=config["rollback"],
                  runtime_source=config["runtime_source"], run=os.environ.get("GITHUB_RUN_ID"),
                  attempt=os.environ.get("GITHUB_RUN_ATTEMPT"), workflow_head=os.environ.get("GITHUB_SHA"),
                  machine=platform.machine(), system=platform.system(), results=rows)
    (args.results / "results.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
