"""Run the two pinned plan entry points through the actual installed catalog command."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from replay import (BASELINE, ORDINARY_PIN, aggregate, cases, check_matrix, digest,
                    fixture_run, historical)

ACTION = ".github/actions/lean-publication-plan/action.yml"
PROFILE = "Meta/compiler-release-catalog/mise.toml"
REPO = "the-omega-institute/trureturing"
CALLERS = (".github/workflows/ci-compiler-release-writer.yml",
           ".github/workflows/ci-lean-module-publication.yml")
TOOL = "http:trureturing-compiler-cache"
ASSET = {"Linux": "linux-aarch64", "Darwin": "macos-aarch64"}
ORDINARY = BASELINE["ordinary"]


def git(work, *args):
    return subprocess.check_output(["git", "-C", work, *args])


def checkout(work, sha, store):
    work.mkdir(parents=True)
    git(work, "init", "-q")
    if store:
        (work / ".git/objects/info/alternates").write_text(str(store / "objects") + "\n")
    else:
        git(work, "remote", "add", "origin", f"https://github.com/{REPO}.git")
        git(work, "config", "remote.origin.promisor", "true")
        git(work, "config", "remote.origin.partialclonefilter", "blob:none")
        git(work, "fetch", "-q", "--depth=1", "--filter=blob:none", "--no-tags", "origin", sha)
    git(work, "update-ref", "--no-deref", "HEAD", sha)
    assert git(work, "cat-file", "-t", "HEAD") == b"commit\n"


def show(work, path):
    return git(work, "show", f"HEAD:{path}")


def command(action):
    tail = action.split("    - name: Open the pinned compiler Release before computing the plan\n", 1)[1]
    block = tail.split("\n    - ", 1)[0]
    assert "if: inputs.kind == 'compiler'" in block and "GH_TOKEN: ${{ github.token }}" in block
    run = block.split("      run: |\n", 1)[1]
    return "".join(line[8:] if line.startswith("        ") else line for line in run.splitlines(keepends=True)) + "\n"


def install(profile, root):
    env = os.environ | {
        "MISE_TRUSTED_CONFIG_PATHS": str(profile),
        "MISE_CEILING_PATHS": str(profile.parent.parent),
    }
    prefix = ["mise", "-C", profile.parent]
    subprocess.run(prefix + ["install", TOOL], check=True, env=env, cwd=root, stdout=subprocess.DEVNULL)
    binary = subprocess.check_output(prefix + ["which", "trureturing-compiler-publication"],
                                     env=env, cwd=root, text=True).strip()
    assert Path(binary).is_file()
    return digest(Path(binary))


def archive_path(args, pin):
    if args.archives:
        return args.archives / ("ordinary.tar.gz" if pin == ORDINARY_PIN or pin["sha256"] == ORDINARY_PIN["sha256"]
                                else "fixed.tar.gz")


def replay(args, parent, config):
    controller = parent / "controller"
    historical_controller = parent / "historical"
    work = parent / "workspace"
    checkout(controller, config["head"], args.store)
    checkout(historical_controller, config["base"], args.store)
    checkout(work, ORDINARY, args.store)
    assert controller.joinpath(".git/HEAD").read_text().strip() == config["head"]
    historical_shell = command(show(historical_controller, ACTION).decode())
    assert historical_shell == BASELINE["step"]["run"]
    old = historical(historical_shell)
    original_pin = json.loads(show(work, "Meta/tools-release.json"))
    assert original_pin["sha256"] == ORDINARY_PIN["sha256"]
    tools = aggregate(original_pin, work, archive_path(args, original_pin))
    assert digest(tools / "scripts/worktree/lean_module_remote.py") == BASELINE["source_sha256"]
    anchor = check_matrix(old, work, ORDINARY)
    shutil.rmtree(tools)

    ctrl_checkout = work / "release-workflow"
    ctrl_checkout.mkdir()
    (ctrl_checkout / ".git").symlink_to(controller / ".git")
    profile = ctrl_checkout / PROFILE
    profile.parent.mkdir(parents=True)
    profile.write_bytes(show(controller, PROFILE))
    installed_pin = tomllib.loads(profile.read_text())["tools"][TOOL]
    asset_name = f"trureturing-compiler-cache-{ASSET[platform.system()]}.tar.gz"
    platform_key = {"Linux": "linux-arm64", "Darwin": "macos-arm64"}[platform.system()]
    asset = installed_pin["platforms"][platform_key]
    assert asset["checksum"] == "sha256:" + config["release"]["files"][asset_name]
    assert asset["url"].endswith(f"/{config['release']['tag']}/{asset_name}")
    test_pin = profile.read_bytes()
    if args.local_url:
        assert config["local"] and platform.system() == "Darwin"
        profile.write_text(profile.read_text().replace(asset["url"], args.local_url))
    new = historical(command(show(controller, ACTION).decode()))
    candidate_exe = install(profile, work)
    recorded = {}
    historical_pin = json.loads(show(historical_controller, "Meta/tools-release.json"))
    for index, caller in enumerate(CALLERS):
        original_workflow = show(historical_controller, caller).decode()
        candidate_workflow = show(controller, caller).decode()
        assert candidate_workflow.replace(f"            /{PROFILE}\n", "") == original_workflow
        assert "uses: ./release-workflow/.github/actions/lean-publication-plan" in candidate_workflow
        # The writer plans the pinned host source and the shared plan accepts a distinct input source.
        source = config["base"] if index == 0 else ORDINARY
        assert source != config["head"]
        if not args.store and source != ORDINARY:
            git(work, "fetch", "-q", "--depth=1", "--filter=blob:none", "--no-tags", "origin", source)
        git(work, "update-ref", "--no-deref", "HEAD", source)
        assert git(work, "rev-parse", "HEAD").decode().strip() == source
        pin = historical_pin if index == 0 else original_pin
        tools = aggregate(pin, work, archive_path(args, pin))
        original = check_matrix(old, work, source)
        actual = check_matrix(new, work, source, profile)
        assert original == actual
        poison = tools / "scripts/worktree/lean_module_remote.py"
        poison.write_text("from pathlib import Path\nPath('old-catalog-called').touch()\nraise SystemExit(97)\n")
        result, _ = fixture_run(old, work, [])
        assert result["exit"] == 97 and (work / "old-catalog-called").is_file()
        (work / "old-catalog-called").unlink()
        poisoned = check_matrix(new, work, source, profile)
        assert poisoned == original and not (work / "old-catalog-called").exists()
        shutil.rmtree(tools)
        retired = check_matrix(new, work, source, profile)
        assert retired == original and not tools.exists()

        pinned = profile.read_bytes()
        profile.write_bytes(args.rollback.read_bytes())
        rollback_exe = install(profile, work)
        result, stderr = fixture_run(new, work, [], profile=profile)
        assert rollback_exe != candidate_exe and result["exit"] == 1 and not result["requests"] \
            and not result["stdout"] and "usage: trureturing-compiler-publication checkout|" in stderr, (result, stderr)
        profile.write_bytes(pinned)
        assert install(profile, work) == candidate_exe
        restored = check_matrix(new, work, source, profile)
        assert restored == original
        recorded[caller] = dict(source=source, aggregate_pin=pin, original=original, installed=actual,
                                poisoned=poisoned, retired=retired, restored=restored,
                                rollback={"executable": rollback_exe, "exit": result["exit"],
                                          "diagnostic": stderr.strip()})
        if args.local_url is None:
            assert profile.read_bytes() == test_pin
    print("Both workflow callers matched the ten-case baseline after install, retirement and restoration.")
    return dict(lane=config["lane"], base=config["base"], head=config["head"], controller=os.environ.get("GITHUB_SHA"),
                run=os.environ.get("GITHUB_RUN_ID"), attempt=os.environ.get("GITHUB_RUN_ATTEMPT"),
                system=platform.system(), machine=platform.machine(), asset=asset_name,
                asset_sha256=asset["checksum"].removeprefix("sha256:"), executable=candidate_exe,
                profile_sha256=hashlib.sha256(test_pin).hexdigest(),
                baseline=anchor, callers=recorded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", type=Path)
    parser.add_argument("rollback", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument("--store", type=lambda value: Path(value).resolve())
    parser.add_argument("--archives", type=lambda value: Path(value).resolve())
    parser.add_argument("--local-url")
    args = parser.parse_args()
    with TemporaryDirectory(dir=os.environ.get("RUNNER_TEMP")) as tmp:
        result = replay(args, Path(tmp), json.loads(args.config.read_bytes()))
    args.result.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
