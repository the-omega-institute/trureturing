"""Run the two named-removal callers on a Linux host using the six measured cases."""
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path


def git(repo, *args, **kwargs):
    return subprocess.check_output(["git", "-C", repo, *args], **kwargs)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def commit(host, message):
    git(host, "add", "-f", ".")
    git(host, "commit", "-qm", message)
    return git(host, "rev-parse", "HEAD").decode().strip()


def state(host):
    return (
        git(host, "worktree", "list", "--porcelain"),
        git(host, "for-each-ref", "--format=%(refname) %(objectname)"),
    )


def trial(host, root, env, spec, names, caller):
    args = ["make", "--no-print-directory", "worktree-remove", "NAMES=" + names]
    if caller == "explicit":
        args.append("WORKTREE_CLEANUP=legacy")
    before = state(host)
    assert (root / "clean").is_dir()
    result = subprocess.run(args, cwd=host, env=env, capture_output=True, timeout=300)
    output = result.stdout.decode().replace(str(root), "$FIXTURE").splitlines()
    summaries = [line for line in output if line.startswith("WORKTREE_REMOVE_RESULT")]
    assert (result.returncode, summaries) == (spec["exit"], [spec["summary"]]), (args, output, result.stderr.decode())
    items = []
    for line in output:
        if line.startswith("{"):
            record = json.loads(line)
            if "outcome" in record:
                if record["outcome"] == "removed":
                    assert record.pop("head") == git(host, "rev-parse", "clean").decode().strip()
                items.append(record)
    assert items == spec["items"], (args, items, spec["items"])
    after = state(host)
    assert before[1] == after[1]
    if result.returncode:
        assert before == after and (root / "clean").is_dir()
    else:
        assert not (root / "clean").exists()
        assert b"worktree " + os.fsencode(root / "clean") not in after[0].splitlines()
    assert not any((host / name).exists() for name in ("Meta/tools-release.json", "tools/.release-sha256", "build/tools-releases"))
    return {"argv": args, "exit": result.returncode, "summary": summaries[0], "items": items}


def exercise(source, config, root, caller):
    host = root / "main"
    host.mkdir()
    for name, expected in config["files"].items():
        target = host / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / name, target)
        assert sha(target.read_bytes()) == expected
    git(host, "init", "-qb", "dev")
    git(host, "config", "user.email", "fixture@example.org")
    git(host, "config", "user.name", "Named removal fixture")
    if caller == "explicit":
        git(host, "apply", "-", input=config["patch"].encode())
        assert sha((host / "Makefile").read_bytes()) == config["explicit_makefile_sha256"]
    profile_name = ".config/mise/conf.d/chrono-worktree.toml"
    profile = host / profile_name
    old_pin = profile.read_bytes()
    commit(host, "Host caller and its previous Worktree release")
    profile.write_text(config["candidate_pin"])
    head = commit(host, "Adopt the issued Worktree pin")
    profile.write_bytes(old_pin)
    rollback = commit(host, "Roll back only the Worktree pin")
    profile.write_text(config["candidate_pin"])
    restored = commit(host, "Restore the issued Worktree pin")
    assert git(host, "rev-parse", head + "^{tree}") == git(host, "rev-parse", restored + "^{tree}")
    assert git(host, "diff", "--name-only", head, rollback).decode().splitlines() == [profile_name]
    for folder in ["first", "second"]:
        (root / folder).mkdir()
        git(host, "worktree", "add", "-qb", folder + "-ambiguous", root / folder / "ambiguous", head)
    env = os.environ.copy()
    for key in ("NAMES", "FORCE", "WORKTREE_CLEANUP", "WORKTREE_PROTOCOL", "MAKEFLAGS", "MFLAGS"):
        env.pop(key, None)
    env.update(MISE_TRUSTED_CONFIG_PATHS=str(root), MISE_CEILING_PATHS=str(root), WORKTREE_AGENT_ID="codex:named-removal")
    modes = {}
    for mode, rev in [("released", head), ("rollback", rollback), ("restored", restored)]:
        git(host, "checkout", "-q", "--detach", rev)
        if mode == "released":
            git(host, "worktree", "add", "-qb", "clean", root / "clean", rev)
        else:
            git(host, "worktree", "add", "-q", root / "clean", "clean")
        tool = "http:chrono-worktree"
        subprocess.run(["mise", "install", tool], cwd=host, env=env, check=True)
        executable = subprocess.check_output(["mise", "which", "chrono-worktree", "--tool", tool], cwd=host, env=env, text=True).strip()
        installed = sha(Path(executable).read_bytes())
        pin = tomllib.loads(profile.read_text())["tools"][tool]
        assert pin["platforms"]["linux-x64"]["checksum"] == "sha256:" + installed
        samples = {}
        for label, names in config["names"]:
            samples[label] = trial(host, root, env, config["expected"][mode][label], names, caller)
        modes[mode] = {"rev": rev, "version": pin["version"], "binary_sha256": installed, "samples": samples}
    assert modes["released"]["binary_sha256"] == modes["restored"]["binary_sha256"] != modes["rollback"]["binary_sha256"]
    return modes


if __name__ == "__main__":
    checkout = Path.cwd()
    fixture = Path(__file__).resolve().parent
    config = json.loads((fixture / "cases.json").read_bytes())
    assert (platform.system(), platform.machine()) == ("Linux", "x86_64")
    report = {"base": config["base"], "host": platform.platform(), "callers": {}}
    for caller in ["ordinary", "explicit"]:
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as tmp:
            report["callers"][caller] = exercise(checkout, config, Path(tmp).resolve(), caller)
    Path(sys.argv[1]).write_text(json.dumps(report, indent=2) + "\n")
