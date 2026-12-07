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
