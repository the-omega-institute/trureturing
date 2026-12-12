"""Replay the archived initializer and the host's one-profile rollback against real Git locks."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile


def verify(work, prior, candidate, policy, profiles):
    def git(root, *args):
        return subprocess.check_output(["git", "-C", root, *args], text=True).strip()
    host, linked, target = work / "primary", work / "linked", work / "new checkout"
    host.mkdir()
    git(host, "init", "-qb", "dev")
    for name, value in profiles.items():
        dest = host / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(value)
    config = host / ".chrono-harness/worktree.json"
    config.parent.mkdir()
    config.write_bytes(policy)
    git(host, "add", ".")
    git(host, "-c", "user.name=Fixture", "-c", "user.email=fixture@invalid", "commit", "-qm", "Pinned downstream")
    git(host, "worktree", "add", "-q", "--detach", linked, "HEAD")
    alias = work / "alias"
    alias.symlink_to(work, target_is_directory=True)
    marker = work / "child.json"
    child = [sys.executable, "-c",
             "import os,json,sys; from pathlib import Path; "
             "Path(sys.argv[1]).write_text(json.dumps([os.getcwd(),sys.argv[3:],os.getenv('GIT_DIR'),"
             "os.getenv('UseSharedCompilation'),sys.stdin.read()])); "
             "print('started'); print('checkout initialization is busy',file=sys.stderr);sys.exit(int(sys.argv[2]))",
             str(marker), "37", "", "--", "with spaces"]
    env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(work), "MISE_CEILING_PATHS": str(work),
                        "WORKTREE_AGENT_ID": "codex:lease-replay"}
    entry = linked / "tools/scripts/worktree/worktree_protocol.py"
    old_module = entry.with_name("worktree_maintenance.py")
    profile = linked / "Meta/worktree-allocator/initialization"
    away = work / "disabled"
    def invoke(path, argv):
        marker.unlink(missing_ok=True)
        return subprocess.run([sys.executable, "-B", entry, "--source", linked, "--no-agent-summary",
                               "initialize", "--path", path, "--", *argv], cwd=work, env=env,
                              input="stdin payload", capture_output=True, text=True, timeout=900)
    rows = {}
    for state in ("original", "selected", "rollback", "restored"):
        with tarfile.open(prior if state == "original" else candidate) as arc:
            files = [m for m in arc if m.name.startswith("tools/scripts/worktree/") or
                     m.name == "tools/scripts/maintenance_log.py"]
            arc.extractall(linked, members=files, filter="data")
        if state in ("original", "rollback"):
            profile.rename(away)
        else:
            away.rename(profile)
            old_module.unlink()
        # Each state starts with a newly created lock directory in this test repository.
        locks = host / ".git/worktree-initialization"
        if locks.is_dir():
            for old_lock in locks.iterdir():
                assert old_lock.name.endswith(".lock") and old_lock.is_file()
                old_lock.unlink()
            locks.rmdir()
        started = invoke(target,child)
        assert started.returncode == 37 and started.stdout == "started\n", (state,started)
        assert json.loads(marker.read_bytes()) == [str(work), ["","--","with spaces"], None, "false", "stdin payload"]
        code73 = invoke(target,[*child[:4], "73", *child[5:]])
        assert (code73.returncode,code73.stdout,code73.stderr) == (73,"started\n","checkout initialization is busy\n"), (state,code73)
        lock = host / ".git/worktree-initialization" / (hashlib.sha256(os.fsencode(target)).hexdigest()+".lock")
        assert (locks.stat().st_mode & 0o777,lock.stat().st_mode & 0o777)==(0o700,0o600), state
        with lock.open("r+") as held:
            fcntl.flock(held,fcntl.LOCK_EX | fcntl.LOCK_NB)
            busy = invoke(alias/target.name,child)
            assert not marker.exists() and busy.returncode == 73
            other = invoke(work/"other checkout",child)
            assert other.returncode == 37 and marker.exists()
        released = invoke(target,child)
        assert released.returncode == 37 and marker.exists()
        missing = invoke(target,[work/"nonexistent-program"])
        assert not marker.exists() and missing.returncode == 73
        for result in (busy,missing):
            assert result.stdout == "" and result.stderr.count("WORKTREE_AGENT_PENDING ")==1 and result.stderr.count("WORKTREE_RETAINED ")==1, (state,result)
            assert result.stderr.index("WORKTREE_AGENT_PENDING ") < result.stderr.index("WORKTREE_RETAINED ")
        rows[state]=dict(child=started.returncode,child73=code73.returncode,child73_stderr=code73.stderr,
                         busy=busy.stderr,other=other.returncode,released=released.returncode,missing=missing.stderr,
                         selected_profile=profile.is_dir(),legacy_module=old_module.is_file(),directory_mode='0700',lock_mode='0600')
    return rows
