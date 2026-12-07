"""Run the explicit Make sweep on aged, moved and Git-protected disposable registrations."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import tomllib


def git(repo, *args, **kwargs):
    return subprocess.check_output(["git", "-C", repo, *args], **kwargs)


def measure(repo, revision, mode):
    paths = ("Makefile", ".gitignore", ".chrono-harness/worktree.json", ".chrono-harness/worktree-maintenance.json",
             "Meta/worktree-sweep/legacy/mise.toml", "Meta/worktree-sweep/legacy/source/mise.toml")
    pair = platform.system(), platform.machine()
    key = {("Darwin", "arm64"): "macos-arm64", ("Linux", "x86_64"): "linux-x64"}.get(pair)
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch).resolve()
        host = root / "main"
        host.mkdir()
        for name in paths:
            path = host / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(git(repo, "show", revision + ":" + name))
        git(host, "init", "-qb", "dev")
        for setting, value in (("user.name", "Fixture"), ("user.email", "fixture@example.org"), ("core.hooksPath", "/dev/null")):
            git(host, "config", setting, value)
        git(host, "add", "-f", ".")
        env = {k:v for k,v in os.environ.items() if k not in ("MAKEFLAGS", "MFLAGS", "WORKTREE_CLEANUP", "BASE", "FORCE", "NAMES")}
        env.update(MISE_TRUSTED_CONFIG_PATHS=str(root), MISE_CEILING_PATHS=str(root), WORKTREE_AGENT_ID="codex:explicit-sweep-review")
        stamp = "2001-01-01T00:00:00Z"
        git(host, "commit", "-qm", "Old host", env=env | dict(GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp))
        old = git(host, "rev-parse", "HEAD").decode().strip()
        git(host, "commit", "--allow-empty", "-qm", "Fresh host")
        anchor = "refs/remotes/origin/dev"
        git(host, "update-ref", anchor, "HEAD")
        for name in ("old", "dirty", "locked", "displaced", "recent"):
            git(host, "worktree", "add", "-qb", "lane/governance/" + name, root / name, "HEAD" if name == "recent" else old)
        dirty = root / "dirty/local-note"
        dirty.write_text("uncommitted\n")
        git(host, "worktree", "lock", "--reason", "active fixture writer", root / "locked")
        content = root / "displaced/indexed"
        content.write_text("index-only\n")
        git(content.parent, "add", "indexed")
        blob = git(content.parent, "rev-parse", ":indexed")
        content.write_text("worktree-only\n")
        moved = root / "relocated"
        content.parent.rename(moved)
        before = git(host, "for-each-ref", "--format=%(refname) %(objectname)")
        profile = host / "Meta/worktree-sweep/legacy"
        if not key:
            profile = profile / "source"
        tool = "http:chrono-worktree" if key else "cargo:chrono-harness/chrono-harness-worktree"
        subprocess.run(["mise", "-C", profile, "install", tool], cwd=host, env=env, check=True)
        binary = Path(subprocess.check_output(["mise", "-C", profile, "which", "chrono-worktree", "--tool", tool],
                                              cwd=host, env=env, text=True).strip())
        sha = hashlib.sha256(binary.read_bytes()).hexdigest()
        pin = tomllib.loads((profile / "mise.toml").read_text())["tools"][tool]
        if key:
            assert pin["platforms"][key]["checksum"] == "sha256:" + sha
        cases = {}
        label = "refs/heads/nonexistent-display-label"
        def run(case, supplied, success):
            args = ["make", "--no-print-directory", "worktree-clean", "WORKTREE_CLEANUP=legacy", "BASE=" + supplied]
            child = subprocess.run(args, env=env, cwd=host, capture_output=True, text=True, timeout=300)
            events = [json.loads(line) for line in child.stdout.splitlines() if line.startswith("{")]
            summaries = [v for v in events if v.get("event") == "clean_lanes_summary"]
            assert len(summaries) == 1, (case, child.stdout, child.stderr)
            summary = summaries[0]
            assert child.returncode == (0 if success else 2), (case, child.stderr)
            assert summary["base_revision"] == supplied and summary["status"] == ("succeeded" if success else "failed"), (case, summary)
            items = {Path(v["path"]).name:v for v in events if v.get("event") == "clean_lanes_item"}
            assert len(items) == summary["item_count"] == (5 if success else 0), (case, events)
            if success:
                assert items["old"]["action"] == "removed"
                for name in ("dirty", "locked", "displaced", "recent"):
                    assert items[name]["action"] in ("retained","skipped") and items[name]["reason"], items[name]
            cases[case] = dict(argv=args, exit=child.returncode, summary=summary, items=items)
        git(host, "update-ref", "-d", anchor)
        run("missing_anchor", "HEAD", False)
        git(host, "update-ref", anchor, "HEAD")
        run("empty_label", "", False)
        accepted = mode != "withdrawal"
        run("protected_targets", label, accepted)
        assert git(host, "for-each-ref", "--format=%(refname) %(objectname)") == before
        registered = git(host, "worktree", "list", "--porcelain").decode().splitlines()
        for name in ("recent", "dirty", "locked", "displaced"):
            assert "worktree " + str(root / name) in registered
        assert (root / "old").exists() != accepted and "locked active fixture writer" in registered
        assert dirty.read_text() == "uncommitted\n" and (moved / "indexed").read_text() == "worktree-only\n"
        git(host, "worktree", "repair", moved)
        assert git(moved, "rev-parse", ":indexed") == blob and git(moved, "show", ":indexed") == b"index-only\n"
        assert not any((host / path).exists() for path in ("Meta/tools-release.json", "tools", "build/tools-releases"))
        return json.loads(json.dumps(dict(revision=revision, version=pin["version"], binary=sha, cases=cases,
                                          staged=blob.decode().strip(), repaired=True)).replace(str(root), "$FIXTURE"))


if __name__ == "__main__":
    repo, plan, out = map(Path, sys.argv[1:])
    candidate = json.loads(plan.read_bytes())
    cases = {mode:measure(repo, candidate[mode], mode) for mode in ("head", "withdrawal", "restored")}
    assert cases["head"]["binary"] == cases["restored"]["binary"] != cases["withdrawal"]["binary"]
    out.write_text(json.dumps(dict(platform=platform.system(), machine=platform.machine(), trials=cases), indent=2) + "\n")
