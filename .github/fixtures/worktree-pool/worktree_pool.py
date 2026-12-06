"""Exercise the public contributor request with its destination omitted."""
import base64
from contextlib import contextmanager
import json
import os
from pathlib import Path
import runpy
import tempfile
import uuid


here = Path(__file__).resolve().parent
common = runpy.run_path(str(here / "worktree_resume.py"))
git = common["git"]


@contextmanager
def registration(where):
    host = Path.cwd().resolve()
    original = git("worktree", "list", "--porcelain")
    name = "pool-" + uuid.uuid4().hex
    who = "codex:" + name
    branch = "lane/governance/" + name
    conventional = host.parent / ("trureturing-" + name)
    with tempfile.TemporaryDirectory(dir=os.environ.get("RUNNER_TEMP")) as temp:
        target = conventional if where == "conventional" else Path(temp).resolve() / "contributor's worktree"
        assert not conventional.exists() and not target.exists()
        git("worktree", "add", "-q", "-b", branch, target, "HEAD")
        try:
            tracked = target / "resume-contributor.txt"
            tracked.write_bytes(b"tracked contributor work\n")
            git("add", tracked.name, cwd=target)
            git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.org",
                "commit", "-qm", "Record contributor work", cwd=target)
            admin = Path(git("rev-parse", "--absolute-git-dir", cwd=target))
            (admin / "agent-state.json").write_text(json.dumps({
                "version": 1, "registration": [admin.stat().st_dev, admin.stat().st_ino],
                "creator": who, "allocation": {"agent": who, "branch": "refs/heads/" + branch},
            }))
            marker = target / "untracked-pool-contributor.txt"
            marker.write_bytes(b"untracked contributor work\n")
            yield target, name, who
            assert marker.read_bytes() == b"untracked contributor work\n"
            assert conventional.exists() == (where == "conventional")
        finally:
            git("worktree", "remove", "--force", target)
            git("branch", "-D", branch)
    assert git("worktree", "list", "--porcelain") == original


def public(invoke, out, label, registration, verifier):
    target, name, who = registration
    def implicit(operation, args):
        destination, = [arg for arg in args if arg.startswith("DEST=")]
        assert destination == "DEST=" + str(target) and not os.environ.get("DEST")
        return invoke(operation, [arg for arg in args if arg != destination])
    return common["resume"](implicit, out, label, target, name, who, verifier)


def damage(target, originals):
    for relative, content in originals.items():
        path = target / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    manifest = target / "tools/lean-inspector-reg/lake-manifest.json"
    manifest.write_text('{"packages":[]}\n')


def check_materialized(target, originals):
    assert all((target / name).read_bytes() == data for name, data in originals.items())


def exercise(invoke, out):
    host = Path.cwd().resolve()
    original = json.loads((here / "existing-worktree-reference.json").read_bytes())
    files = {p: base64.b64decode(data, validate=True) for p, data in original["files"].items()}
    common["absent"](host)
    verifier = common["verifier"]()
    rows = {}
    for where in ("conventional", "relocated"):
        with registration(where) as checkout:
            target, name, _ = checkout
            common["absent"](target)
            empty = public(invoke, out, "pool-" + where + "-empty", checkout, verifier)
            common["absent"](target)
            damage(target, files)
            repaired = public(invoke, out, "pool-" + where + "-corrupt", checkout, verifier)
            check_materialized(target, files)
            for rel in ("Meta/tools-release.json", "tools/.release-sha256", "build/tools-releases"):
                p = target / rel
                assert not p.exists() and not p.is_symlink(), p
            assert empty == repaired
            common["absent"](host)
            rows[where] = {"empty": empty, "corrupt": repaired, "name": name}
    return {"head": git("rev-parse", "HEAD"), "host": str(host), "calls": rows, "files": original["installed"]}
