"""Materialize the actual predecessor chain, then exercise both production FILEMAP routes."""
import base64
import json
import os
from pathlib import Path
import subprocess
import sys

fixtures = Path(__file__).resolve().parent
chain = json.loads((fixtures / "retirement-chain.json").read_bytes())
group = sys.argv[1]
spec = json.loads((fixtures / f"binding-{group}.json").read_bytes())
(fixtures / "registration.json").write_text(json.dumps(spec))

def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data).decode().strip()

assert git("rev-parse", "HEAD") == spec["original"]
for key, commit in chain["commits"].items():
    changes = base64.b64decode((fixtures / f"step-{key}.b64").read_bytes(), validate=True)
    git("apply", "--index", "-", data=changes)
    if key == "interface":
        assert git("diff","--cached","--name-only").splitlines() == ['Makefile', 'Meta/clean-lanes/mise.toml', 'docs/develop/spec/golden-ledger-repo-spec.md']
    elif key == "oom_interface":
        assert git("diff","--cached","--name-only").splitlines() == ['CLAUDE.md', 'Meta/FILEMAP.toml', 'Meta/lean-oom-guard/mise.toml']
    elif key != "anchor":
        assert git("diff", "--cached", "--name-only") == "Meta/FILEMAP.toml"
        added, removed, filename = git("diff", "--numstat", "--cached").split()
        assert int(added) == 0 and int(removed) == len(chain["stages"][key]["rules"])
    assert git("write-tree") == commit["tree"]
    oid = git("hash-object", "-w", "-t", "commit", "--stdin", data=commit["raw"].encode())
    assert oid == commit["oid"] and git("rev-parse", oid + "^") == git("rev-parse", "HEAD")
    git("checkout", "-q", "--detach", oid)
    assert not git("status", "--porcelain")
    if key == group:
        break
assert git("rev-parse", "HEAD") == spec["commits"]["selected"]["oid"]
git("update-ref", "refs/remotes/origin/dev", spec["base"])
subprocess.run([sys.executable, "-B", fixtures / "materialize.py", "filemap"], check=True)
