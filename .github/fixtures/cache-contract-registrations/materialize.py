"""Reproduce the two frozen commits and run both production FILEMAP entries."""
import base64
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

here = Path(__file__).resolve().parent
spec = json.loads((here / "registration.json").read_bytes())
output = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations"


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data).decode().strip()


if sys.argv[1] == "materialize":
    assert git("rev-parse", "HEAD") == spec["original"]
    parent = spec["original"]
    for ancestor in spec["ancestors"]:
        oid = git("hash-object", "-w", "-t", "commit", "--stdin", data=ancestor["raw"].encode())
        assert oid == ancestor["oid"] and git("rev-parse", oid + "^") == parent
        parent = oid
    for label in ("previous", "selected"):
        revision = spec["commits"][label]
        changes = base64.b64decode((here / (label + ".b64")).read_bytes(), validate=True)
        git("apply", "--index", "-", data=changes)
        assert git("write-tree") == spec["states"][label]["tree"]
        oid = git("hash-object", "-w", "-t", "commit", "--stdin", data=revision["raw"].encode())
        assert oid == revision["oid"] and git("rev-parse", oid + "^") == parent
        parent = oid
        git("checkout", "-q", "--detach", oid)
        assert not git("status", "--porcelain")
    git("update-ref", "refs/remotes/origin/dev", spec["base"])
elif sys.argv[1] == "filemap":
    output.mkdir()
    observed = {}
    env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(Path.cwd()), "PYTHONDONTWRITEBYTECODE": "1"}
    for label, state in spec["states"].items():
        phase = "previous" if label in ("previous", "rollback") else "selected"
        git("checkout", "-q", "--detach", spec["commits"][phase]["oid"])
        assert git("rev-parse", "HEAD^{tree}") == state["tree"]
        assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
        for route, args in (("direct", ["filemap-conform"]), ("registered", ["ci-unit", "UNIT=filemap"])):
            proc = subprocess.run(["make", *args], env=env, capture_output=True)
            for stream in ("stdout", "stderr"):
                (output / f"{label}-{route}.{stream}").write_bytes(getattr(proc, stream))
            diagnostics = sorted(line.decode() for line in (proc.stdout+b"\n"+proc.stderr).splitlines() if line.startswith(b"FILEMAP-"))
            assert proc.returncode == 2 and diagnostics == state["diagnostics"], (label, route, proc.stderr[-2000:])
        assert not git("status", "--porcelain")
        observed[label] = dict(tree=state["tree"], count=len(diagnostics), cases={})
    assert git("rev-parse", "HEAD") == spec["commits"]["selected"]["oid"]
    (output/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(), states=observed)))
else:
    raise ValueError(sys.argv[1])
