"""Exercise the installed provider through Make before and after its single-component rollback."""
from hashlib import sha256
import base64
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess

fixture = Path(__file__).resolve().parent
run = runpy.run_path(str(fixture/"allocator-issued.py"))["run"]
spec = json.loads((fixture/"issued-selection.json").read_bytes())
out = Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
out.mkdir(exist_ok=True)
def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()
assert git("rev-parse", "HEAD") == spec["base"]
database = Path(git("rev-parse", "--absolute-git-dir"))
base_tree = git("rev-parse", "HEAD^{tree}")
patch = out.parent/"ordered-resume.patch"
patch.write_bytes(base64.b64decode((fixture/"ordered-resume.patch.b64").read_bytes(), validate=True))
archive = out.parent/"ordinary-archive.tar.gz"
with archive.open("wb") as stream:
    subprocess.run(["gh","api","-H","Accept: application/octet-stream",spec["asset_api"]], stdout=stream, check=True)
assert sha256(archive.read_bytes()).hexdigest() == spec["pin"]["sha256"]
assert json.loads(Path("Meta/tools-release.json").read_bytes()) == spec["pin"]
rows = {}
for state, applied, expected, with_pin in [
    ("historical", False, "archive", True), ("selected", True, "provider", True),
    ("withdraw-aggregate", None, "provider", False), ("rollback", False, "missing", False),
    ("restored", True, "provider", False)]:
    if applied is not None and state != "historical":
        git("apply", "--index", *(["-R"] if not applied else []), str(patch))
    tree = git("write-tree")
    assert tree == (base_tree if state in ("historical","rollback") else spec["selected_tree"])
    rows[state] = run(database, tree, out, state, expected, archive if with_pin else None)
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),source=spec["base"],observations=rows),indent=2)+"\n")
