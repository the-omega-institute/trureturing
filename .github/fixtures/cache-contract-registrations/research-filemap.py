"""Measure each rule on both production FILEMAP routes in the frozen host tree."""
import base64
import json
import os
from pathlib import Path
import platform
import subprocess

fixtures = Path(__file__).resolve().parent
binding = json.loads((fixtures/"research-binding.json").read_bytes())
out = Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
out.mkdir()


def git(*args, data=None):
    return subprocess.check_output(["git",*args],input=data).decode().strip()


def apply(patch, tree):
    data = base64.b64decode((fixtures/patch).read_bytes(), validate=True)
    git("apply","--index","-",data=data)
    assert git("write-tree") == tree
    git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm",patch)
    assert git("rev-parse","HEAD^{tree}") == tree


assert git("rev-parse","HEAD^{tree}") == binding["predecessor_tree"]
if binding.get("installation"):
    apply(binding["installation"], binding["previous_tree"])
else:
    assert git("rev-parse","HEAD^{tree}") == binding["previous_tree"]
observed = {}
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS":str(Path.cwd()), "PYTHONDONTWRITEBYTECODE":"1"}
for label, state in binding["states"].items():
    if state["patch"]:
        apply(state["patch"],state["tree"])
    assert state["tree"] == git("rev-parse","HEAD^{tree}")
    assert not any(os.path.lexists(path) for path in ("tools","Meta/tools-release.json","build/tools-releases"))
    for route,arguments in (("direct",["filemap-conform"]),("registered",["ci-unit","UNIT=filemap"])):
        result = subprocess.run(["make",*arguments],env=env,capture_output=True)
        for stream in ("stdout","stderr"):
            (out/(label+"-"+route+"."+stream)).write_bytes(getattr(result,stream))
        rows = sorted(line.decode() for line in (result.stdout+b"\n"+result.stderr).splitlines() if line.startswith(b"FILEMAP-"))
        assert result.returncode == 2 and rows == state["diagnostics"], (label,route,result.returncode,rows,result.stderr[-1600:])
    assert not git("status","--porcelain")
    observed[label] = dict(tree=state["tree"],count=len(rows),cases={})
assert git("rev-parse","HEAD^{tree}") == binding["selected_tree"]
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=observed)))
