"""Record the public fallback before and after withdrawing just the ordinary Tools pin."""
from pathlib import Path
import json
import os
import platform
import runpy
import subprocess

here=Path(__file__).resolve().parent
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
out.mkdir(exist_ok=True)
run=runpy.run_path(str(here/"allocator-fallback.py"))["run"]
plan=json.loads((here/"allocator-selection.json").read_bytes())
db=Path(subprocess.check_output(["git","rev-parse","--absolute-git-dir"],text=True).strip())
head=subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()
assert head==plan["ordinary"]
tree=subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()
pin=json.loads(subprocess.check_output(["git","show",head+":Meta/tools-release.json"]))
assert pin==plan["pin"]
rows={"withdrawn":run(db,tree,out,"withdrawn")}
archive=out.parent/"duplicate-allocation-tools.tar.gz"
with archive.open("wb") as stream:
    subprocess.run(["gh","api","-H","Accept: application/octet-stream",plan["asset_api"]],stdout=stream,check=True)
rows["ordinary"]=run(db,tree,out,"ordinary",archive)
assert rows["ordinary"]["routes_sha256"]==rows["withdrawn"]["routes_sha256"]==plan["routes_sha256"]
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),source=head,observations=rows),indent=2)+"\n")
