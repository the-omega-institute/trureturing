"""Compare the published and cold host-built Commands import on the same runner."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

build = Path(".lake/packages/omegamath/.lake/build")
evidence = Path(os.environ["RUNNER_TEMP"]) / "product-comparison"
evidence.mkdir()
retained = evidence / "installed"
build.rename(retained)
subprocess.run(["lake", "--no-cache", "build", "@omegamath/+OmegaBuild.Plan:olean"], check=True)

def artifacts(root):
    base = root / "lib/lean/OmegaBuild"
    rows = {}
    for ext in ("olean", "olean.private", "olean.server", "ir"):
        path = base / ("Commands." + ext)
        with path.open("rb") as f:
            rows[ext] = hashlib.file_digest(f, "sha256").hexdigest()
    for name in ("Commands", "Plan"):
        doc = json.loads((base / (name + ".trace")).read_bytes())
        rows[name + "_depHash"] = doc["depHash"]
        rows[name + "_inputs"] = doc["inputs"]
    return rows
a, b = artifacts(retained), artifacts(build)
same = {k: a[k] == b[k] for k in a}
result = dict(published=a, source=b, identical=same)
p = evidence / "result.json"
p.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(same), flush=True)
print("Commands olean", a["olean"], b["olean"], flush=True)
print("Commands depHash", a["Commands_depHash"], b["Commands_depHash"], flush=True)
