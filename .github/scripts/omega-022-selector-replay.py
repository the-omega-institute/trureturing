"""Replay the original Linux assignment with the released planner."""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import tarfile
import time

inputs = json.loads(Path(__file__).with_name("omega-022-selector-input.json").read_bytes())
stage = Path(os.environ["RUNNER_TEMP"])
overlay = stage / "original-linux"
overlay.mkdir()
remaining = dict(inputs["files"])
for batch, expected in inputs["shards"].items():
    path = stage / "products" / f"current-omega-product-1-{batch}"
    archive = path / "compiler.tar.gz"
    manifest = json.loads((path / "manifest.json").read_bytes())
    identity = manifest["identity"]
    assert (identity["run"], identity["attempt"], identity["batch"], identity["sha"]) == (
        46242385217, 1, batch, "37a10889f3552a8a80d61191f37e4d922ddabf1e")
    with archive.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == manifest["shard"]["sha256"] == expected
    with tarfile.open(archive, "r|gz") as bundle:
        for entry in bundle:
            name = entry.name.removeprefix("lib/lean/")
            if name not in remaining or not entry.isfile():
                continue
            data = bundle.extractfile(entry).read()
            if hashlib.sha256(data).hexdigest() != remaining[name]:
                continue
            dst = overlay / name
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(data)
            del remaining[name]
assert not remaining, sorted(remaining)
package = Path(".lake/packages/omegamath")
cmd_module = package / ".lake/build/lib/lean/OmegaBuild/Commands.olean"
with cmd_module.open("rb") as stream:
    assert hashlib.file_digest(stream, "sha256").hexdigest() == "a42ab65455deb8fe0d8b34f2858f467b887e1a2f03df4acb02d3e4a9669297ad"
lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
binary = package / ".lake/build/bin/omegaBackendPlan"
roots = inputs["roots"]
started = time.monotonic()
process = subprocess.run([binary, str(overlay) + os.pathsep + lake_path, *roots], capture_output=True, timeout=340)
elapsed = time.monotonic() - started
out = stage / "selector-evidence"
out.mkdir()
(out / "selection.json").write_bytes(process.stdout)
(out / "stderr").write_bytes(process.stderr)
sha = hashlib.sha256(process.stdout).hexdigest()
result = dict(roots=len(roots), input_files=len(inputs["files"]), wall_seconds=round(elapsed, 3),
              exit=process.returncode, sha256=sha, expected=inputs["expected"], bytes=len(process.stdout),
              stderr_bytes=len(process.stderr), children_peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
(out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result), flush=True)
if process.stderr:
    print(process.stderr.decode(errors="replace")[:2000], flush=True)
assert process.returncode == 0 and sha == inputs["expected"] and not process.stderr
