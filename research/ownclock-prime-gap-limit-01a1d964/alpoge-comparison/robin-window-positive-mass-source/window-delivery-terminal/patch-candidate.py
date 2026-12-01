from hashlib import sha256
from pathlib import Path
import json
import subprocess

target = Path(__file__).resolve().parent
expected_base = "282a89ee173afa58f1169849f16791aa643d3ec3"
assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == expected_base
paths = []
for module in (
    "D5/S3/Weil/Mertens/WeightedTailWindowMass",
    "D5/S3/Weil/Mertens/IntegratedExplicit/RobinWindowMass",
):
    paths += [f"{module}.lean", f"Reg/{module}.lean", f"Blueprint/{module}.scribe.cs",
              f"Blueprint/{module}.md", f"Golden/Frozen/state/{module}.lean.json"]
local_paths = subprocess.check_output(
    ["git", "ls-files", "--others", "--exclude-standard", "-z"]).decode().split("\0")
assert set(local_paths) - {""} == set(paths), local_paths
assert not subprocess.check_output(["git", "diff", "HEAD", "--name-only"])
patch = bytearray()
files = {}
for path in sorted(paths):
    source = Path(path).read_bytes()
    files[path] = {"bytes": len(source), "sha256": sha256(source).hexdigest()}
    diff = subprocess.run(["git", "diff", "--no-ext-diff", "--binary", "--no-index", "--",
                           "/dev/null", path], capture_output=True)
    assert diff.returncode == 1 and diff.stdout and not diff.stderr, diff
    patch += diff.stdout
dest = target / "candidate.patch"
dest.write_bytes(patch)
for args in (["--check", "--cached"], ["--reverse", "--check"], ["--reverse", "--check", "--whitespace=error-all"]):
    subprocess.run(["git", "apply", *args, str(dest)], check=True)
(target / "candidate-files.json").write_text(json.dumps({
    "base": expected_base, "candidate_patch_sha256": sha256(patch).hexdigest(), "files": files,
}, indent=2) + "\n")
print(f"Verified {len(paths)} added files, patch sha256={sha256(patch).hexdigest()}")
