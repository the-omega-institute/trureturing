import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

root = Path("/Users/macstudio/omega/trureturing-01a1d964")
terminal = Path(__file__).resolve().parent
native = terminal.parent / "native-bootstrap-terminal"
base = "6f58db111c0fcbcde7993f572d0cf5413cc144f4"
checkpoint = "5a1b3ab5f98d9fc274e47602e3e88a926fa616ff"
branch = "lane/math/rh-robin-strip-bootstrap-01a1d964"
common = "/Users/macstudio/omega/trureturing/.git"
directory = "D5/S3/Arith/Robin/Analytic/"
modules = ("ZeroFreeStripMertensEnvelope", "ZeroFreeStripRobinWindow")
source_paths = [directory + module + ".lean" for module in modules]
expected = {
    *source_paths,
    *(f"Blueprint/{directory}{module}.{suffix}" for module in modules for suffix in ("scribe.cs", "md")),
    *(f"Golden/Frozen/state/{name}.json" for name in source_paths),
    "Reg/" + source_paths[1],
}

def git(*args, env=None):
    return subprocess.check_output(["git", *args], cwd=root, env=env)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def names(data):
    return {os.fsdecode(item) for item in data.split(b"\0") if item}

assert git("rev-parse", "HEAD").decode().strip() == checkpoint
assert git("branch", "--show-current").decode().strip() == branch
assert git("rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip() == common
assert not git("diff", "--cached", "--name-only", "-z")
tracked = names(git("diff", "--name-only", "-z", base))
untracked = names(git("ls-files", "--others", "--exclude-standard", "-z"))
assert tracked | untracked == expected, (sorted(expected - (tracked | untracked)), sorted((tracked | untracked) - expected))
manifest = dict(line.split() [::-1] for line in (native / "SHA256SUMS").read_text().splitlines())
for path in source_paths:
    source = (root / path).read_bytes()
    assert source == git("show", f"{checkpoint}:{path}"), path
    assert sha(source) == manifest[path], path

with tempfile.TemporaryDirectory(prefix="capture-", dir=terminal) as temp:
    env = {**os.environ, "GIT_INDEX_FILE": str(Path(temp) / "index")}
    git("read-tree", base, env=env)
    git("add", "--", *sorted(expected), env=env)
    git("diff", "--cached", "--check", base, env=env)
    patch = git("diff", "--cached", "--binary", "--full-index", "--no-ext-diff", "--no-renames", base, env=env)
    for path in expected:
        assert git("show", f":{path}", env=env) == (root / path).read_bytes(), path

patch_path = terminal / "candidate.patch"
patch_path.write_bytes(patch)
git("apply", "--check", "--reverse", str(patch_path))
records = {path: {"sha256": sha((root / path).read_bytes()), "bytes": (root / path).stat().st_size}
           for path in sorted(expected)}
(terminal / "candidate-files.json").write_text(json.dumps({
    "base": base, "checkpoint": checkpoint, "branch": branch, "git_common_dir": common,
    "native_d5_sources_byte_identical": True, "patch": str(patch_path), "patch_sha256": sha(patch),
    "files": records,
}, indent=2) + "\n")
print(f"{len(records)} files, patch SHA-256 {sha(patch)}")
