"""Materialize every explicitly admitted Git file before the offline replay."""
import json
from pathlib import Path
import subprocess
import sys

cfg = json.loads(Path(sys.argv[1]).read_bytes())


def archive(repo, revision, paths):
    tracked = subprocess.check_output(["git", "-C", repo, "ls-tree", "-z", "--name-only", revision, "--", *paths]).decode().strip("\0").split("\0")
    assert tracked and all(tracked), (repo, revision)
    with open("/dev/null", "wb") as discard:
        subprocess.run(["git", "-C", repo, "archive", revision, "--", *tracked], stdout=discard, check=True)


for revision in (cfg["historical"], cfg["landing"], cfg["rollback"]):
    archive(".", revision, [".github/actions/lean-compile-checkpoint", ".github/actions/lean-compile-layer",
                            ".github/actions/lean-cache-produce", ".github/actions/lean-cache-release-seed",
                            ".github/actions/lean-report-compile-checkpoint/progress.py", "Makefile", "Meta/compiler-supervisor", "Meta/compile-progress", "Meta/tools-release.json", "Reg/lakefile.toml",
                            "lean-toolchain", "lake-manifest.json"])
for source in set([cfg["aggregate"]["source_sha"], cfg["aggregate_at_head"]["source_sha"]]):
    archive("caller-tools", source, ["tools"])
for source in [cfg["source"], cfg["prior"]]:
    archive("caller-upstream", source, ["tools/compiled-judge-runtime/package.py"])
