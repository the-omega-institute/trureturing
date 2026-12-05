"""Retrieve the two release assets named by the host declarations."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import sys
import tomllib
import urllib.request

cfg = json.loads(Path(sys.argv[1]).read_bytes())
out = Path(sys.argv[2])
out.mkdir(exist_ok=True, parents=True)
key = ("macos" if platform.system() == "Darwin" else "linux") + "-arm64"
assert platform.machine() in ("arm64", "aarch64")
declared = [(rev, cfg["profile"], "http:trureturing-report-supervisor") for rev in (cfg["landing"], cfg["rollback"])]
if "--node" in sys.argv[3:]:
    for rev in (cfg["historical"], cfg["landing"], cfg["rollback"]):
        source = subprocess.check_output(["git", "show", rev + ":.github/actions/lean-compile-checkpoint/run.mjs"])
        if b"from './progress.mjs'" in source:
            declared.append((rev, "Meta/compile-progress/mise.toml", "http:trureturing-compiler-cache"))
for revision, profile, tool in declared:
    manifest = subprocess.check_output(["git", "show", revision + ":" + profile])
    entry = tomllib.loads(manifest.decode())["tools"][tool]["platforms"][key]
    digest = entry["checksum"].removeprefix("sha256:")
    if (out / (digest + ".tar.gz")).is_file():
        assert hashlib.sha256((out / (digest + ".tar.gz")).read_bytes()).hexdigest() == digest
        continue
    with urllib.request.urlopen(entry["url"], timeout=120) as response:
        data = response.read(30 * 1024 * 1024)
    assert hashlib.sha256(data).hexdigest() == digest
    (out / (digest + ".tar.gz")).write_bytes(data)
