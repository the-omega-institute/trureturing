"""Run from a materialized retired checkout, with a fixture directory and evidence directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import runpy
import subprocess
import sys

host, fixture, out = (Path(arg).resolve() for arg in sys.argv[1:])
out.mkdir(exist_ok=True, parents=True)
os.chdir(host)
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(host.parent),
                    "MISE_ACTIVATE_AGGRESSIVE": "1", "PYTHONDONTWRITEBYTECODE": "1"}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=host, text=True).strip()


initial = git("rev-parse", "HEAD^{tree}")
journals = runpy.run_path(str(fixture / "screening-read.py"))["exercise"]
full = {"journals": json.loads((fixture / "reader-journals.json").read_bytes())}
for name in ("recheck-prior-index", "recheck-prior-external", "recheck-prior-repository",
             "recheck-judge-surface", "dispatch-selected"):
    assert not git("status", "--porcelain") and not (host / "tools").exists()
    script = fixture / (name + ".py")
    exec(compile(script.read_bytes(), str(script), "exec"), dict(globals()))
    assert initial == git("rev-parse", "HEAD^{tree}") and not git("status", "--porcelain")
    assert not (host / "tools").exists() and not (host / "Meta/tools-release.json").exists()
