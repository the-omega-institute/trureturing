"""Prepare small cache archives and record the outcomes of the real actions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from replay import FILEMAP, LAKE, MANIFEST, OLD, TOOLCHAIN, read_actions, sha

ROOT = Path.cwd()
OUT = Path(os.environ["RUNNER_TEMP"]) / "publication-cache-native"
CASE = os.environ["CASE"]
TOKEN = "-".join((os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"], CASE))
KEYS = {"elan_key", *(f"{kind}_{part}" for kind in ("dependency", "project")
                      for part in ("key", "archive_path", "restore_prefix"))}
FIXTURES = (Path.home() / ".elan/publication-cache-test", ROOT / ".lake/packages/publication-cache-test",
            ROOT / ".lake/build/lib/publication-cache-test")
DEPENDENCY_RECORD = ROOT / "build/lean-cache/dependency-restored.json"


def partition(seed):
    path = ROOT / LAKE
    source = json.loads(path.read_text())
    mathlib, = (item for item in source["packages"] if item["name"] == "mathlib")
    mathlib["rev"] = hashlib.sha1(seed.encode()).hexdigest()
    path.write_text(json.dumps(source) + "\n")


def prepare():
    OUT.mkdir()
    for name in (LAKE, MANIFEST, FILEMAP, TOOLCHAIN):
        assert (ROOT / name).is_file()
    sha0 = subprocess.check_output(("git", "rev-parse", "HEAD"), text=True).strip()
    assert sha0 == os.environ["GITHUB_SHA"]
    pinned = {name: sha((ROOT / name).read_bytes()) for name in (LAKE, MANIFEST, FILEMAP, TOOLCHAIN)}
    (OUT / "original-inputs.json").write_text(json.dumps(pinned) + "\n")
    partition(TOKEN)
    (ROOT / TOOLCHAIN).write_text("leanprover/lean4:v4.99.0-publication-qual-" + TOKEN + "\n")
    # Keep the service fixture small even on an image with a preinstalled Elan.
    elan = FIXTURES[0].parent
    if elan.exists() or elan.is_symlink():
        parked = elan.with_name(".elan-publication-original-" + TOKEN)
        assert not parked.exists()
        elan.rename(parked)
    for path in FIXTURES:
        assert not path.exists()
        if CASE in {"exact", "prefix", "reject"}:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(TOKEN + "\n")
    if CASE in {"exact", "prefix", "reject"}:
        (FIXTURES[1].parent / ".stratalint-actions-inputs.json").write_text(
            json.dumps({"inputs_sha256": hashlib.sha256(TOKEN.encode()).hexdigest()}) + "\n")


def compare():
    oldfile = OUT / "old.actions"
    subprocess.run([sys.executable, ".github/scripts/install-tools.py", "--archive-only"], check=True)
    subprocess.run(["bash", "-eo", "pipefail", "-c", OLD], check=True, stdout=subprocess.PIPE,
                   env=os.environ | {"GITHUB_OUTPUT": str(oldfile), "GH_TOKEN": ""})
    old = read_actions(oldfile)
    new = json.loads(os.environ["ACTUAL_KEYS"])
    assert new and KEYS <= new.keys()
    assert {key: new[key] for key in KEYS} == {key: old[key] for key in KEYS}
    for layer in ("dependency", "project"):
        identity = os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"]
        assert new[f"{layer}_key"] == new[f"{layer}_restore_prefix"] + identity
    (OUT / "keys.json").write_text(json.dumps(new, sort_keys=True) + "\n")


def clear():
    for path in FIXTURES:
        path.unlink(missing_ok=True)
    # The validator consumes the presence of these directories after extraction.
    for path in (ROOT / ".lake/packages", ROOT / ".lake/build"):
        if path.exists():
            shutil.rmtree(path)
    if CASE == "reject":
        partition(TOKEN + "-other-partition")


def conclude():
    restored = CASE in {"exact", "prefix", "reject"}
    present = [p.read_text().strip() if p.exists() else None for p in FIXTURES]
    assert present[0] == (TOKEN if CASE in {"exact", "prefix", "reject"} else None), present
    assert os.environ.get("ELAN_HIT", "") == ("true" if restored else ""), os.environ.get("ELAN_HIT")
    assert os.environ["KEYS_OUTCOME"] == os.environ["ELAN_OUTCOME"] == os.environ["SEED_OUTCOME"] == (
        "skipped" if CASE == "guard" else "success")
    dependency = json.loads(DEPENDENCY_RECORD.read_text()) if DEPENDENCY_RECORD.is_file() else None
    seeded = os.environ.get("STRATALINT_ACTIONS_CACHE_SEEDED", "")
    if CASE in {"exact", "prefix"}:
        assert present == [TOKEN, TOKEN, TOKEN] and dependency and seeded == "1", (present, dependency, seeded)
    elif CASE == "guard":
        assert present == [None] * 3 and dependency is None and seeded == ""
    elif CASE == "miss":
        assert present == [None] * 3 and dependency is None and seeded == "0"
    elif CASE == "reject":
        assert dependency is None and seeded == "0"
        # Nested cache service matches are independently required by the log verifier.
    identity = {key: os.environ[key] for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
                                                "GITHUB_REF", "GITHUB_EVENT_NAME")}
    row = dict(case=CASE, identity=identity, files=present, dependency=dependency, seeded=seeded,
               elan_hit=os.environ.get("ELAN_HIT", ""), elan_match=os.environ.get("ELAN_MATCH", ""),
               seed_outcome=os.environ["SEED_OUTCOME"], elan_outcome=os.environ["ELAN_OUTCOME"],
               keys_outcome=os.environ["KEYS_OUTCOME"])
    (OUT / "native.json").write_text(json.dumps(row, sort_keys=True) + "\n")
    print(json.dumps(row, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("phase", choices=("prepare", "compare", "clear", "conclude"))
    globals()[parser.parse_args().phase]()
