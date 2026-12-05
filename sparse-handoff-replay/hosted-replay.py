"""Replay the exact host install and prepare shells on fresh native Lake fixtures."""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
from textwrap import dedent

import sparse_package as fixture

ACTION = ".github/actions/lean-release-base/action.yml"
PREPARE = ".github/actions/lean-cache-release-seed/prepare-compiler.sh"
MEASURE = ".github/actions/lean-compile-layer/measure.sh"
NEW_PIN = "Meta/sparse-compiler-handoff/mise.toml"
OLD_PIN = "Meta/verification-selected-base/mise.toml"


def source(repo, sha, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{sha}:{path}"], text=True)


def command(repo, sha, *args):
    return fixture.run(repo, "git", *args, sha)


def setup_profile(root, path, data):
    config = fixture.write(root, path, data)
    return {
        "MISE_TRUSTED_CONFIG_PATHS": str(config.parent),
        "MISE_OVERRIDE_CONFIG_FILENAMES": "mise.toml",
        "MISE_CEILING_PATHS": str(root / "Meta"),
    }


def install_profile(root, path, data):
    env = os.environ | setup_profile(root, path, data)
    directory = str((root / path).parent)
    tool = "http:trureturing-compiler-cache"
    fixture.run(root, "mise", "-C", directory, "install", tool, env=env)
    binary = fixture.run(root, "mise", "-C", directory, "which", "trureturing-compiler-publication",
                         "--tool", tool, env=env)
    return Path(binary).resolve().parents[1]


def pin_source(profile):
    marker, *_ = profile.splitlines()
    assert marker.startswith("# Source ")
    return marker.removeprefix("# Source ")


def exercise(args, directory):
    paths = [ACTION, PREPARE, MEASURE]
    baseline = {path: source(args.repo, args.base, path) for path in paths}
    candidate = {path: source(args.repo, args.candidate, path) for path in paths}
    for path in paths:
        assert source(args.repo, args.rollback, path) == baseline[path]
        assert source(args.repo, args.resumed, path) == candidate[path]
    profile = source(args.repo, args.candidate, NEW_PIN)
    assert source(args.repo, args.resumed, NEW_PIN) == profile
    baseline[OLD_PIN] = source(args.repo, args.base, OLD_PIN)
    assert source(args.repo, args.rollback, OLD_PIN) == baseline[OLD_PIN]
    for sha, absent in ((args.base, NEW_PIN), (args.rollback, NEW_PIN),
                        (args.candidate, OLD_PIN), (args.resumed, OLD_PIN)):
        assert not fixture.run(args.repo, "git", "ls-tree", sha, "--", absent)
    assert command(args.repo, args.rollback + "^{tree}", "rev-parse") == command(
        args.repo, args.base + "^{tree}", "rev-parse")
    assert command(args.repo, args.resumed + "^{tree}", "rev-parse") == command(
        args.repo, args.candidate + "^{tree}", "rev-parse")
    producer = pin_source(profile)
    package = install_profile(directory, NEW_PIN, profile)
    assert (package / "SOURCE_COMMIT").read_text().strip() == producer == args.producer
    publication = package / "lib/publication"
    sys.path.insert(0, str(publication / "tools/scripts/worktree"))

    predecessor = directory / "lean-source"
    base = fixture.create_source(predecessor, publication)
    store = directory / "release-fixture"
    tag, manifest, whole = fixture.create_volume(predecessor, store, base)
    fixture.write(predecessor, "D5/B.lean", "import D5.A\ndef valB : Nat := valA + 2\n")
    head = fixture.commit(predecessor, "Change one module")
    results = {}
    for label, host_sha, host, selected in (
        ("baseline", args.base, baseline, False),
        ("candidate", args.candidate, candidate, True),
        ("rollback", args.rollback, baseline, False),
        ("resumed", args.resumed, candidate, True),
    ):
        workspace = directory / label
        fixture.run(directory, "git", "clone", "-q", str(predecessor), str(workspace))
        # The Git fixture owns only Lean inputs. Supply the real workflow and
        # installed historical readers outside the fixture's Git source surface.
        exclusion = workspace / ".git/info/exclude"
        exclusion.write_text(".github/\nMeta/\ntools/scripts/worktree/lean_*.py\n", encoding="utf-8")
        for path in paths[1:]:
            fixture.write(workspace, path, host[path])
        pin = NEW_PIN if selected else OLD_PIN
        config = profile if selected else host[OLD_PIN]
        if not selected:
            scripts = publication / "tools/scripts/worktree"
            shutil.copytree(scripts, workspace / "tools/scripts/worktree", dirs_exist_ok=True)
            # The historical prepare shell delegates to this reader. Keep the
            # test workspace's own real-Lake launcher for its outer build seam.
            fixture.write(workspace, "tools/scripts/worktree/lean-cache-publish.sh",
                          '#!/bin/bash\nexec python3 -B tools/scripts/worktree/lean_cache_release.py "$@"\n')
            with exclusion.open("a", encoding="utf-8") as ignored:
                ignored.write("tools/scripts/worktree/lean-cache-publish.sh\n")
        install_profile(workspace, pin, config)
        run_dir = directory / f"{label}-transport"
        run_dir.mkdir()
        env = fixture.fixture_api(run_dir, store, base, head) | setup_profile(workspace, pin, config)
        env.update(
            GITHUB_WORKSPACE=str(workspace), GITHUB_ENV=str(run_dir / "environment"),
            OPERATION="install-base", RELEASE_MODE="verification", LEAN_CACHE_MODE="verification",
            PREVIOUS_COMMIT_ONLY="false", PREVIOUS_TAG=tag, PREVIOUS_SHA=base,
            PREVIOUS_MANIFEST=manifest,
            VERIFICATION_SELECTOR="skipped", PYTHONDONTWRITEBYTECODE="1",
        )
        if not selected:
            env["VERIFICATION_INSTALLER"] = "success"
        assert not fixture.run(workspace, "git", "status", "--porcelain")
        shell = host[ACTION].split("    - id: base\n", 1)[1].split("      run: |\n", 1)[1]
        output = fixture.run(workspace, "bash", "-eo", "pipefail", "-c", dedent(shell), env=env)
        receipt = next(json.loads(line.split(" ", 1)[1]) for line in output.splitlines()
                       if line.startswith("LEAN_CACHE_SPARSE-SEED "))
        assert receipt["status"] == "installed" and 0 < receipt["payload_bytes"] < whole, receipt
        marker = workspace / fixture.MARKER
        plan = json.loads(marker.read_bytes())
        assert plan["target_commit"] == head and plan["restore_modules"] == ["D5.A"]
        assert plan["rebuild_modules"] == ["D5.B", fixture.TARGET]
        env["LEAN_CACHE_SPARSE_PLAN"] = str(marker)
        preparation = fixture.run(workspace, "bash", PREPARE, env=env, contains='"sparse":true')
        if selected:
            applied = [json.loads(line.split(" ", 1)[1]) for line in preparation.splitlines()
                       if line.startswith("LEAN_CACHE_COMPILER_PLAN ")]
            assert applied and all(row == {"target": head, "base": base, "manifest_sha256": manifest} for row in applied)
        product = workspace / ".lake/build/lib/lean/D5/B.olean"
        assert product.is_file()
        results[label] = {"host": host_sha, "reader": pin_source(config), "marker": plan,
                          "range_bytes": receipt["payload_bytes"], "product": fixture.digest(product)}
    assert len({row["product"] for row in results.values()}) == 1
    assert results["candidate"]["marker"] == results["resumed"]["marker"]
    assert results["candidate"]["marker"] == results["baseline"]["marker"]
    return {
        "source": producer, "host_candidate": args.candidate,
        "system": platform.system(), "machine": platform.machine(),
        "fixture_predecessor": base, "fixture_target": head, "cases": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("repo", "base", "candidate", "rollback", "resumed", "producer", "output"):
        parser.add_argument(field)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="sparse-hosted-replay-") as directory:
        result = exercise(args, Path(directory).resolve())
    Path(args.output).write_text(json.dumps(result, indent=2) + "\n")
    print("SPARSE_HOST_REPLAY " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
