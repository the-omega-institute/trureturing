"""Exercise the installed sparse Release commands with native Lake and a local Release fixture."""

import hashlib
import importlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


TOOLCHAIN = "leanprover/lean4:v4.35.0"
MARKER = ".lake/lean-release-sparse-plan.json"
TARGET = "D5.S0.Tower.GoldenGapWord"
REF = "refs/heads/integration-ci-sparse-package-tests"
WORKFLOW = ".github/workflows/ci-publication-verify.yml"


def write(root, name, content):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(root, *command, env=None, code=0, contains=None):
    result = subprocess.run(command, cwd=root, env=env, capture_output=True, text=True,
                            check=False, timeout=120)
    log = result.stdout + result.stderr
    if result.returncode != code or (contains is not None and contains not in log):
        raise AssertionError(f"{command} returned {result.returncode} (expected {code}, {contains!r})\n{log}")
    return result.stdout.strip()


def commit(root, message):
    run(root, "git", "add", ".")
    run(root, "git", "-c", "user.name=Sparse Fixture", "-c", "user.email=fixture@example.org",
        "-c", "commit.gpgsign=false", "commit", "-qm", message)
    return run(root, "git", "rev-parse", "HEAD")


def create_source(root, publication):
    root.mkdir()
    run(root, "git", "init", "-q")
    write(root, ".gitignore", ".lake/\n")
    write(root, "lean-toolchain", TOOLCHAIN + "\n")
    write(root, "lakefile.toml", 'name="fixture"\n[[lean_lib]]\nname="D5"\nglobs=["D5.+"]\n')
    for directory, name, build in (
        ("Reg", "Reg", "../.lake/build/Reg"),
        ("tools/lean-inspector-interface", "leanInspectorInterface", "../../.lake/build/interface"),
        ("tools/lean-inspector-reg", "downstream", "../../.lake/build/downstream"),
    ):
        write(root, f"{directory}/lakefile.toml", f'name="{name}"\nbuildDir="{build}"\n')
    with (root / "tools/lean-inspector-reg/lakefile.toml").open("a", encoding="utf-8") as lake:
        lake.write('[[require]]\nname="fixture"\npath="../.."\n')
    write(root, "D5/A.lean", "def valA : Nat := 1\n")
    write(root, "D5/B.lean", "import D5.A\ndef valB : Nat := valA + 1\n")
    write(root, "D5/C.lean", "def valC : Nat := 3\n")
    write(root, "D5/S0/Tower/GoldenGapWord.lean", "import D5.B\nexample : valB > 0 := by decide\n")
    write(root, "tools/scripts/worktree/lean-cache-run.sh", """#!/bin/bash
set -eu
if [[ "$1" == --build-release ]]; then
  exec lake -d tools/lean-inspector-reg build @fixture/+D5.S0.Tower.GoldenGapWord:olean
fi
exec "$@"
""")
    run(root, "lake", "-d", "tools/lean-inspector-reg", "update")
    assert "4.35.0" in run(root, "lake", "--version")
    targets = [f"@fixture/+{name}:olean" for name in ("D5.A", "D5.B", "D5.C", TARGET)]
    run(root, "lake", "-d", "tools/lean-inspector-reg", "build", *targets)
    # The historical address requires a mathlib identity. The fixture's standalone
    # downstream Lake manifest has only the local package and never fetches mathlib.
    write(root, "lake-manifest.json", json.dumps({"packages": [{"name": "mathlib", "rev": "a" * 40}]}))
    loader = "tools/scripts/report/lean-report-selection.py"
    write(root, loader, (publication / loader).read_text(encoding="utf-8"))
    write(root, "lean-report-inputs.json", json.dumps({
        "schema_version": 1,
        "report_execution": {
            "toolchain": "lean-toolchain", "tools": ["lake", "lean"],
            "platform": ["system", "machine"],
            "environment": ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN", "LEAN_OPTS"],
        },
        "report_modules": paths("D5/*.lean", "D5/S0/Tower/GoldenGapWord.lean"),
        "inspector_sources": paths(),
        "config_inputs": paths("lean-toolchain", "lakefile.toml", "lake-manifest.json"),
        "producer_scopes": {"lean-report": paths("lean-report-inputs.json", loader), "scribe-content": paths()},
    }))
    return commit(root, "Compile the fixture predecessor")


def paths(*patterns):
    return {"include": [{"pattern": pattern, "optional": False} for pattern in patterns], "exclude": []}


def create_volume(root, store, base):
    release = importlib.import_module("lean_cache_release")
    volumes = importlib.import_module("lean_release_volumes")
    remote = importlib.import_module("lean_release_volume_remote")
    partition = release.partition_path(root)
    key = release.release_key(root)
    tag = release.prefix(partition, key, True, indexed="volumes") + "ci-1-1"
    scope = remote.namespace(partition, key, True, "ci-1-1", release,
                             source_ref=REF, test_id="packaged-fixture")
    snapshot = store / tag
    snapshot.mkdir(parents=True)

    def save_part(part, source):
        name = part["sha256"]
        directory = store / (remote.volume_prefix(scope) + name)
        directory.mkdir()
        shutil.copyfile(source, directory / name)

    contents, tree, *_ = volumes.pack_volumes(root, snapshot, None, volumes.VOLUME_BYTES, save_part)
    index = snapshot / volumes.INDEX
    volumes.write_tree(index, tree)
    manifest = write(snapshot, release.MANIFEST, json.dumps({
        **contents, "schema": remote.SCHEMA, "partition": partition, "cache_key": key,
        "producer_commit_sha": base, "publication_id": "ci-1-1",
        "workflow_run_id": "1", "workflow_run_attempt": "1",
        "source_ref": REF, "volume_test_id": "packaged-fixture", "volume_scope": scope,
        "index": {"name": index.name, "bytes": index.stat().st_size, "sha256": digest(index)},
    }))
    return tag, digest(manifest), contents["archive_bytes"]


def fixture_api(root, store, base, head):
    repo = "the-omega-institute/trureturing"
    branch = REF.removeprefix("refs/heads/")
    api = {
        f"repos/{repo}/branches/{branch}": {"name": branch, "protected": True, "commit": {"sha": head}},
        f"repos/{repo}/compare/{base}...{head}": {"status": "ahead", "merge_base_commit": {"sha": base}},
        f"repos/{repo}/compare/{head}...{head}": {"status": "identical", "merge_base_commit": {"sha": head}},
    }
    for number, sha in ((1, base), (2, head)):
        api[f"repos/{repo}/actions/runs/{number}/attempts/1"] = {
            "id": number, "run_attempt": 1, "path": WORKFLOW, "repository": {"full_name": repo},
            "event": "workflow_dispatch", "head_sha": sha, "head_branch": branch,
        }
    replies = root / "api.json"
    replies.write_text(json.dumps(api), encoding="utf-8")
    fake_gh = root / "bin/gh"
    fake_gh.parent.mkdir()
    shutil.copyfile(Path(__file__).with_name("fixtures") / "sparse_release_gh.py", fake_gh)
    fake_gh.chmod(0o755)
    return {
        **os.environ, "PATH": str(fake_gh.parent) + os.pathsep + os.environ["PATH"],
        "SPARSE_FIXTURE_RELEASES": str(store), "SPARSE_FIXTURE_API": str(replies),
        "GITHUB_ACTIONS": "true", "GITHUB_REF_PROTECTED": "true", "GITHUB_REPOSITORY": repo,
        "GITHUB_REF": REF, "GITHUB_SHA": head, "GITHUB_EVENT_NAME": "workflow_dispatch",
        "GITHUB_WORKFLOW_REF": f"{repo}/{WORKFLOW}@{REF}", "GITHUB_RUN_ID": "2", "GITHUB_RUN_ATTEMPT": "1",
        "GITHUB_OUTPUT": str(root / "outputs"), "GITHUB_ENV": str(root / "environment"),
        "LEAN_CACHE_SPARSE_PLAN": "", "LEAN_CACHE_VOLUME_TEST_ID": "packaged-fixture",
        "LEAN_CACHE_RELEASE_SPARSE": "1", "LEAN_CACHE_RELEASE_VOLUMES": "1",
        "LEAN_CACHE_INDEXED": "1", "FULL_BUILD": "1", "STRATALINT_CACHE_REPO": repo,
    }


def replay(directory, executable, publication):
    source = directory / "source"
    base = create_source(source, publication)
    old_b = digest(source / ".lake/build/lib/lean/D5/B.olean")
    store = directory / "releases"
    tag, manifest, full_bytes = create_volume(source, store, base)
    write(source, "D5/B.lean", "import D5.A\ndef valB : Nat := valA + 2\n")
    head = commit(source, "Change one module")
    root = directory / "consumer with spaces"
    run(directory, "git", "clone", "-q", str(source), str(root))
    env = fixture_api(directory, store, base, head) | {"GITHUB_WORKSPACE": str(root)}
    marker = root / MARKER
    install = (executable, "install-release-base", "verification", tag, base)
    prepare = (executable, "prepare-release-compiler", root)
    env["LEAN_CACHE_MODE"] = "verification"
    full = directory / "full consumer"
    run(directory, "git", "clone", "-q", str(source), str(full))
    run(full, *install, manifest, env=env | {"GITHUB_WORKSPACE": str(full), "LEAN_CACHE_RELEASE_SPARSE": "0"},
        contains='"status":"hit"')
    assert (full / ".lake/build/lib/lean/D5/C.olean").is_file() and not (full / MARKER).exists()
    run(root, *install, "0" * 64, env=env, code=2, contains="manifest digest")
    assert not marker.exists()
    run(root, executable, "install-sparse-base", "verification", tag, head, manifest,
        env=env, code=2, contains="selected producer")
    assert not marker.exists()
    result = run(root, *install, manifest, env=env)
    receipt = next(json.loads(line.split(" ", 1)[1]) for line in result.splitlines()
                   if line.startswith("LEAN_CACHE_SPARSE-SEED "))
    assert receipt["status"] == "installed" and receipt["requests"] > 0, receipt
    assert 0 < receipt["payload_bytes"] < full_bytes, receipt
    plan = json.loads(marker.read_bytes())
    assert (directory / "environment").read_text().splitlines() == [f"LEAN_CACHE_SPARSE_PLAN={marker}"]
    assert (plan["base_commit"], plan["target_commit"], plan["base_manifest_sha256"]) == (base, head, manifest)
    assert plan["restore_modules"] == ["D5.A"], plan
    assert plan["rebuild_modules"] == ["D5.B", TARGET], plan
    assert "D5.C" in plan["inherit_modules"], plan
    products = root / ".lake/build/lib/lean/D5"
    assert (products / "A.olean").is_file() and not (products / "B.olean").exists()
    for fields, reason in (
        ({"target_commit": base}, "does not match the target checkout"),
        ({"schema": "invalid"}, "does not match the target checkout"),
    ):
        marker.write_text(json.dumps(plan | fields), encoding="utf-8")
        run(root, *prepare, env=env, code=2, contains=reason)
        assert not (products / "B.olean").exists()
    marker.unlink()
    marker.symlink_to(root / "missing-plan")
    run(root, *prepare, env=env, code=2, contains="must be a regular file")
    marker.unlink()
    run(root, *prepare, env=env | {"LEAN_CACHE_SPARSE_PLAN": str(marker)}, code=2, contains="No such file")
    marker.write_text(json.dumps(plan), encoding="utf-8")
    run(root, *prepare, env=env | {"LEAN_CACHE_SPARSE_PLAN": str(directory / "wrong.json")},
        code=2, contains="does not belong to this workspace")
    run(root, *prepare, env=env | {"LEAN_CACHE_RELEASE_VOLUMES": "0"},
        code=2, contains="requires completed volume Release preparation")
    output = run(root, *prepare, env=env, contains='"sparse":true')
    loaded = [json.loads(line.split(" ", 1)[1]) for line in output.splitlines()
              if line.startswith("LEAN_CACHE_COMPILER_PLAN ")]
    assert loaded and all(row == {"base": base, "target": head, "manifest_sha256": manifest} for row in loaded)
    assert digest(products / "B.olean") != old_b
    assert (products / "S0/Tower/GoldenGapWord.olean").is_file()
    assert not (products / "C.olean").exists() and json.loads(marker.read_bytes()) == plan
    # Resume the persisted full-restore state through the same package entrypoint.
    marker.write_text(json.dumps(plan | {"restoring_full": True}), encoding="utf-8")
    run(root, *prepare, env=env, contains="full-fallback")
    assert not marker.exists() and (products / "C.olean").is_file()
    assert digest(products / "B.olean") != old_b
    return {"requests": receipt["requests"], "range_bytes": receipt["payload_bytes"],
            "whole_bytes": full_bytes, "restored": plan["restore_modules"],
            "rebuilt": plan["rebuild_modules"], "full_retry": "passed"}


def prepare_routes(directory, executable):
    driver = directory / "driver with spaces"
    checkout = directory / "selected checkout"
    checkout.mkdir()
    profile = write(driver, "Meta/verified-release-compiler/mise.toml", "")
    capture = """[[ "$FULL_BUILD" == 1 && "$STRATALINT_ACCEPT_COLD_BUILD" == 1 && "$PYTHONUNBUFFERED" == 1 ]] || exit 3
printf '%s\n' "$PWD" "$0" "$@"
"""
    publisher = write(driver, "tools/scripts/worktree/lean-cache-publish.sh", capture)
    mise = write(directory, "commands/mise", "#!/bin/bash\n" + capture)
    mise.chmod(0o755)
    env = os.environ | {"PATH": str(mise.parent) + os.pathsep + os.environ["PATH"],
                        "LEAN_CACHE_SPARSE_PLAN": "", "LEAN_CACHE_MODE": "verification",
                        "LEAN_CACHE_INDEXED": "1", "GITHUB_REF": REF, "GITHUB_SHA": "a" * 40}
    command = (executable, "prepare-release-compiler", driver)
    assert run(driver, *command, env=env).splitlines() == [
        str(driver), str(mise), "-C", str(profile.parent), "exec", "http:trureturing-compiled-judge-runtime",
        "--", "/usr/bin/env", "-C", str(driver), "trureturing-compiled-judge-runtime",
        "--host-root", str(driver), "prepare-verified-release",
    ]
    for path, mode, indexed in ((checkout, "verification", "1"), (driver, "production", "1"),
                                (driver, "verification", "0")):
        expected = [str(path), str(publisher), "publish", "--repository", ".", "--mode", mode, "--prepare-only"]
        if mode == "verification":
            expected += ["--source-ref", REF, "--source-commit", env["GITHUB_SHA"]]
        if indexed == "1":
            expected += ["--indexed"]
        assert run(path, *command, env=env | {"LEAN_CACHE_MODE": mode, "LEAN_CACHE_INDEXED": indexed}).splitlines() == expected
    profile.unlink()
    assert run(driver, *command, env=env).splitlines()[1] == str(publisher)
    run(driver, *command, env=env | {"GITHUB_REF": ""}, code=2, contains="requires GITHUB_REF")



def main(package, source):
    package = package.resolve()
    assert re.fullmatch("[0-9a-f]{40}", source)
    assert (package / "SOURCE_COMMIT").read_text(encoding="utf-8") == source + "\n"
    publication = package / "lib/publication"
    sys.path.insert(0, str(publication / "tools/scripts/worktree"))
    with tempfile.TemporaryDirectory(prefix="compiler-sparse-package-") as directory:
        root = Path(directory).resolve()
        executable = package / "bin/trureturing-compiler-publication"
        prepare_routes(root, executable)
        result = replay(root, executable, publication)
        result["prepare_routes"] = ["sparse", "verified", "publisher"]
    print("SPARSE_PACKAGE " + json.dumps({"source": source, **result}, sort_keys=True))


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2])
