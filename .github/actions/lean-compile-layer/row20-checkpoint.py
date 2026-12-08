"""Restore authenticated row 20 common outputs through the pinned native reader."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile


REPO = "the-omega-institute/trureturing"
SCRIPT = ".github/actions/lean-compile-layer"
CONTROLLER_PATHS = {f"{SCRIPT}/{name}" for name in (
    "action.yml", "row20-checkpoints.json", "row20-checkpoint.py", "row20-lake"
)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def output(*argv, env=None):
    return subprocess.check_output(argv, env=env, text=True).strip()


def git(*argv):
    return output("git", "--no-lazy-fetch", *argv)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def seed(project, dependencies):
    return {
        "PROJECT_SEED": hashlib.sha256(
            json.dumps([project, "common", []], separators=(",", ":")).encode()
        ).hexdigest(),
        "DEPENDENCY_SEED": hashlib.sha256(dependencies).hexdigest(),
    }


def validate_asset(row, asset, origin):
    binding = asset["workflow_run"]
    require(
        (asset["id"], asset["name"], asset["size_in_bytes"], asset["digest"], asset["expired"])
        == (row["id"], row["name"], row["zip_bytes"], row["digest"], False)
        and (binding["id"], binding["head_sha"], binding["head_branch"])
        == (int(origin["GITHUB_RUN_ID"]), origin["GITHUB_SHA"], origin["GITHUB_REF"].removeprefix("refs/heads/"))
        and binding["repository_id"] == binding["head_repository_id"] == 1296799024,
        "Checkpoint Actions identity differs",
    )


def unpack(row, archive, directory, origin, seeds):
    require(
        archive.stat().st_size == row["zip_bytes"] and "sha256:" + digest(archive) == row["digest"],
        "Checkpoint ZIP size or SHA-256 differs",
    )
    with zipfile.ZipFile(archive) as package:
        require(sorted(package.namelist()) == ["manifest.json", "outputs.tar.gz"],
                "Unexpected checkpoint members")
        info = package.getinfo("manifest.json")
        require(info.file_size <= 65536, "Checkpoint manifest exceeds its bound")
        content = package.read(info)
        record = json.loads(content)
        require(record["identity"] == origin and record["seeds"] == seeds, "Wrong source, run, stage or platform")
        require(record["groups"] == row["groups"] and record["files"] > 0, "Wrong group or file count")
        info = package.getinfo("outputs.tar.gz")
        require(info.file_size == row["payload_bytes"], "Wrong checkpoint payload size")
        payload = directory / "outputs.tar.gz"
        with package.open(info) as source, payload.open("xb") as target:
            shutil.copyfileobj(source, target)
    require(digest(payload) == record["sha256"], "Checkpoint payload SHA-256 differs")
    (directory / "manifest.json").write_bytes(content)
    return record


def restore(plan):
    origin = plan["origin"]
    current = os.environ
    require(
        (current["GITHUB_REPOSITORY"], current["RUNNER_OS"], current["RUNNER_ARCH"])
        == (REPO, "Linux", "ARM64")
        and current["GITHUB_REF_PROTECTED"] == "true"
        and current["GITHUB_EVENT_NAME"] == "workflow_dispatch"
        and current["GITHUB_REF_NAME"].startswith("integration-ci-publication-managed-lean-fixed-recovery-")
        and current["GITHUB_REF_NAME"].endswith("-tests")
        and not current.get("LEAN_LAYER_TARGETS", "").strip()
        and current["GITHUB_SHA"] == current["GITHUB_WORKFLOW_SHA"] == git("rev-parse", "HEAD"),
        "Unexpected publication checkpoint destination",
    )
    source = origin["GITHUB_SHA"]
    require(re.fullmatch(r"[0-9a-f]{40}", source), "Invalid original commit")
    subprocess.run(["git", "--no-lazy-fetch", "fetch", "--no-tags", "--depth=1",
                    f"https://github.com/{REPO}.git", source], check=True)
    require(git("cat-file", "-p", "HEAD").splitlines()[1] == f"parent {source}",
            "Controller is not a direct child of the original source")
    changed = set(git("diff", "--no-renames", "--name-only", source, "HEAD").splitlines())
    require(changed == CONTROLLER_PATHS, f"Checkpoint controller delta differs: {changed}")
    pins = subprocess.check_output(["git", "--no-lazy-fetch", "ls-tree", source, "--",
                                    "lean-toolchain", "lake-manifest.json"])
    seeds = seed(source, pins)
    require(seeds == plan["seeds"], "Original source seed differs")
    rows = plan["entries"]
    require([entry["name"] for entry in rows] == [
        f"lean-compile-progress-{origin['GITHUB_RUN_ID']}-common-2-{index}"
        for index in range(1, 4)
    ], "Unexpected original stage or attempt sequence")
    helper = ".github/actions/lean-report-compile-checkpoint/progress.py"
    for row in rows:
        endpoint = f"repos/{REPO}/actions/artifacts/{row['id']}"
        validate_asset(row, json.loads(output("gh", "api", endpoint)), origin)
        with tempfile.TemporaryDirectory(dir=current["RUNNER_TEMP"]) as name:
            directory = Path(name)
            archive = directory / "download.zip"
            with archive.open("xb") as target:
                subprocess.run(["gh", "api", "--allow-escape-sequences", endpoint + "/zip"],
                               check=True, stdout=target)
            record = unpack(row, archive, directory, origin, seeds)
            log = output(sys.executable, "-B", helper, "restore", str(directory),
                         env=dict(current) | origin | seeds)
            require(log == f"LEAN_REPORT_PROGRESS restored={record['files']} bytes={row['payload_bytes']}",
                    f"Native reader did not restore the admitted payload: {log}")
            print("ROW20_CHECKPOINT_RESTORED " + json.dumps({
                "artifact": row["id"], "source": source, "controller": current["GITHUB_SHA"],
                "digest": row["digest"], "run": int(origin["GITHUB_RUN_ID"]),
                "groups": record["groups"], "files": record["files"],
            }), flush=True)


if __name__ == "__main__":
    restore(json.loads(Path(sys.argv[1]).read_bytes()))
