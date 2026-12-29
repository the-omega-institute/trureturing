"""Read protected compiler pins and Report history."""

import atexit
from functools import cache
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
from threading import Lock
import zipfile


_pin_spec = importlib.util.spec_from_file_location(
    "pin_source", Path(__file__).resolve().parents[1] / "actions/lean-cache-shards/pin-source.py"
)
pin = importlib.util.module_from_spec(_pin_spec)
_pin_spec.loader.exec_module(pin)

PREFIX = pin.PREFIX
SHA = pin.SHA
positive_id = pin.positive_id


@cache
def _archive_checks(runtime):
    # Reuse one reader per worker, including large restores with many tiny archives.
    child = subprocess.Popen([runtime, "report-archive-checks"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, text=True, encoding="utf-8")
    lock = Lock()

    @atexit.register
    def close():
        child.stdin.close()
        child.stdout.close()
        child.wait()

    def check(operation, request):
        with lock:
            print(json.dumps([operation, request], separators=(",", ":")), file=child.stdin, flush=True)
            return json.loads(child.stdout.readline())
    return check


def first_parents(tip, marker, *, api=None, deadline=None):
    return pin.first_parents(tip, marker, api_request=api, deadline=deadline)


REPORT_TAG = re.compile(r"lean-modules-([0-9a-f]{40})-report")
OWNER_LAYOUT = "report-compiler-owners-v1.json"
COMPILER_WORKFLOW = "cache-release-publish.yml"


def compiler_origin(row):
    repo = os.environ["GITHUB_REPOSITORY"]
    event = row.get("event")
    return (row.get("path") == ".github/workflows/" + COMPILER_WORKFLOW
            and row.get("head_branch") == "dev"
            and (row.get("repository") or {}).get("full_name") == repo
            and (row.get("head_repository") or {}).get("full_name") == repo
            and (event in {"push", "schedule"} or (event == "workflow_dispatch"
                 and (row.get("actor") or {}).get("login") == "loning"
                 and (row.get("triggering_actor") or {}).get("login") == "loning")))


def run_artifacts(run):
    return [item for page in pin.api(f"actions/runs/{run}/artifacts?per_page=100", pages=True)
            for item in page["artifacts"]]


def recorded_parent_source(run):
    """Read the run-scoped source pin even when its current attempt has failed."""
    name = f"generation-pin-{run}"
    matching = [row for row in run_artifacts(run) if not row["expired"] and row["name"] == name]
    if len(matching) > 1:
        raise ValueError(f"expected a single unexpired artifact named {name}")
    if not matching:
        return None
    artifact = matching[0]
    identifier = positive_id(artifact["id"])
    repository = os.environ["GITHUB_REPOSITORY"]
    data, _ = pin.gh_read("api", f"repos/{repository}/actions/artifacts/{identifier}/zip")
    if artifact.get("digest") != "sha256:" + hashlib.sha256(data).hexdigest():
        raise ValueError(f"compiler run {run} source pin differs from its digest")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        if archive.namelist() != ["source"] or archive.getinfo("source").file_size != 41:
            raise ValueError(f"invalid source pin archive for compiler run {run}")
        source = archive.read("source").decode().removesuffix("\n")
    if not SHA.fullmatch(source):
        raise ValueError(f"invalid pinned source for compiler run {run}")
    return source
