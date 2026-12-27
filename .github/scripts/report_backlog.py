"""Read protected compiler sessions, publication status and Report history."""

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
MAX_INDEX = pin.MAX_INDEX
SHA = pin.SHA
positive_id = pin.positive_id
unique_object = pin.unique_object
publication_status = pin.publication_status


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


def phase_query(step, observations):
    reader = _archive_checks(os.environ["TRURETURING_REPORT_PHASE"])
    result = reader("report-phase", [step, observations])
    if result is None:
        raise ValueError(f"invalid report phase observation for {step}")
    return result


def first_parents(tip, marker, *, api=None, deadline=None):
    return pin.first_parents(tip, marker, api_request=api, deadline=deadline)


REPORT_TAG = re.compile(r"lean-modules-([0-9a-f]{40})-report")
OWNER_LAYOUT = "report-compiler-owners-v1.json"
COMPILER_WORKFLOW = "cache-release-publish.yml"
LIVE_RUN_STATES = {"in_progress", "waiting", "pending", "queued", "requested"}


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


def active_compiler_runs():
    """Query protected active compiler runs in newest-first order for this wake."""
    live = []
    for status in ("in_progress", "waiting"):
        for page in pin.api(
                f"actions/workflows/{COMPILER_WORKFLOW}/runs?branch=dev&status={status}&per_page=100",
                pages=True):
            live.extend(row for row in page["workflow_runs"]
                        if compiler_origin(row) and row["status"] == status)
    order = phase_query("current", [[r["run_started_at"], r["id"], r["run_attempt"]] for r in live])
    if order == "published" and not live:
        return []
    if not isinstance(order, list) or sorted(order) != list(range(len(live))):
        raise ValueError("invalid compiler selection order")
    return [live[i] for i in order]


def session_state(run, attempt, row):
    runtime = os.environ["TRURETURING_REPORT_SESSION"]
    state = _archive_checks(runtime)("report-session", [
        run, attempt, row["id"], row["run_attempt"], row["status"], row["conclusion"]])
    if state not in ("active", "ended", "changed"):
        raise ValueError("invalid compiler session observation")
    return state


def compiler_writer_started(row):
    """A waiting wrapper (including a retry with a durable pin) cannot own the writer yet."""
    run, attempt = positive_id(row["id"]), positive_id(row["run_attempt"])
    runtime = os.environ["TRURETURING_REPORT_SESSION"]
    pages = pin.api(f"actions/runs/{run}/attempts/{attempt}/jobs?per_page=100", pages=True)
    jobs = [[job["run_id"], job["run_attempt"], job["name"], job.get("runner_id")]
            for page in pages for job in page["jobs"]]
    result = _archive_checks(runtime)("report-writer", [run, attempt, jobs])
    if type(result) is not bool:
        raise ValueError("invalid compiler writer observation")
    return result


def matched_writer(row):
    """The durable pin matches and the refreshed attempt is active."""
    attempt = row["run_attempt"]
    action = phase_query("writer", [attempt, True, True, None])
    if action == "admit":
        return True
    if action == "jobs":
        action = phase_query("writer", [attempt, True, True, compiler_writer_started(row)])
        if action in ("await", "next"):
            return action == "await"
    raise ValueError("invalid compiler writer decision")


def matching_parent(source, saved_run=None):
    """Find the current attempt that owns a pending source, with an optional saved run ID."""
    def read_run(run):
        row = pin.api(f"actions/runs/{run}")
        if row.get("id") != run or not compiler_origin(row):
            raise ValueError(f"invalid protected compiler run {run}")
        positive_id(row["run_attempt"])
        return row

    runs = dict.fromkeys(positive_id(row["id"]) for row in active_compiler_runs())
    if saved_run is not None:
        runs[positive_id(saved_run)] = None
    ended = None
    for run in runs:
        read_run(run)
        if recorded_parent_source(run) == source:
            # The artifact is stable across attempts. Refresh the current attempt
            # after reading it, and let the planner verify that attempt's plan.
            row = read_run(run)
            if session_state(run, row["run_attempt"], row) == "active":
                # A first-attempt pin is created under the writer lock. A retry
                # can have inherited this same artifact before obtaining the lock.
                if matched_writer(row):
                    return row
                continue
            if ended is None:
                ended = row
    return ended
