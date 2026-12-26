"""Select started compiler and report publications on protected dev in source order."""

import argparse
import atexit
from contextlib import suppress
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
INDEX_SCHEMA = pin.INDEX_SCHEMA
MAX_INDEX = pin.MAX_INDEX
DIGEST = pin.DIGEST
SHA = pin.SHA
positive_id = pin.positive_id
unique_object = pin.unique_object
exact_release = pin.exact_release
uploaded = pin.uploaded
read_asset = pin.read_asset
publication_status = pin.publication_status


@cache
def _archive_checks(runtime):
    # Reuse one reader per worker, including large restores with many tiny archives.
    child = subprocess.Popen([runtime, "report-archive-checks"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, text=True, encoding="utf-8")
    # Preserve line endings so a bare CR at EOF cannot stand in for the writer's LF.
    child.stdout.reconfigure(newline="")
    lock = Lock()

    @atexit.register
    def close():
        with suppress(BrokenPipeError):
            child.stdin.close()
        child.stdout.close()
        child.wait()

    def check(operation, request):
        with lock:
            print(json.dumps([operation, request], separators=(",", ":")), file=child.stdin, flush=True)
            reply = child.stdout.readline()
            if operation != "report-prebuilt-misses":
                return json.loads(reply)
            if not reply.endswith("\n"):
                # A bare CR splits readline(), but the writer frames replies with LF.
                # Drain the rest of this rejected reply before releasing the lock.
                while reply.endswith("\r"):
                    reply = child.stdout.readline()
                return None
            try:
                return json.loads(reply)
            except RecursionError:
                return None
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
REPORT_PLANS = ("candidate-index.json", "index.json", "publication-layout.json", OWNER_LAYOUT, "report-progress-v1.json")


COMPILER_WORKFLOW = "cache-release-publish.yml"
LIVE_RUN_STATES = {"in_progress", "waiting", "pending", "queued", "requested"}


def outputs(**values):
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        for name, value in values.items():
            print(f"{name}={value}", file=output)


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


def named_artifact(artifacts, name):
    matching = [item for item in artifacts if item["name"] == name]
    if len(matching) > 1 or any(item["expired"] for item in matching):
        raise ValueError(f"expected a single unexpired artifact named {name}")
    return matching[0] if matching else None


def read_report_plan(tag, source, assets, name):
    row = uploaded(assets, name)
    if row is None:
        return None
    plan = read_asset(row)
    if name in (OWNER_LAYOUT, "report-progress-v1.json"):
        expected = {"schema": "report-progress-v1", "source": source}
    elif name == "publication-layout.json":
        expected = {"version": tag, "kind": "report"}
    else:
        expected = {"schema": INDEX_SCHEMA, "version": tag, "source": source, "kind": "report",
                    "compiler_version": PREFIX + source}
    if any(plan.get(key) != value for key, value in expected.items()):
        raise ValueError(f"report plan {tag}/{name} differs from its source")
    return plan


def recorded_parent_source(run):
    """Read the run-scoped source pin even when its current attempt has failed."""
    artifact = named_artifact(
        [row for row in run_artifacts(run) if not row["expired"]], f"generation-pin-{run}",
    )
    if artifact is None:
        return None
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
    if os.environ.get("TRURETURING_REPORT_PHASE"):
        order = phase_query("current", [[r["run_started_at"], r["id"], r["run_attempt"]] for r in live])
        if order == "published" and not live:
            return []
        if not isinstance(order, list) or sorted(order) != list(range(len(live))):
            raise ValueError("invalid compiler selection order")
        return [live[i] for i in order]
    return sorted(live, key=lambda row: (row["run_started_at"], row["id"]), reverse=True)


def session_state(run, attempt, row):
    if runtime := os.environ.get("TRURETURING_REPORT_SESSION"):
        state = _archive_checks(runtime)("report-session", [
            run, attempt, row["id"], row["run_attempt"], row["status"], row["conclusion"]])
        if state not in ("active", "ended", "changed"):
            raise ValueError("invalid compiler session observation")
        return state
    # Older controllers do not install the session reader at pin time.
    if row["run_attempt"] != attempt:
        return "changed"
    return "active" if row["status"] in LIVE_RUN_STATES and row["conclusion"] is None else "ended"


def compiler_writer_started(row):
    """A waiting wrapper (including a retry with a durable pin) cannot own the writer yet."""
    run, attempt = positive_id(row["id"]), positive_id(row["run_attempt"])
    pages = pin.api(f"actions/runs/{run}/attempts/{attempt}/jobs?per_page=100", pages=True)
    if runtime := os.environ.get("TRURETURING_REPORT_SESSION"):
        jobs = [[job["run_id"], job["run_attempt"], job["name"], job.get("runner_id")]
                for page in pages for job in page["jobs"]]
        result = _archive_checks(runtime)("report-writer", [run, attempt, jobs])
        if type(result) is not bool:
            raise ValueError("invalid compiler writer observation")
        return result
    for page in pages:
        for job in page["jobs"]:
            name = job["name"].removeprefix("writer / ")
            if (job["run_id"] == run and job["run_attempt"] == attempt and (job.get("runner_id") or 0) > 0
                    and (name in ("pin", "deployment / status") or name.startswith("publish / "))):
                return True
    return False


def matched_writer(row):
    """The durable pin matches and the refreshed attempt is active."""
    attempt = row["run_attempt"]
    # Older controllers have no phase reader. The original positive_id also
    # accepts integers outside the reader's u64 wire format.
    if not os.environ.get("TRURETURING_REPORT_PHASE") or attempt >= 2**64:
        return attempt == 1 or compiler_writer_started(row)
    action = phase_query("writer", [attempt, True, True, None])
    if action == "admit":
        return True
    if action == "jobs":
        action = phase_query("writer", [attempt, True, True, compiler_writer_started(row)])
        if action in ("await", "next"):
            # Unlike writer_source, we already have the source and fresh row.
            return action == "await"
    raise ValueError("invalid compiler writer decision")


def matching_parent(source, *saved_runs):
    """Find the current attempt that owns a pending source, with an optional saved run ID."""
    def read_run(run):
        row = pin.api(f"actions/runs/{run}")
        if row.get("id") != run or not compiler_origin(row):
            raise ValueError(f"invalid protected compiler run {run}")
        positive_id(row["run_attempt"])
        return row

    runs = dict.fromkeys(positive_id(row["id"]) for row in active_compiler_runs())
    for run in saved_runs:
        if run is not None:
            runs[positive_id(run)] = None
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


def compiler_source(tip, marker):
    """Prefer a requested unfinished compiler Release, otherwise resume in source order."""
    preferred = os.environ.get("COMPILER_RESUME_SOURCE")
    if preferred and not SHA.fullmatch(preferred):
        raise ValueError("COMPILER_RESUME_SOURCE must be a lowercase full commit SHA")
    if tip == marker:
        return tip
    refs = pin.publication_refs()
    if not refs:
        return tip
    candidates = [source for source in reversed(first_parents(tip, marker)) if source in refs]
    if preferred in candidates:
        candidates.remove(preferred)
        candidates.insert(0, preferred)
    for source in candidates:
        tag = PREFIX + source
        assets = exact_release(tag, source, refs[source])
        index = uploaded(assets, "index.json")
        if index is not None and (index.get("label") == pin.VERIFIED_COMPILER_INDEX or
                                  "published.json" in assets):
            if pin.index_status("compiler", source, assets, marker=None) in {"published", "legacy"}:
                continue
        for name in ("candidate-index.json", "publication-layout.json", "compiler-plan-v2.json", "index.json"):
            row = uploaded(assets, name)
            if row is None:
                continue
            plan = read_asset(row)
            if name == "index.json" and "kind" not in plan:
                continue  # Historical combined-format index.
            if plan.get("kind") != "compiler" or plan.get("version") != tag:
                raise ValueError(f"compiler plan {tag}/{name} differs from its source")
            if name != "publication-layout.json" and (
                    plan.get("source") != source or plan.get("schema") != INDEX_SCHEMA):
                raise ValueError(f"compiler plan {tag}/{name} differs from its source")
            return source
    return tip


def select_backlog(*, parent_run=None):
    """Return Actions outputs for the oldest outstanding publication, if any."""
    outputs = dict(source="", pending_source="", pending_reason="", parent_run="", parent_attempt="", parent_active="")
    marker = pin.marker_source("report")
    refs = {row["ref"].removeprefix("refs/tags/"): row["object"]
            for row in pin.api("git/matching-refs/tags/" + PREFIX)}
    reports = {match[1]: tag for tag in refs if (match := REPORT_TAG.fullmatch(tag))}
    candidates = reports.keys() - {marker}
    tip = pin.protected_tip("dev")
    lineage = first_parents(tip, marker) if marker or candidates else ()
    native = os.environ.get("TRURETURING_REPORT_PHASE")
    sources = (phase_query("backlog", [lineage, list(reports), marker]) if native else
               [source for source in reversed(lineage) if source in candidates])
    for source in sources:
        tag = reports[source]
        assets = exact_release(tag, source, refs[tag])
        status = pin.index_status("report", source, assets, marker)
        skip = phase_query("release", [status, False, None]) == "skip" if native else status == "published"
        if skip:
            continue
        for name in REPORT_PLANS:
            plan = read_report_plan(tag, source, assets, name)
            if plan is not None:
                break
        else:
            continue
        compiler = publication_status("compiler", source)
        ready = phase_query("release", [status, True, compiler]) == "ready" if native else compiler == "published"
        if ready:
            return dict(outputs, source=source)
        progress_name = OWNER_LAYOUT if OWNER_LAYOUT in assets else "report-progress-v1.json"
        progress = plan if name == progress_name else read_report_plan(tag, source, assets, progress_name)
        saved = progress.get("compiler_parent") if progress else None
        saved_run = None
        if saved is not None:
            saved_run = positive_id(saved["run"])
            positive_id(saved["attempt"])
        parent = matching_parent(source, saved_run, parent_run)
        if native:
            reason = phase_query("pending", [compiler, [saved_run, saved["attempt"]] if saved else None,
                                 [parent["id"], parent["run_attempt"], parent["status"],
                                  parent["conclusion"]] if parent else None])
            active = reason == "compiler-active"
        else:
            active = parent is not None and parent["status"] in LIVE_RUN_STATES and parent["conclusion"] is None
            reason = f"compiler-{compiler}"
            if parent and parent["id"] == saved_run and parent["run_attempt"] < saved["attempt"]:
                reason = "stale"
            elif active:
                reason = "compiler-active"
            elif parent and parent["status"] == "completed" and parent["conclusion"] != "success":
                reason = "compiler-failed"
        if reason == "stale":
            raise ValueError(f"compiler attempt for {source} predates its persisted report plan")
        return dict(outputs, pending_source=source, pending_reason=reason,
                    parent_run=parent["id"] if parent else "", parent_attempt=parent["run_attempt"] if parent else "",
                    parent_active=str(active).lower())
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--parent-run", type=int, help="saved compiler run ID to check for a pending report")
    mode.add_argument("--pin-compiler", action="store_true", help="pin the next compiler publication")
    args = parser.parse_args()
    if args.pin_compiler:
        pin.pin(skip_published="compiler", select_compiler=compiler_source)
        return
    result = select_backlog(parent_run=args.parent_run)
    if os.environ.get("GITHUB_OUTPUT"):
        outputs(**result)
    else:
        for name, value in result.items():
            print(f"{name}={value}")


if __name__ == "__main__":
    main()
