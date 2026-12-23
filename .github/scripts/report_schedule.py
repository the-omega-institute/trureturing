"""Select and observe protected compiler runs for the exclusive report publisher."""

import argparse
from datetime import datetime, timedelta, timezone
import hashlib
import io
import json
import os
from pathlib import Path
import re
import time
import zipfile

import report_backlog as backlog
from report_backlog import (DIGEST, INDEX_SCHEMA, LIVE_RUN_STATES, MAX_INDEX, PREFIX, SHA, _archive_checks, compiler_origin,
                            named_artifact, outputs, phase_query, pin, positive_id, run_artifacts, session_state, unique_object)


def require_first_parent(source):
    if not isinstance(source, str) or not SHA.fullmatch(source):
        raise ValueError("invalid report source")
    backlog.first_parents(pin.protected_tip("dev"), source)


def compiler_run(run):
    row = pin.api(f"actions/runs/{positive_id(run)}")
    if row.get("id") != run or not compiler_origin(row):
        raise ValueError(f"compiler parent {run} changed identity or attempt")
    return row


def live(row):
    return row is not None and row["status"] in LIVE_RUN_STATES and row["conclusion"] is None


def current_attempt(run, attempt):
    return session_state(run, attempt, compiler_run(run)) == "active"


def parent_finished(run, attempt):
    parent = compiler_run(run)
    if parent["run_attempt"] != attempt:
        raise ValueError(f"compiler parent {run}/{attempt} changed identity or attempt")
    if parent["status"] == "completed" and parent["conclusion"] == "success":
        return True
    if not live(parent):
        raise ValueError(f"compiler parent {run}/{attempt} ended with {parent['conclusion'] or parent['status']}")
    return False


def parent_source(run, attempt):
    while True:
        source = backlog.recorded_parent_source(run)
        if source:
            return source
        if parent_finished(run, attempt):
            pages = pin.api(f"actions/runs/{run}/attempts/{attempt}/jobs?per_page=100", pages=True)
            if any(job["name"] in ("pin", "publish / pin") and job["run_id"] == run
                   and job["run_attempt"] == attempt and job["conclusion"] == "success"
                   and any(step["name"] == pin.SUPERSEDED_WORKFLOW_STEP and step["conclusion"] == "success"
                           for step in job.get("steps", []))
                   for page in pages for job in page["jobs"]):
                return None
            raise ValueError(f"successful compiler parent {run}/{attempt} has no source pin")
        time.sleep(20)


def plan_job(run, attempt, jobs, history):
    if runtime := os.environ.get("TRURETURING_REPORT_PLAN"):
        rows = [[job["name"], job["run_id"], job["run_attempt"], job.get("conclusion"), job.get("status")]
                for job in jobs]
        index = _archive_checks(runtime)("report-plan-job", [run, attempt, history, rows])
        if index == "wait":
            return None
        if index == "ambiguous":
            raise ValueError("expected a single effective compiler plan job")
        if type(index) is not int or not 0 <= index < len(jobs):
            raise ValueError("invalid compiler job selection, different run or later attempt")
        return jobs[index]
    # Older publishers do not expose the job and source checks.
    if history:
        # A failed-job rerun inherits earlier jobs that were not rerun. Keep
        # every job tied at the newest attempt so ambiguous plans still fail.
        newest = {}
        for job in jobs:
            job_attempt = positive_id(job["run_attempt"])
            if job["run_id"] != run or job_attempt > attempt:
                raise ValueError("compiler jobs belong to a different run or later attempt")
            name = job["name"]
            newest[name] = max(newest.get(name, 0), job_attempt)
        jobs = [job for job in jobs if job["run_attempt"] == newest[job["name"]]]
    plans = [job for job in jobs if job["name"] in ("publish / plan", "writer / publish / plan")]
    if len(plans) > 1:
        raise ValueError("expected a single effective compiler plan job")
    if not plans or plans[0]["conclusion"] != "success":
        return None
    job = plans[0]
    plan_attempt = positive_id(job["run_attempt"])
    if plan_attempt > attempt or job["run_id"] != run:
        raise ValueError("compiler plan job belongs to a different run or later attempt")
    # A failed-job rerun can carry forward a successful plan. Its current
    # consumer must already be using that plan before reports can adopt it.
    if plan_attempt < attempt and not any(
            current["name"] == job["name"].removesuffix("plan") + "coordinate" and current["run_id"] == run
            and current["run_attempt"] == attempt and current["status"] == "in_progress" for current in jobs):
        return None
    return job


def timestamp_us(value):
    return (datetime.fromisoformat(value) - datetime(1970, 1, 1, tzinfo=timezone.utc)) // timedelta(microseconds=1)


def effective_plan_artifact(run, attempt):
    path = f"actions/runs/{run}/jobs"
    history = False
    try:
        pages = pin.api(f"{path}?filter=latest&per_page=100", pages=True)
    except RuntimeError as error:
        if not re.search(r"\(HTTP (500|502|503|504)\)\s*$", str(error)):
            raise
        pages = pin.api(f"{path}?filter=all&per_page=20", pages=True)
        history = True
    job = plan_job(run, attempt, [job for page in pages for job in page["jobs"]], history)
    if job is None:
        return None
    artifacts = run_artifacts(run)
    if runtime := os.environ.get("TRURETURING_REPORT_SESSION"):
        candidates = [dict(name=row["name"], id=row["id"], digest=row.get("digest"), expired=row["expired"],
                           created=timestamp_us(row["created_at"])) for row in artifacts
                      if row["name"] == f"module-plan-{run}"]
        result = _archive_checks(runtime)("report-plan-artifact", [
            run, timestamp_us(job["started_at"]), timestamp_us(job["completed_at"]), candidates])
        if result == "wait":
            return None
        if not isinstance(result, dict):
            raise ValueError("invalid or expired compiler artifact for the effective plan job")
        return dict(run=run, attempt=attempt, artifact_id=result["artifact_id"], digest=result["digest"])
    artifact = named_artifact(artifacts, f"module-plan-{run}")
    if artifact is None:
        return None
    if not DIGEST.fullmatch(artifact.get("digest") or ""):
        raise ValueError("compiler plan artifact has no SHA-256 digest")
    created = datetime.fromisoformat(artifact["created_at"])
    if not datetime.fromisoformat(job["started_at"]) <= created <= datetime.fromisoformat(job["completed_at"]):
        raise ValueError("compiler plan artifact was not produced by the effective plan job")
    return dict(run=run, attempt=attempt, artifact_id=positive_id(artifact["id"]), digest=artifact["digest"])


def wait_compiler_plan(run, attempt):
    while not parent_finished(run, attempt):
        session = effective_plan_artifact(run, attempt)
        if session:
            if not parent_finished(run, attempt):
                outputs(artifact_id=session["artifact_id"])
            return
        time.sleep(20)


def compiler_session(source, saved_run=None):
    """Observe one source-pinned active attempt without holding a worker."""
    if not isinstance(source, str) or not SHA.fullmatch(source):
        raise ValueError("invalid report source")
    row = backlog.matching_parent(source, saved_run)
    if not live(row):
        return None
    run, attempt = positive_id(row["id"]), positive_id(row["run_attempt"])
    try:
        session = effective_plan_artifact(run, attempt)
    except ValueError:
        if not current_attempt(run, attempt):
            return None
        raise
    return session if session is not None and current_attempt(run, attempt) else None


def plan_matches(source, plan):
    if not isinstance(plan, dict):
        return False
    dag = isinstance(plan.get("compiler_dag"), dict)
    if runtime := os.environ.get("TRURETURING_REPORT_PLAN"):
        metadata = [source, plan.get("schema"), plan.get("source"), plan.get("version"), plan.get("kind"), dag]
        return _archive_checks(runtime)("report-plan-source", metadata) is True
    expected = dict(schema=INDEX_SCHEMA, source=source, version=PREFIX + source, kind="compiler")
    return dag and all(plan.get(key) == value for key, value in expected.items())


def read_compiler_plan(source, session):
    """Read the exact authenticated plan, or return None if its attempt ended."""
    require_first_parent(source)
    run, attempt = positive_id(session["run"]), positive_id(session["attempt"])
    if not current_attempt(run, attempt):
        return None
    if backlog.recorded_parent_source(run) != source:
        raise ValueError(f"compiler parent {run}/{attempt} differs from report source {source}")
    try:
        if effective_plan_artifact(run, attempt) != session:
            raise ValueError(f"compiler plan {run}/{attempt} differs from selected artifact")
        artifact = positive_id(session["artifact_id"])
        repo = os.environ["GITHUB_REPOSITORY"]
        data, _ = pin.gh_read("api", f"repos/{repo}/actions/artifacts/{artifact}/zip")
    except (RuntimeError, ValueError):
        if not current_attempt(run, attempt):
            return None
        raise
    if "sha256:" + hashlib.sha256(data).hexdigest() != session["digest"]:
        raise ValueError(f"compiler plan artifact {artifact} differs from its digest")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        plan_members = [name for name in archive.namelist() if not name.startswith("compiler-producer/")]
        if (plan_members != ["module-plan.json"]
                or not 0 < archive.getinfo("module-plan.json").file_size <= MAX_INDEX):
            raise ValueError(f"invalid compiler plan archive {artifact}")
        plan = json.loads(archive.read("module-plan.json"), object_pairs_hook=unique_object)
    if not plan_matches(source, plan):
        raise ValueError(f"compiler plan {run}/{attempt} has invalid metadata for source {source}")
    return plan if current_attempt(run, attempt) else None


def require_publication(kind, source):
    require_first_parent(source)
    status = backlog.publication_status(kind, source)
    if status != "published":
        raise ValueError(f"exact {kind} publication {source} is {status}")


def require_compiler_release(source, parent):
    require_first_parent(source)
    status = backlog.publication_status("compiler", source)
    while status in {"missing", "staged"}:
        time.sleep(60)
        status = backlog.publication_status("compiler", source)
    if status != "published":
        raise ValueError(f"exact compiler publication {source} is {status}")
    outputs(ready="true")


def writer_source(row):
    """False skips this waiter. None refreshes the entire compiler listing."""
    run, attempt = positive_id(row["id"]), positive_id(row["run_attempt"])
    if not os.environ.get("TRURETURING_REPORT_PHASE"):
        # Historical controllers have no phase reader.
        if attempt == 1:
            source = backlog.recorded_parent_source(run)
            if source and current_attempt(run, attempt):
                return source
        return parent_source(run, attempt) if backlog.compiler_writer_started(row) else False

    observation = [attempt, None, None, None]
    source = None
    while True:
        action = phase_query("writer", observation)
        if action == "pin":
            source = backlog.recorded_parent_source(run)
            observation[1] = bool(source)
        elif action == "session":
            observation[2] = current_attempt(run, attempt)
        elif action == "jobs":
            observation[3] = backlog.compiler_writer_started(row)
        elif action == "admit":
            return source
        elif action == "next":
            return False
        elif action == "await":
            return parent_source(run, attempt)
        else:
            raise ValueError("invalid compiler writer decision")


def select_report(phase):
    # First drain a started source, including one whose compiler is still live.
    if phase == "backlog":
        pending = backlog.select_backlog()
        source = pending["source"] or pending["pending_source"]
        return source, pending["parent_run"] or None
    # Query the service again after the old report's verified promotion. The
    # workflow_run payload identifies the wake, which may be hours old now.
    while candidates := backlog.active_compiler_runs():
        for row in candidates:
            source = writer_source(row)
            if source is False:
                continue
            if source:
                return source, row["id"]
            break
        # A new owner may be acquiring the lock or uploading its pin.
        time.sleep(20)
    return pin.published_source("compiler") or "", None


def observe_compiler(source, parent):
    row = backlog.matching_parent(source, positive_id(parent)) if parent is not None else None
    if live(row):
        outputs(parent_run=row["id"], parent_attempt=row["run_attempt"], parent_active="true")
        return
    status = backlog.publication_status("compiler", source)
    if status in {"missing", "staged"}:
        hints = dict(parent_run=row["id"], parent_attempt=row["run_attempt"]) if row else {}
        outputs(cache_source=source, parent_active="false", **hints)
    elif status != "published":
        raise ValueError(f"exact compiler publication {source} is {status}")


def pin_report_phase(phase):
    run = os.environ["GITHUB_RUN_ID"]
    name = f"report-pin-{phase}-{run}"
    directory = Path(os.environ["RUNNER_TEMP"]) / "pin"
    directory.mkdir(exist_ok=True)
    pin_file = directory / "selection.json"
    prior = (named_artifact(run_artifacts(run), name)
             if os.environ["GITHUB_RUN_ATTEMPT"] != "1" else None)
    requested = os.environ.get("REPORT_BACKFILL_SOURCE")
    if prior:
        pin.gh_read("run", "download", run, "-R", os.environ["GITHUB_REPOSITORY"], "-n", name, "--dir", str(directory))
        selection = json.loads(pin_file.read_bytes())
        source, parent = selection["source"], selection["parent_run"]
    else:
        if os.environ["GITHUB_RUN_ATTEMPT"] != "1" and any(
                job["conclusion"] == "success" and job["name"].removeprefix("writer / ") == f"{phase} / pin"
                for page in pin.api(f"actions/runs/{run}/jobs?filter=all&per_page=100", pages=True) for job in page["jobs"]):
            raise ValueError(f"successful {phase} selection has lost its source pin")
        source, parent = (requested, None) if requested else select_report(phase)
        pin_file.write_text(json.dumps({"source": source, "parent_run": parent}) + "\n")
    if requested:
        if phase != "backlog" or requested != source or parent is not None:
            raise ValueError("published Report backfill differs from its pinned source")
        require_first_parent(source)
        for kind in ("compiler", "report"):
            if backlog.publication_status(kind, source) != "published":
                raise ValueError(f"published Report backfill requires the exact {kind} publication")
        outputs(already_published="true", cache_source=source)
    elif source:
        require_first_parent(source)
        if backlog.publication_status("report", source) == "published":
            outputs(already_published="true")
        else:
            observe_compiler(source, parent)
    outputs(source=source, upload=str(prior is None).lower())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--pin-report-phase", choices=("backlog", "current"))
    modes.add_argument("--confirm-report", metavar="SOURCE")
    modes.add_argument("--wait-compiler-plan", action="store_true", help="select the effective compiler plan artifact")
    modes.add_argument("--verify-compiler-parent", action="store_true", help="verify the pinned compiler attempt")
    modes.add_argument("--require-compiler-release", metavar="SOURCE", help="wait for the verified compiler release")
    parser.add_argument("--parent-run", type=int)
    parser.add_argument("--parent-attempt", type=int)
    args = parser.parse_args()
    parent = None
    if args.parent_run is not None or args.parent_attempt is not None:
        parent = positive_id(args.parent_run), positive_id(args.parent_attempt)
    if args.wait_compiler_plan or args.verify_compiler_parent:
        if not parent:
            parser.error("both parent identifiers are required")
        if args.wait_compiler_plan:
            wait_compiler_plan(*parent)
        else:
            parent_finished(*parent)
    elif args.pin_report_phase:
        pin_report_phase(args.pin_report_phase)
    elif args.confirm_report:
        require_publication("report", args.confirm_report)
    elif args.require_compiler_release:
        require_compiler_release(args.require_compiler_release, parent)
