"""Observe protected compiler sessions and authenticate plans for the Report coordinator."""

from datetime import datetime, timedelta, timezone
import hashlib
import io
import json
import os
import re
import zipfile

import report_backlog as backlog
from report_backlog import (LIVE_RUN_STATES, MAX_INDEX, SHA, _archive_checks, compiler_origin,
                            pin, positive_id, run_artifacts, session_state, unique_object)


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


def plan_job(run, attempt, jobs, history):
    runtime = os.environ["TRURETURING_REPORT_PLAN"]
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
    runtime = os.environ["TRURETURING_REPORT_SESSION"]
    artifacts = run_artifacts(run)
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
    runtime = os.environ["TRURETURING_REPORT_PLAN"]
    metadata = [source, plan.get("schema"), plan.get("source"), plan.get("version"), plan.get("kind"), dag]
    return _archive_checks(runtime)("report-plan-source", metadata) is True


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
