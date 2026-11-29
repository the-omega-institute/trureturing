"""Select and observe protected compiler runs for the exclusive report publisher."""

import argparse
from datetime import datetime
import json
import os
from pathlib import Path
import re
import time

import report_backlog as backlog
from report_backlog import LIVE_RUN_STATES, compiler_origin, named_artifact, outputs, pin, positive_id, run_artifacts


def require_first_parent(source):
    if not isinstance(source, str) or not backlog.SHA.fullmatch(source):
        raise ValueError("invalid report source")
    backlog.first_parents(pin.protected_tip("dev"), source)


def parent_finished(run, attempt):
    parent = pin.api(f"actions/runs/{run}")
    if parent.get("id") != run or not compiler_origin(parent) or parent.get("run_attempt") != attempt:
        raise ValueError(f"compiler parent {run}/{attempt} changed identity or attempt")
    if parent["status"] == "completed" and parent["conclusion"] == "success":
        return True
    if parent["status"] not in LIVE_RUN_STATES or parent["conclusion"] is not None:
        raise ValueError(f"compiler parent {run}/{attempt} ended with {parent['conclusion'] or parent['status']}")
    return False


def parent_source(run, attempt):
    while True:
        source = backlog.recorded_parent_source(run)
        if source:
            return source
        if parent_finished(run, attempt):
            raise ValueError(f"successful compiler parent {run}/{attempt} has no source pin")
        time.sleep(20)


def wait_compiler_plan(run, attempt):
    while not parent_finished(run, attempt):
        jobs = [job for page in pin.api(f"actions/runs/{run}/jobs?filter=latest&per_page=100", pages=True)
                for job in page["jobs"]]
        plans = [job for job in jobs if job["name"] == "publish / plan"]
        if len(plans) > 1:
            raise ValueError("expected a single effective compiler plan job")
        if plans and plans[0]["conclusion"] == "success":
            job = plans[0]
            plan_attempt = positive_id(job["run_attempt"])
            # A failed-job rerun can carry forward the last successful plan job. A
            # current-attempt consumer confirms that the plan was carried forward.
            if plan_attempt > attempt or job["run_id"] != run:
                raise ValueError("compiler plan job belongs to a different run or later attempt")
            if plan_attempt < attempt and not any(
                    current["name"] == "publish / coordinate" and current["run_attempt"] == attempt
                    and current["status"] == "in_progress" for current in jobs):
                time.sleep(20)
                continue
            artifact = named_artifact(run_artifacts(run), f"module-plan-{run}")
            if artifact:
                if not re.fullmatch(r"sha256:[0-9a-f]{64}", artifact.get("digest") or ""):
                    raise ValueError("compiler plan artifact has no SHA-256 digest")
                created = datetime.fromisoformat(artifact["created_at"])
                if not datetime.fromisoformat(job["started_at"]) <= created <= datetime.fromisoformat(job["completed_at"]):
                    raise ValueError("compiler plan artifact was not produced by the effective plan job")
                if not parent_finished(run, attempt):
                    outputs(artifact_id=positive_id(artifact["id"]))
                return
        time.sleep(20)


def require_publication(kind, source):
    require_first_parent(source)
    status = backlog.publication_status(kind, source)
    if status != "published":
        raise ValueError(f"exact {kind} publication {source} is {status}")


def require_compiler_release(source, parent):
    require_first_parent(source)
    status = backlog.publication_status("compiler", source)
    if status != "published":
        if not parent:
            raise ValueError(f"exact compiler publication {source} is {status}")
        try:
            while not parent_finished(*parent):
                time.sleep(20)
        except ValueError:
            # A later attempt may have promoted the same immutable compiler
            # between the first index read and the saved attempt status read.
            if backlog.publication_status("compiler", source) != "published":
                raise
        else:
            if (status := backlog.publication_status("compiler", source)) != "published":
                raise ValueError(f"exact compiler publication {source} is {status}")
    outputs(ready="true")


def select_report(phase):
    # First drain a started source, including one whose compiler is still live.
    if phase == "backlog":
        pending = backlog.select_backlog()
        source = pending["source"] or pending["pending_source"]
        return source, pending["parent_run"] or None
    # Query the service again after the old report's verified promotion. The
    # workflow_run payload identifies the wake, which may be hours old now.
    live = backlog.active_compiler_runs()
    if live:
        run, attempt = positive_id(live[0]["id"]), positive_id(live[0]["run_attempt"])
        return parent_source(run, attempt), run
    return pin.published_source("compiler") or "", None


def observe_compiler(source, parent):
    row = backlog.matching_parent(source, positive_id(parent)) if parent is not None else None
    if row is not None and row["status"] in LIVE_RUN_STATES and row["conclusion"] is None:
        outputs(parent_run=row["id"], parent_attempt=row["run_attempt"], parent_active="true")
        return
    status = backlog.publication_status("compiler", source)
    if status != "published":
        owner = (f"{row['id']}/{row['run_attempt']} {row['conclusion'] or row['status']}"
                 if row is not None else f"{parent or 'unavailable'} (no matching source pin)")
        # This authorized first-parent source can still supply verified reports to PR caches.
        outputs(cache_source=source)
        raise ValueError(f"Report {source} pending: compiler publication {status}, compiler run {owner}. "
                         "Verified report batches remain available for the next report activation.")


def pin_report_phase(phase):
    run = os.environ["GITHUB_RUN_ID"]
    name = f"report-pin-{phase}-{run}"
    directory = Path(os.environ["RUNNER_TEMP"]) / "pin"
    directory.mkdir(exist_ok=True)
    pin_file = directory / "selection.json"
    prior = (named_artifact(run_artifacts(run), name)
             if os.environ["GITHUB_RUN_ATTEMPT"] != "1" else None)
    if prior:
        pin.gh_read("run", "download", run, "-R", os.environ["GITHUB_REPOSITORY"], "-n", name, "--dir", str(directory))
        selection = json.loads(pin_file.read_bytes())
        source, parent = selection["source"], selection["parent_run"]
    else:
        if os.environ["GITHUB_RUN_ATTEMPT"] != "1" and any(
                job["conclusion"] == "success" and job["name"] == f"{phase} / pin"
                for page in pin.api(f"actions/runs/{run}/jobs?filter=all&per_page=100", pages=True) for job in page["jobs"]):
            raise ValueError(f"successful {phase} selection has lost its source pin")
        source, parent = select_report(phase)
        pin_file.write_text(json.dumps({"source": source, "parent_run": parent}) + "\n")
    if source:
        require_first_parent(source)
        report_marker = pin.marker_source("report")
        if report_marker and (report_marker == source or
                pin.api(f"compare/{source}...{report_marker}?per_page=1")["status"] == "ahead"):
            require_publication("report", source)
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
