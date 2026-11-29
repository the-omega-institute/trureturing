"""Reconcile one protected report publisher activation with its GitHub Deployment."""

import argparse
import json
import os
import re
import subprocess
import time


REPOSITORY = "the-omega-institute/trureturing"
WORKFLOW = ".github/workflows/report-release-publish.yml"
NAME = "Report Release Publish"
ENVIRONMENT = "report-release"
TASK = "lean-report-publish"
TERMINAL = {"success", "failure", "error", "inactive"}


def api(path, *, body=None, pages=False):
    command = ["gh", "api", f"repos/{REPOSITORY}/{path}"]
    if body is not None:
        command += ["--method", "POST", "--input", "-"]
    if pages:
        command += ["--paginate", "--slurp"]
    raw = subprocess.check_output(command, input=json.dumps(body) if body is not None else None,
                                  text=True, timeout=120)
    return json.loads(raw)


def authorized(row, run, attempt):
    return (row.get("name") == NAME and row.get("path") == WORKFLOW and row.get("head_branch") == "dev"
            and row.get("id") == run and row.get("run_attempt") == attempt
            and all((row.get(key) or {}).get("full_name") == REPOSITORY for key in ("repository", "head_repository"))
            and (row.get("event") in ("workflow_run", "schedule")
                 or (row.get("event") == "workflow_dispatch"
                     and all((row.get(key) or {}).get("login") == "loning" for key in ("actor", "triggering_actor")))))


def activation(run, attempt, row):
    path = f"actions/runs/{run}/attempts/{attempt}"
    while True:
        if not authorized(row, run, attempt) or row.get("conclusion") == "skipped":
            return None
        if row["status"] not in ("in_progress", "completed"):
            return None
        jobs = api(path + "/jobs?per_page=100", pages=True)
        # A scheduled job in the guarded publisher proves that it acquired its
        # slot. A run cancelled while waiting may have no jobs or only skipped ones.
        for page in jobs:
            for job in page["jobs"]:
                if (job["run_id"] != run or job["run_attempt"] != attempt
                        or job.get("conclusion") == "skipped"):
                    continue
                # Only an admitted reusable workflow expands to named child
                # jobs. This lets the observer start while the pin is queued.
                admitted = job["name"].startswith(("backlog / ", "current / "))
                if (admitted and job["status"] in ("queued", "in_progress")) or job.get("runner_id"):
                    return row
        if row["status"] == "completed":
            return None
        time.sleep(5)
        row = api(path)


def reconcile(run, attempt):
    if os.environ.get("GITHUB_REPOSITORY") != REPOSITORY or run < 1 or attempt < 1:
        raise ValueError("invalid repository or publisher attempt")
    branch = api("branches/dev")
    if branch.get("name") != "dev" or branch.get("protected") is not True:
        raise ValueError("report deployments require protected dev")
    path = f"actions/runs/{run}/attempts/{attempt}"
    row = api(path)
    if not authorized(row, run, attempt):
        return None
    sha = row["head_sha"]
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise ValueError("invalid activation revision")
    payload = {"workflow_run_id": run, "run_attempt": attempt}
    rows = api(f"deployments?environment={ENVIRONMENT}&task={TASK}&sha={sha}&per_page=100", pages=True)
    matches = [d for page in rows for d in page if d["payload"] == payload]
    if matches:
        deployment, = matches
    else:
        if activation(run, attempt, row) is None:
            return None
        deployment = api("deployments", body=dict(ref=sha, task=TASK, environment=ENVIRONMENT,
                                                   description=NAME, auto_merge=False, required_contexts=[],
                                                   payload=payload, production_environment=False,
                                                   transient_environment=True))
    if (deployment["sha"] != sha or deployment["task"] != TASK or deployment["environment"] != ENVIRONMENT
            or deployment["payload"] != payload or type(deployment["id"]) is not int):
        raise ValueError("unexpected report deployment identity")
    statuses = f"deployments/{deployment['id']}/statuses"
    latest = api(statuses + "?per_page=1")
    # Sample the authoritative attempt after registration. Delivery order can
    # differ from the order in which the publisher changed state.
    row = api(path)
    if not authorized(row, run, attempt) or row["head_sha"] != sha:
        raise ValueError("publisher attempt changed identity")
    if row["status"] == "completed":
        conclusion = row["conclusion"]
        if not conclusion:
            raise ValueError("completed publisher has no conclusion")
        state = {"success": "success", "failure": "failure", "cancelled": "inactive",
                 "skipped": "inactive"}.get(conclusion, "error")
        description = f"{NAME} finished ({conclusion})"
    else:
        state, description = "in_progress", f"{NAME} in progress"
    prior = latest[0]["state"] if latest else None
    # A successful native deployment can mark an older activation inactive.
    # The publisher attempt owns its final outcome.
    if prior != state and (prior not in TERMINAL or (prior == "inactive" and row["status"] == "completed")):
        url = f"https://github.com/{REPOSITORY}/actions/runs/{run}/attempts/{attempt}"
        api(statuses, body=dict(state=state, description=description, log_url=url,
                                environment_url=url, auto_inactive=False))
    return deployment["id"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", required=True, type=int)
    parser.add_argument("--attempt", required=True, type=int)
    args = parser.parse_args()
    print(f"Report publisher {args.run}/{args.attempt}, deployment {reconcile(args.run, args.attempt)}")
