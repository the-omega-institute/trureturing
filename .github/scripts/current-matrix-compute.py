"""Charge the union of current report workers' compute steps to their plan's remaining time."""

import argparse
from datetime import datetime
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/scripts/workflow"))
import ci_compute


JUDGE = "Build the batch judge"
CHECK = "Check the Lean batch"


def timestamp(value):
    instant = datetime.fromisoformat(value)
    if instant.tzinfo is None:
        raise ValueError("GitHub step timestamp has no time zone")
    return instant.timestamp()


def charged_steps(job, now, *, require_success):
    if require_success and (job["status"], job["conclusion"]) != ("completed", "success"):
        raise ValueError(f"batch did not succeed: {job['name']}")
    seen = set()
    intervals = []
    for step in job["steps"]:
        name = step["name"]
        if name not in (JUDGE, CHECK):
            continue
        if name in seen:
            raise ValueError(f"duplicate compute step: {name}")
        seen.add(name)
        status = step["status"]
        if status == "completed":
            conclusion = step["conclusion"]
            if conclusion == "skipped" and (name == JUDGE or not require_success):
                continue
            if not conclusion or (require_success and conclusion != "success"):
                raise ValueError(f"unsuccessful compute step: {name}")
            # The API truncates both timestamps to whole seconds. Include the last second.
            start, end = timestamp(step["started_at"]), timestamp(step["completed_at"])
            if end < start:
                raise ValueError(f"reversed compute interval: {name}")
            intervals.append((start, end + 1))
        elif not require_success and status == "in_progress":
            start = timestamp(step["started_at"])
            if start > now:
                raise ValueError(f"compute start is in the future: {name}")
            intervals.append((start, now))
        elif require_success or status not in ("queued", "pending", "waiting", "requested"):
            raise ValueError(f"unexpected compute step {name}: {status}")
    if require_success and seen != {JUDGE, CHECK}:
        raise ValueError(f"missing compute step in {job['name']}")
    return intervals


def allowance(jobs, plan_id, count, remaining, now, *, final=False):
    remaining = ci_compute.current_remainder(remaining)
    if plan_id < 1 or not 1 <= count <= 256:
        raise ValueError("invalid plan ID or matrix size")
    prefix = f"Current reports {plan_id} batch "
    batches = {}
    for job in jobs:
        if not job["name"].startswith(prefix):
            continue
        suffix = job["name"][len(prefix):]
        if not re.fullmatch(r"0|[1-9][0-9]*", suffix) or int(suffix) >= count:
            raise ValueError(f"unexpected batch index: {suffix}")
        attempts = batches.setdefault(int(suffix), {})
        attempt = job["run_attempt"]
        if type(attempt) is not int or attempt < 1 or attempt in attempts:
            raise ValueError(f"invalid or duplicate job attempt: {job['name']}")
        attempts[attempt] = job
    if final and len(batches) != count:
        raise ValueError("missing report batch")
    billed = []
    for attempts in batches.values():
        latest = max(attempts)
        for number, job in attempts.items():
            billed.extend(charged_steps(job, now, require_success=final and number == latest))
    # Count each wall-clock second once, across batches, steps and attempts.
    previous_end = 0
    for start, end in sorted(billed):
        remaining -= max(0, end - max(previous_end, start))
        previous_end = max(previous_end, end)
    return max(0, remaining)


def github_jobs():
    repo = os.environ["GITHUB_REPOSITORY"]
    run = os.environ["GITHUB_RUN_ID"]
    attempt = os.environ["GITHUB_RUN_ATTEMPT"]
    if (not re.fullmatch(r"[\w.-]+/[\w.-]+", repo, re.ASCII)
            or not all(re.fullmatch(r"[1-9][0-9]*", n) for n in (run, attempt))):
        raise ValueError("invalid GitHub run identity")
    # The latest filter drops failed work on retries. All attempts also include
    # the original successes when GitHub reruns only failed jobs.
    endpoint = f"repos/{repo}/actions/runs/{run}/jobs?filter=all&per_page=100"
    pages = json.loads(subprocess.check_output(["gh", "api", "--paginate", "--slurp", endpoint]))
    jobs = [job for page in pages for job in page["jobs"]]
    if not pages or any(page["total_count"] != len(jobs) for page in pages):
        raise ValueError("incomplete GitHub jobs response")
    if any(job["run_id"] != int(run) or not 1 <= job["run_attempt"] <= int(attempt) for job in jobs):
        raise ValueError("job belongs to a different run or attempt")
    return jobs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="operation", required=True)
    for name in ("run", "resume"):
        command = commands.add_parser(name)
        command.add_argument("--remaining", required=True, type=ci_compute.current_remainder)
        command.add_argument("--plan-id", required=True, type=int)
        command.add_argument("--count", required=True, type=int)
        if name == "run":
            command.add_argument("argv", nargs=argparse.REMAINDER)
        else:
            command.add_argument("--budget-file", required=True, type=Path)
    args = parser.parse_args()
    final = args.operation == "resume"
    left = allowance(github_jobs(), args.plan_id, args.count, args.remaining, time.time(), final=final)
    print(f"CURRENT_REPORT_COMPUTE remaining_seconds={left:.3f}", file=sys.stderr, flush=True)
    if final:
        ci_compute.resume_current(args.budget_file, left)
        return 0 if left > 0 else 124
    argv = args.argv[1:] if args.argv[:1] == ["--"] else args.argv
    if not argv:
        raise ValueError("missing batch compute command")
    # Use the same timeout, nested-command and exit-status rules as serial current.
    # A child only needs the local allowance file. The GitHub credentials belong to the API query.
    for key in ("GH_TOKEN", "GITHUB_TOKEN", ci_compute.ACTIVE):
        os.environ.pop(key, None)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "compute-seconds"
        ci_compute.resume_current(path, left)
        os.environ[ci_compute.BUDGET] = str(path)
        return ci_compute.run(argv)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        print(f"CURRENT_REPORT_COMPUTE_ERROR {error}", file=sys.stderr)
        raise SystemExit(2)
