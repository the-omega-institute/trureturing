"""Pin a protected dev commit for this publication and its retries."""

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


COMPILER_WORKFLOW = "cache-release-publish.yml"
SHA = re.compile(r"[0-9a-f]{40}")
LIVE_RUN_STATES = {"in_progress", "waiting", "pending", "queued", "requested"}


def gh_read(*args):
    """Retry idempotent reads within one hourly reset window."""
    deadline = time.monotonic() + 65 * 60
    for attempt in range(4):
        result = subprocess.run(["gh", *args], capture_output=True, timeout=120)
        body = result.stdout
        headers = {}
        status = None
        if body.startswith(b"HTTP/"):
            raw, body = re.split(rb"\r?\n\r?\n", body, maxsplit=1)
            lines = raw.decode("latin-1").splitlines()
            status = lines[0].split()[1]
            for line in lines[1:]:
                name, _, value = line.partition(":")
                headers[name.lower()] = value.strip()
        if not result.returncode:
            return body, headers
        message = result.stderr.decode(errors="replace").strip()
        if status is None:
            match = re.search(r"HTTP (\d{3})", message)
            status = match[1] if match else None
        limited = status == "429" or (status == "403" and (
            "rate limit" in message.lower() or "retry-after" in headers or headers.get("x-ratelimit-remaining") == "0"))
        if not limited or attempt == 3:
            raise RuntimeError(message)
        # gh's download commands omit response headers. The rate-limit endpoint
        # exposes the same core quota and is exempt from the primary limit.
        if args[0] != "api" and "api rate limit exceeded" in message.lower():
            quota = subprocess.run(["gh", "api", "rate_limit", "--jq",
                                    ".resources.core | select(.remaining == 0) | .reset"],
                                   capture_output=True, timeout=30)
            reset = quota.stdout.decode(errors="replace").strip()
            if quota.returncode == 0 and reset.isdigit():
                headers.update({"x-ratelimit-remaining": "0", "x-ratelimit-reset": reset})
        delay = 60 * 2 ** attempt
        if headers.get("retry-after", "").isdigit():
            delay = max(1, int(headers["retry-after"]))
        if headers.get("x-ratelimit-remaining") == "0" and headers.get("x-ratelimit-reset", "").isdigit():
            delay = max(delay, int(headers["x-ratelimit-reset"]) - int(time.time()) + 1)
        if time.monotonic() + delay > deadline:
            raise RuntimeError(f"GitHub rate limit exceeds the pin retry budget: {message}")
        print(f"GitHub rate limit on {args[0]} read, retry in {delay}s", file=sys.stderr, flush=True)
        time.sleep(delay)


def api(endpoint, *, pages=False):
    path = "repos/" + os.environ["GITHUB_REPOSITORY"] + "/" + endpoint
    results = []
    page = 1
    while True:
        target = path if page == 1 else f"{path}&page={page}"
        body, headers = gh_read("api", "--include", target)
        value = json.loads(body)
        if not pages:
            return value
        results.append(value)
        if 'rel="next"' not in headers.get("link", ""):
            return results
        page += 1


def protected_tip(name):
    branch = api("branches/" + name)
    if not branch["protected"]:
        raise ValueError(f"{name} must be protected")
    return branch["commit"]["sha"]


def marker_source(kind):
    marker = "lean-modules-published" + ("-report" if kind == "report" else "")
    refs = api("git/matching-refs/heads/" + marker)
    matching = [row["object"]["sha"] for row in refs if row["ref"] == "refs/heads/" + marker]
    if not matching:
        return None
    source, = matching
    if not isinstance(source, str) or not re.fullmatch(r"[0-9a-f]{40}", source):
        raise ValueError("source_commit must be a lowercase 40-hex string")
    return source


def require_first_parent(source):
    if not isinstance(source, str) or not SHA.fullmatch(source):
        raise ValueError("source_commit must be a lowercase 40-hex string")
    tip = protected_tip("dev")
    if source != tip:
        comparison = api(f"compare/{source}...{tip}?per_page=1")
        ahead = comparison["ahead_by"]
        error = "source_commit must be on the first-parent history of protected dev"
        if comparison["merge_base_commit"]["sha"] != source or type(ahead) is not int or ahead < 1:
            raise ValueError(error)

        # All commits ahead of source bound the length of a first-parent walk to it.
        url = f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}.git"
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as history:
            subprocess.run(["git", "init", "--bare", "--quiet", history], check=True)
            subprocess.run([
                "git", "-C", history, "fetch", "--no-tags", "--filter=tree:0", f"--depth={ahead + 1}", url, tip,
            ], check=True)
            first_parents = subprocess.check_output([
                "git", "-C", history, "rev-list", "--first-parent", tip,
            ], text=True).splitlines()
        if source not in first_parents:
            raise ValueError(error)


def compiler_index(source):
    version = "lean-modules-" + source
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
        gh_read("release", "download", version, "--repo", os.environ["GITHUB_REPOSITORY"],
                "--pattern", "index.json", "--dir", directory, "--clobber")
        index = json.loads((Path(directory) / "index.json").read_bytes())
    if (index.get("schema") != "lean-module-shards-v1" or index.get("source") != source
            or index.get("version") != version):
        raise ValueError("compiler marker and index differ")
    if index.get("kind") == "compiler":
        return True
    if "kind" in index:
        raise ValueError("expected a published compiler index")
    return False


def published_source(kind):
    source = marker_source(kind)
    if source is None:
        return None
    require_first_parent(source)
    if kind == "compiler":
        # The existing compiler marker can still address a combined-format release at rollout.
        if not compiler_index(source):
            return None
    return source


def outputs(**values):
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        for name, value in values.items():
            print(f"{name}={value}", file=output)


def positive_id(value):
    if type(value) is not int or value < 1:
        raise ValueError("expected a positive GitHub ID or attempt number")
    return value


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


def parent_finished(run, attempt):
    parent = api(f"actions/runs/{run}")
    if parent.get("id") != run or not compiler_origin(parent) or parent.get("run_attempt") != attempt:
        raise ValueError(f"compiler parent {run}/{attempt} changed identity or attempt")
    if parent["status"] == "completed" and parent["conclusion"] == "success":
        return True
    if parent["status"] not in LIVE_RUN_STATES or parent["conclusion"] is not None:
        raise ValueError(f"compiler parent {run}/{attempt} ended with {parent['conclusion'] or parent['status']}")
    return False


def run_artifacts(run):
    return [item for page in api(f"actions/runs/{run}/artifacts?per_page=100", pages=True)
            for item in page["artifacts"]]


def named_artifact(artifacts, name):
    matching = [item for item in artifacts if item["name"] == name]
    if len(matching) > 1 or any(item["expired"] for item in matching):
        raise ValueError(f"expected a single unexpired artifact named {name}")
    return matching[0] if matching else None


def parent_source(run, attempt):
    backlog = backlog_module()
    while True:
        source = backlog.recorded_parent_source(run)
        if source:
            # The pin belongs to the run across attempts. recover_compiler
            # rechecks the source and selects the current attempt before work.
            return source
        if parent_finished(run, attempt):
            raise ValueError(f"successful compiler parent {run}/{attempt} has no source pin")
        time.sleep(20)


def wait_compiler_plan(run, attempt):
    while not parent_finished(run, attempt):
        jobs = [job for page in api(f"actions/runs/{run}/jobs?filter=latest&per_page=100", pages=True)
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


def backlog_module():
    # Read helpers from the protected workflow checkout, including for historical sources.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
    import report_backlog
    return report_backlog


def require_publication(kind, source):
    require_first_parent(source)
    status = backlog_module().publication_status(kind, source)
    if status != "published":
        raise ValueError(f"exact {kind} publication {source} is {status}")


def require_compiler_release(source, parent):
    if parent:
        while not parent_finished(*parent):
            time.sleep(20)
    require_publication("compiler", source)
    outputs(ready="true")


def select_report(phase, backlog):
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
    return published_source("compiler") or "", None


def recover_compiler(source, run, backlog):
    def current():
        row = api(f"actions/runs/{run}")
        if row.get("id") != run or not compiler_origin(row):
            raise ValueError(f"invalid protected compiler parent {run}")
        positive_id(row["run_attempt"])
        return row

    if backlog.recorded_parent_source(run) != source:
        raise ValueError(f"compiler run {run} did not pin {source}")
    row = current()
    if row["status"] == "completed" and row["conclusion"] in ("failure", "cancelled", "timed_out"):
        # A manually dispatched compiler requires its designated human actor
        # on rerun too. Push/scheduled publishers can recover autonomously.
        if row["event"] == "workflow_dispatch":
            raise ValueError(f"compiler {run}/{row['run_attempt']} needs a rerun by its dispatch owner")
        repo = os.environ["GITHUB_REPOSITORY"]
        if (os.environ["GITHUB_REF"] != "refs/heads/dev" or os.environ["GITHUB_REF_PROTECTED"] != "true"
                or os.environ["GITHUB_WORKFLOW_REF"] != repo + "/.github/workflows/report-release-publish.yml@refs/heads/dev"):
            raise ValueError("compiler reruns require the protected report publisher")
        previous = row["run_attempt"]
        # Write once. An ambiguous response is reconciled from the run before retrying on a later wake.
        restart = subprocess.run(["gh", "api", "--method", "POST",
                                  f"repos/{repo}/actions/runs/{run}/rerun-failed-jobs"], timeout=120)
        deadline = time.monotonic() + 120
        while True:
            row = current()
            if row["run_attempt"] > previous:
                break
            if time.monotonic() >= deadline:
                restart.check_returncode()
                raise ValueError(f"compiler {run}/{previous} has no new attempt after rerun")
            time.sleep(5)
    finished = parent_finished(run, row["run_attempt"])
    if finished:
        require_publication("compiler", source)
    return row["run_attempt"], not finished


def pin_report_phase(phase):
    run = os.environ["GITHUB_RUN_ID"]
    name = f"report-pin-{phase}-{run}"
    directory = Path(os.environ["RUNNER_TEMP"]) / "pin"
    directory.mkdir(exist_ok=True)
    pin_file = directory / "selection.json"
    prior = (named_artifact(run_artifacts(run), name)
             if os.environ["GITHUB_RUN_ATTEMPT"] != "1" else None)
    backlog = backlog_module()
    if prior:
        gh_read("run", "download", run, "-R", os.environ["GITHUB_REPOSITORY"], "-n", name, "--dir", str(directory))
        selection = json.loads(pin_file.read_bytes())
        source, parent = selection["source"], selection["parent_run"]
    else:
        if os.environ["GITHUB_RUN_ATTEMPT"] != "1" and any(
                job["conclusion"] == "success" and job["name"] == f"{phase} / pin"
                for page in api(f"actions/runs/{run}/jobs?filter=all&per_page=100", pages=True) for job in page["jobs"]):
            raise ValueError(f"successful {phase} selection has lost its source pin")
        source, parent = select_report(phase, backlog)
        pin_file.write_text(json.dumps({"source": source, "parent_run": parent}) + "\n")
    if source:
        require_first_parent(source)
        report_marker = marker_source("report")
        if report_marker and (report_marker == source or
                api(f"compare/{source}...{report_marker}?per_page=1")["status"] == "ahead"):
            require_publication("report", source)
            outputs(already_published="true")
        elif parent is not None:
            attempt, active = recover_compiler(source, positive_id(parent), backlog)
            outputs(parent_run=parent, parent_attempt=attempt, parent_active=str(active).lower())
        elif backlog.publication_status("compiler", source) != "published":
            raise ValueError(f"unfinished report {source} lacks a published compiler and recoverable parent")
    outputs(source=source, upload=str(prior is None).lower())


def pin(*, published=None, skip_published=None):
    run = os.environ["GITHUB_RUN_ID"]
    name = "generation-pin-" + run
    directory = Path(os.environ["RUNNER_TEMP"]) / "pin"
    directory.mkdir(exist_ok=True)
    file = directory / "source"
    retry = os.environ["GITHUB_RUN_ATTEMPT"] != "1"
    artifacts = run_artifacts(run) if retry else []
    prior = named_artifact(artifacts, name)
    tip = None if published else protected_tip("dev")
    if prior:
        gh_read("run", "download", run, "-R", os.environ["GITHUB_REPOSITORY"], "-n", name, "--dir", str(directory))
        source = file.read_text().strip()
    else:
        if retry:
            if artifacts or any(job["name"] == "pin" and job["conclusion"] == "success"
                                for page in api(f"actions/runs/{run}/jobs?filter=all&per_page=100", pages=True)
                                for job in page["jobs"]):
                raise ValueError("successful earlier work has lost its source pin")
        source = published_source(published) if published else tip
        if source is None:
            outputs(source="", upload="false")
            return
    if not SHA.fullmatch(source):
        raise ValueError("invalid pinned commit")
    if tip is not None and source != tip:
        ancestor = api(f"compare/{source}...{tip}?per_page=1")["merge_base_commit"]["sha"]
        if ancestor != source:
            raise ValueError("pinned source is outside protected dev history")
    marker = marker_source(skip_published) if skip_published else None
    status = None
    if marker and marker != source:
        status = api(f"compare/{marker}...{source}?per_page=1")["status"]
        if status not in ("ahead", "behind"):
            raise ValueError(f"{skip_published} marker and pinned source have incompatible histories: {status}")
    file.write_text(source + "\n")
    outputs(source=source, upload=str(prior is None).lower())
    if marker == source:
        outputs(already_published="true")
    elif status == "behind":
        outputs(superseded="true")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--published", choices=("compiler", "report"), help="pin the upstream publication")
    parser.add_argument("--skip-published", choices=("compiler", "report"), help="reuse the current publication")
    modes = parser.add_mutually_exclusive_group()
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
    else:
        pin(published=args.published, skip_published=args.skip_published)
