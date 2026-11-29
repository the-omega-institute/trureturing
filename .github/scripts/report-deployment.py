"""Reconcile one protected report publisher activation with its GitHub Deployment."""

import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import time
import zipfile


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


def download(path, *, release_asset=False):
    headers = ["-H", "Accept: application/octet-stream"] if release_asset else []
    return subprocess.check_output(["gh", "api", "--allow-escape-sequences", *headers,
                                    f"repos/{REPOSITORY}/{path}"], timeout=120)


def progress_snapshot(run, attempt):
    jobs = api(f"actions/runs/{run}/attempts/{attempt}/jobs?per_page=100", pages=True)
    active = [job["name"] for page in jobs for job in page["jobs"]
              if job["run_id"] == run and job["run_attempt"] == attempt and job["status"] in ("queued", "in_progress")]
    phase = next((p for p in ("current", "backlog") if any(n.startswith(p + " / ") for n in active)), None)
    if not phase:
        return None
    stages = {n.split(" / ")[1].split()[0] for n in active if n.startswith(phase + " / ")}
    stage = next((s for s in ("confirm", "publish", "compiler-ready", "progress", "prepare", "pin") if s in stages), phase)
    activity = f"{phase}/{stage}"
    attempt_url = f"https://github.com/{REPOSITORY}/actions/runs/{run}/attempts/{attempt}"
    name = f"report-pin-{phase}-{run}"
    artifacts = api(f"actions/runs/{run}/artifacts?name={name}&per_page=100")
    pins = [a for a in artifacts["artifacts"] if a["name"] == name and not a["expired"]
            and a["workflow_run"]["id"] == run]
    if not pins:
        return activity, attempt_url
    pin, = pins
    with zipfile.ZipFile(io.BytesIO(download(f"actions/artifacts/{pin['id']}/zip"))) as archive:
        member, = archive.infolist()
        if member.filename != "selection.json" or member.file_size > 4096:
            raise ValueError("unexpected report source pin")
        source = json.loads(archive.read(member))["source"]
    if not source:
        return activity, attempt_url
    if not re.fullmatch(r"[0-9a-f]{40}", source):
        raise ValueError("invalid report source")
    tag = f"lean-modules-{source}-report"
    refs = api("git/matching-refs/tags/" + tag)
    release_url = f"https://github.com/{REPOSITORY}/releases/tag/{tag}"
    tags = {r["ref"].removeprefix("refs/tags/") for r in refs
            if r["object"]["type"] == "commit" and r["object"]["sha"] == source
            and re.fullmatch(r"refs/tags/" + tag + r"(?:-part-[0-9]+)?", r["ref"])}
    if tag not in tags:
        return f"{activity} {source[:7]}", attempt_url
    primary = release_assets(tag)
    metadata = next((a for a in primary if a["name"] == "report-progress-v1.json" and a["state"] == "uploaded"), None)
    if not metadata:
        return f"{activity} {source[:7]}", release_url
    raw = download(f"releases/assets/{metadata['id']}", release_asset=True)
    if metadata["digest"] != "sha256:" + hashlib.sha256(raw).hexdigest():
        raise ValueError("report layout digest mismatch")
    layout = json.loads(raw)
    if layout["source"] != source or layout["schema"] != "report-progress-v1":
        raise ValueError("report layout identity mismatch")
    counts = {group["asset"]: len(group["members"]) for group in layout["groups"].values()}
    uploaded = set()
    last = ""

    def count(assets):
        nonlocal last
        for asset in assets:
            name = asset["name"]
            if (name in counts and asset["state"] == "uploaded" and asset["size"] > 0
                    and re.fullmatch(r"sha256:[0-9a-f]{64}", asset.get("digest") or "")):
                uploaded.add(name)
                last = max(last, asset["created_at"])

    count(primary)
    for physical in sorted(tags - {tag}):
        count(release_assets(physical))
    modules = sum(counts[n] for n in uploaded)
    text = (f"{activity} {source[:7]} | {len(uploaded)}/{len(counts)} early groups | "
            f"{modules}/{sum(counts.values())} modules | last upload {last or 'none'}")
    return text, release_url


def release_assets(tag):
    release = api("releases/tags/" + tag)
    if release["draft"] or release["tag_name"] != tag:
        raise ValueError("unexpected report release")
    return release["assets"]


def active_attempts():
    path = "actions/workflows/report-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100"
    for page in api(path, pages=True):
        for row in page["workflow_runs"]:
            if authorized(row, row["id"], row["run_attempt"]):
                yield row["id"], row["run_attempt"]


def reconcile(run, attempt, *, sample=False):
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
    snapshot = None
    if sample and row["status"] == "in_progress":
        try:
            snapshot = progress_snapshot(run, attempt)
        except (subprocess.SubprocessError, OSError, ValueError, KeyError, zipfile.BadZipFile) as error:
            print(f"Report progress snapshot unavailable: {error}", flush=True)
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
    url = f"https://github.com/{REPOSITORY}/actions/runs/{run}/attempts/{attempt}"
    environment_url = url
    changed = prior != state
    if state == "in_progress" and snapshot:
        description, environment_url = snapshot
        changed = changed or (latest[0].get("description"), latest[0].get("environment_url")) != snapshot
    if changed and (prior not in TERMINAL or (prior == "inactive" and row["status"] == "completed")):
        api(statuses, body=dict(state=state, description=description, log_url=url,
                                environment_url=environment_url, auto_inactive=False))
    return deployment["id"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=int)
    parser.add_argument("--attempt", type=int)
    parser.add_argument("--active", action="store_true", help="sample running protected publishers")
    args = parser.parse_args()
    if args.active:
        for run, attempt in active_attempts():
            print(f"Report publisher {run}/{attempt}, deployment {reconcile(run, attempt, sample=True)}")
    elif args.run and args.attempt:
        print(f"Report publisher {args.run}/{args.attempt}, deployment {reconcile(args.run, args.attempt)}")
    else:
        parser.error("provide --active or --run and --attempt")
