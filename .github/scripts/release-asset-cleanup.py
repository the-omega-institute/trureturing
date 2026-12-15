"""Release interrupted GitHub Actions uploads so the publisher can retry the same name."""

import argparse
from collections import Counter
from datetime import UTC, datetime, timedelta
from functools import cache
import json
import os
import re
import subprocess
import time


GRACE = timedelta(hours=1)
FINALIZATION_SECONDS = 120
INVENTORY_ATTEMPTS = 3
RELEASES = """
query($owner:String!, $repo:String!, $endCursor:String) {
  repository(owner:$owner, name:$repo) {
    releases(first:100, after:$endCursor, orderBy:{field:CREATED_AT,direction:ASC}) {
      nodes { databaseId updatedAt }
      pageInfo { hasNextPage endCursor }
    }
  }
}
"""


def gh(*arguments, missing_ok=False):
    result = subprocess.run(["gh", "api", *arguments], capture_output=True, text=True, timeout=180)
    if missing_ok and result.returncode and re.search(r"\(HTTP 404\)\s*$", result.stderr):
        return None
    if result.returncode:
        raise RuntimeError(result.stderr.strip() or f"gh api exited with {result.returncode}")
    return json.loads(result.stdout) if result.stdout.strip() else None


def release_ids(repo, now):
    owner, name = repo.split("/")
    pages = gh("graphql", "-f", "query=" + RELEASES, "-f", "owner=" + owner, "-f", "repo=" + name,
               "--paginate", "--slurp")
    for page in pages:
        for row in page["data"]["repository"]["releases"]["nodes"]:
            # Some uploads to old releases don't update the parent. Revisit one
            # partition of the entire release history each hour as well.
            if (datetime.fromisoformat(row["updatedAt"]) >= now - timedelta(days=1)
                    or row["databaseId"] % 24 == now.hour):
                yield row["databaseId"]


def stale(asset, cutoff):
    if (asset.get("state") != "starter" or asset.get("digest", "unknown") not in (None, "")
            or (asset.get("uploader") or {}).get("login") != "github-actions[bot]"):
        return False
    created = datetime.fromisoformat(asset["created_at"])
    updated = datetime.fromisoformat(asset["updated_at"])
    return (created <= updated <= cutoff and type(asset["id"]) is int and asset["id"] > 0
            and type(asset["size"]) is int and asset["size"] >= 0 and bool(asset["name"]))


def active_runs(repo):
    path = f"repos/{repo}/actions/runs?status=in_progress&per_page=100"
    for attempt in range(INVENTORY_ATTEMPTS):
        pages = gh(path, "--paginate", "--slurp")
        runs = {run["id"]: run for page in pages for run in page["workflow_runs"]}
        if pages and max(page["total_count"] for page in pages) <= len(runs):
            return runs.values()
        if attempt + 1 < INVENTORY_ATTEMPTS:
            time.sleep(2 ** attempt)
    raise RuntimeError("Incomplete inventory of active Actions runs")


def possible_uploader(repo):
    # GitHub identifies the uploader as the Actions bot without naming a job.
    # A long-running coordinator can outlive its upload worker by several hours.
    @cache
    def running_jobs(run_id, attempt):
        path = f"repos/{repo}/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100"
        pages = gh(path, "--paginate", "--slurp")
        jobs = {j["id"]: j for page in pages for j in page["jobs"]}
        if not pages or max(p["total_count"] for p in pages) > len(jobs):
            raise RuntimeError("Incomplete inventory of publisher jobs")
        return [datetime.fromisoformat(job["started_at"]) for job in jobs.values()
                if job["status"] == "in_progress"]

    @cache
    def runs():
        return active_runs(repo)

    def active_at(created):
        for run in runs():
            if datetime.fromisoformat(run["run_started_at"]) <= created:
                if any(start <= created for start in running_jobs(run["id"], run["run_attempt"])):
                    return True
        return False

    return active_at


def same_reservation(first, current, cutoff):
    return (current is not None and stale(current, cutoff)
            and all(first[k] == current[k] for k in ("id", "name", "size", "created_at", "updated_at"))
            and first["uploader"]["id"] == current["uploader"]["id"])


def reservations(repo, release_id, cutoff, is_active):
    path = f"repos/{repo}/releases/{release_id}/assets?per_page=100"
    pages = gh(path, "--paginate", "--slurp", missing_ok=True)
    if pages is None:
        return
    rows = [asset for page in pages for asset in page]
    names = Counter(asset["name"] for asset in rows)
    for row in rows:
        if stale(row, cutoff) and names[row["name"]] == 1 and not is_active(datetime.fromisoformat(row["created_at"])):
            yield release_id, row


def reconcile(repo, ids, cutoff, is_active, apply):
    pending = [pair for release_id in ids for pair in reservations(repo, release_id, cutoff, is_active)]
    if pending and apply:
        # A worker may have just disconnected. Allow its outstanding request to
        # finish before rereading the asset, even if its metadata already looks old.
        time.sleep(FINALIZATION_SECONDS)
    root = f"repos/{repo}/releases"
    count = 0
    for release_id, row in pending:
        release = gh(f"{root}/{release_id}", missing_ok=True)
        if release is None or release["id"] != release_id or release.get("immutable") is not False:
            continue
        asset_path = f"{root}/assets/{row['id']}"
        current = gh(asset_path, missing_ok=True)
        if not same_reservation(row, current, cutoff):
            continue
        details = dict(release=release_id, tag=release["tag_name"], asset=row["id"],
                       name=row["name"], size=row["size"], updated=row["updated_at"])
        if apply:
            gh(asset_path, "--method", "DELETE", missing_ok=True)
            if gh(asset_path, missing_ok=True) is not None:
                raise RuntimeError(f"Asset {row['id']} still exists after DELETE")
        print(json.dumps(dict(result="cleared" if apply else "would_clear", **details)), flush=True)
        count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY"),
                        required="GITHUB_REPOSITORY" not in os.environ)
    parser.add_argument("--release-id", type=int, help="Inspect one release instead of the hourly selection")
    parser.add_argument("--apply", action="store_true", help="Delete confirmed stale reservations by asset ID")
    args = parser.parse_args()
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", args.repo) or (args.release_id is not None and args.release_id <= 0):
        parser.error("Expected owner/repository and a positive release ID")
    now = datetime.now(UTC)
    ids = [args.release_id] if args.release_id else list(dict.fromkeys(release_ids(args.repo, now)))
    eligible = reconcile(args.repo, ids, now - GRACE, possible_uploader(args.repo), args.apply)
    print(json.dumps(dict(releases=len(ids), reservations=eligible, apply=args.apply)))


if __name__ == "__main__":
    main()
