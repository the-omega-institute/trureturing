"""Reconcile one protected report publisher activation with its GitHub Deployment."""

import argparse
import hashlib
import io
import json
from http.client import HTTPException
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time
from urllib.request import Request, urlopen
import zlib
import zipfile


from report_progress_stats import artifact_stats
from report_coordinator import retry_observation


REPOSITORY = "the-omega-institute/trureturing"
WORKFLOW = ".github/workflows/report-release-publish.yml"
NAME = "Report Release Publish"
ENVIRONMENT = "report-release"
TASK = "lean-report-publish"
TERMINAL = {"success", "failure", "error", "inactive"}
CACHE_PREFIX = "lean-report-facet-v1-"
CACHE_VERSION = hashlib.sha256(b"lean-report-facet-v1/raw-singleton-tar.gz").hexdigest()
CACHE_ADDRESS = re.compile(CACHE_PREFIX + r"([0-9a-f]{64})-[0-9a-f]{64}-[1-9][0-9]*-[0-9a-f]{40}")


def api(path, *, body=None, pages=False):
    command = ["gh", "api", f"repos/{REPOSITORY}/{path}"]
    if body is not None:
        command += ["--method", "POST", "--input", "-"]
    if pages:
        command += ["--paginate", "--slurp"]
    result = subprocess.run(command, input=json.dumps(body) if body is not None else None,
                            text=True, capture_output=True, timeout=120)
    if result.stderr:
        print(result.stderr, file=sys.stderr, end="")
    result.check_returncode()
    return json.loads(result.stdout)


def authorized(row, run, attempt):
    return (row.get("name") == NAME and row.get("path") == WORKFLOW and row.get("head_branch") == "dev"
            and row.get("id") == run and row.get("run_attempt") == attempt
            and all((row.get(key) or {}).get("full_name") == REPOSITORY for key in ("repository", "head_repository"))
            and (row.get("event") in ("workflow_run", "schedule")
                 or (row.get("event") == "workflow_dispatch"
                     and all((row.get(key) or {}).get("login") == "loning" for key in ("actor", "triggering_actor")))))


def attempt_jobs(run, attempt):
    path = f"actions/runs/{run}"
    try:
        pages = api(f"{path}/attempts/{attempt}/jobs?per_page=100", pages=True)
    except subprocess.CalledProcessError as error:
        if not re.search(r"\(HTTP (500|502|503|504)\)\s*$", error.stderr or ""):
            raise
        # The run-level listing can still serve smaller pages during a gateway failure.
        # Include earlier attempts so delayed completion events can find their own jobs.
        pages = api(f"{path}/jobs?filter=all&per_page=20", pages=True)
    return [job for page in pages for job in page["jobs"]
            if job["run_id"] == run and job["run_attempt"] == attempt]


def activation(run, attempt, row):
    path = f"actions/runs/{run}/attempts/{attempt}"
    while True:
        if not authorized(row, run, attempt) or row.get("conclusion") == "skipped":
            return None
        if row["status"] not in ("in_progress", "completed"):
            return None
        # A scheduled job in the guarded publisher proves that it acquired its
        # slot. A run cancelled while waiting may have no jobs or only skipped ones.
        for job in attempt_jobs(run, attempt):
            if job.get("conclusion") == "skipped":
                continue
            # Only an admitted reusable workflow expands to named child jobs.
            admitted = job["name"].removeprefix("writer / ").startswith(("backlog / ", "current / "))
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
    jobs = [dict(job, name=job["name"].removeprefix("writer / ")) for job in attempt_jobs(run, attempt)]
    active = [job["name"] for job in jobs if job["status"] in ("queued", "in_progress")]
    phase = next((p for p in ("current", "backlog") if any(n.startswith(p + " / ") for n in active)), None)
    if not phase:
        return None
    stages = {n.split(" / ")[1].split()[0] for n in active if n.startswith(phase + " / ")}
    priority = ("confirm", "publish", "compiler-ready", "coordinate", "progress", "prepare", "pin",
                "backfill-final-units", "cache-published-reports")
    stage = next((s for s in priority if s in stages), phase)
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
    legacy = read_layout(primary, "report-progress-v1.json", source)
    owners = read_layout(primary, "report-compiler-owners-v1.json", source)
    if not legacy and not owners:
        return f"{activity} {source[:7]}", release_url
    assets = list(primary)
    for physical in sorted(tags - {tag}):
        assets.extend(release_assets(physical))
    rows = {a["name"]: a for a in sorted(assets, key=lambda a: a.get("created_at", ""))
            if a["state"] == "uploaded" and a.get("size", 0) > 0
            and re.fullmatch(r"sha256:[0-9a-f]{64}", a.get("digest") or "")}
    old = {g["asset"]: g["members"] for g in (legacy or {}).get("groups", {}).values()}
    uploaded = old.keys() & rows.keys()
    seen = {n for a in uploaded for n in old[a]}
    last = max((rows[n]["created_at"] for n in uploaded), default="")
    text = f"{activity} {source[:7]} | "
    if owners:
        if owners.get("layout_kind") != "compiler-owners":
            raise ValueError("unexpected physical report layout")
        groups = owners["groups"]
        keys = {n: key for g in groups.values() for n, key in g["members"].items()}
        seen = {n for a in uploaded for n, key in old[a].items() if keys.get(n) == key}
        namespaces = set(groups)
        for name in keys:
            while name:
                namespaces.add(name)
                name = name.rpartition(".")[0]
        prefix = owners["mathlib_version"] + "-"
        physical = [r for n, r in rows.items() if n.startswith(prefix) and n.endswith(".tar.gz-report")
                    and n[len(prefix):-len(".tar.gz-report")] in namespaces]
        pending = count_members(source, owners["mathlib"], keys, seen, physical)
        workers = [j for j in jobs if j["name"].startswith(phase + " / progress (")]
        if stage == "coordinate":
            coordinator = next(j for j in jobs if j["name"] == phase + " / coordinate")
            since = coordinator.get("started_at")
            if since:
                prefix = f"Report worker {run}/{attempt} {phase}/"
                children = api("actions/workflows/report-release-publish.yml/runs?event=workflow_dispatch&branch=dev"
                               f"&created=%3E%3D{since}&per_page=100", pages=True)
                workers = [dict(r, name=r["display_title"]) for page in children for r in page["workflow_runs"]
                           if r["display_title"].startswith(prefix) and r["actor"]["login"] == "github-actions[bot]"]
        running = sum(j["status"] == "in_progress" for j in workers)
        failed = sum(j.get("conclusion") in ("failure", "timed_out") for j in workers)
        snapshot = observed_units(run, attempt, phase, source)
        observation = ""
        observation_detail = ""
        if snapshot:
            (ready_units, cached_units, cached, published), created = snapshot
            cache_text = f"编译单元就绪 {ready_units} | 报告单元缓存 {cached_units} | 模块 {cached}/{len(keys)}"
            observation = f" | 派工 {created[11:19]}Z"
            observation_detail = f"最近观察到的编译单元派工记录生成于 {created}。"
        else:
            cached, newest = observed_module_cache(source, keys)
            cache_text = f"CI 缓存已见 {cached}/{len(keys)}"
            if newest:
                created, module = newest
                observation = f" | cache {created[11:19]}Z"
                observation_detail = f"最近观察到的模块缓存：`{module}`（{created}）。"
        release_count = f"{'≥' if pending else ''}{len(seen)}"
        matrix = (f"worker 运行 {running} 排队 {sum(j['status'] not in ('completed', 'in_progress') for j in workers)}"
                  if stage == "coordinate" else f"matrix {running}/{len(workers)}" if workers else "")
        if failed:
            matrix += f" 失败 {failed}"
        if matrix:
            matrix += " | "
        text += (f"{matrix}{cache_text} | Release 已见 {release_count}/{len(keys)} | "
                 f"{len(physical)} 分片")
        if snapshot:
            text += f" | 已核验 {published} 分片"
        last = max((last, *(r["created_at"] for r in physical)))
        text += observation
        if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
            with Path(summary).open("a") as out:
                print(f"## Lean Report Release · `{source[:9]}`\n\n{text}\n", file=out)
                print(f"[报告任务]({attempt_url}) · [报告分片]({release_url})\n", file=out)
                if observation_detail:
                    print(observation_detail + "\n", file=out)
                full = sum(g["members"].keys() <= seen for g in groups.values())
                print(f"最近上传的报告分片：{last or '尚无'}。Release 已覆盖 {full}/{len(groups)} 个完整组。\n", file=out)
                print("CI 缓存按本轮输入键累计去重，Release 按已观察到的分片成员去重。\n", file=out)
                if workers:
                    print("| Worker | Actions 当前步骤 |\n|---|---|", file=out)
                    for job in sorted(workers, key=lambda j: (j["status"] == "completed", -j["id"]))[:72]:
                        step = next((s["name"] for s in job.get("steps", []) if s["status"] == "in_progress"),
                                    job.get("conclusion") or job["status"])
                        print(f"| [{job['name']}]({job['html_url']}) | {step} |", file=out)
            if observer_run := os.environ.get("GITHUB_RUN_ID"):
                return text, f"https://github.com/{REPOSITORY}/actions/runs/{observer_run}#summary"
    else:
        total = sum(len(v) for v in old.values())
        text += f"{len(uploaded)}/{len(old)} early groups | {len(seen)}/{total} modules | last upload {last or 'none'}"
    return text, release_url


def observed_units(run, attempt, phase, source):
    listing = api(f"actions/runs/{run}/artifacts?per_page=100")
    prefix = re.compile(rf"report-work-{phase}-{attempt}-([1-9][0-9]*)")
    observations = []
    for artifact in listing["artifacts"]:
        label, pinned, counts = artifact_stats(artifact["name"])
        match = prefix.fullmatch(label)
        if (match and pinned == source and not artifact["expired"]
                and artifact["workflow_run"]["id"] == run):
            observations.append((int(match[1]), counts, artifact["created_at"]))
    if observations:
        _, counts, created = max(observations)
        return counts, created


def observed_module_cache(source, keys):
    """Sample protected cache addresses, recording distinct report inputs seen for this source."""
    expected = {key: name for name, key in keys.items()}
    directory = os.environ.get("REPORT_OBSERVER_CACHE")
    state = Path(directory) / source / "report-cache.json" if directory else None
    prior = json.loads(state.read_bytes()) if state and state.is_file() else {}
    seen = set(prior.get("seen", ())) & expected.keys()
    newest = prior.get("newest")
    cursor = max(2, prior.get("cursor", 2))
    try:
        # Always read the latest uploads. Rotate through older pages with a bounded API budget.
        for page in (1, *range(cursor, cursor + 5)):
            rows = api(f"actions/caches?ref=refs%2Fheads%2Fdev&key={CACHE_PREFIX}"
                       f"&sort=created_at&direction=desc&per_page=100&page={page}")["actions_caches"]
            for row in rows:
                match = CACHE_ADDRESS.fullmatch(row["key"])
                if (row["ref"] != "refs/heads/dev" or row["version"] != CACHE_VERSION or not match
                        or match[1] not in expected):
                    continue
                seen.add(match[1])
                latest = [row["created_at"], expected[match[1]]]
                newest = max(newest, latest) if newest else latest
            if len(rows) < 100:
                cursor = 2
                break
            if page > 1:
                cursor = page + 1
    except (OSError, subprocess.SubprocessError, ValueError, KeyError) as error:
        print(f"Report cache sample incomplete: {error}", flush=True)
    sample = dict(seen=sorted(seen), newest=newest, cursor=cursor)
    if state and sample != prior:
        state.parent.mkdir(parents=True, exist_ok=True)
        state.write_text(json.dumps(sample))
        if export := os.environ.get("GITHUB_ENV"):
            with open(export, "a") as stream:
                print("REPORT_OBSERVER_UPDATED=true", file=stream)
    return len(seen), newest


def read_layout(assets, filename, source):
    metadata = next((a for a in assets if a["name"] == filename and a["state"] == "uploaded"), None)
    if not metadata:
        return None
    raw = download(f"releases/assets/{metadata['id']}", release_asset=True)
    if metadata["digest"] != "sha256:" + hashlib.sha256(raw).hexdigest():
        raise ValueError("report layout digest mismatch")
    layout = json.loads(raw)
    if layout["source"] != source or layout["schema"] != "report-progress-v1":
        raise ValueError("report layout identity mismatch")
    return layout


def report_members(asset, mathlib, keys):
    # Release bundles place the membership manifest first. Stream only that
    # member, without transferring the report bodies that follow it.
    request = Request(asset["browser_download_url"], headers={"Range": "bytes=0-8388607"})
    with urlopen(request, timeout=20) as response:
        header = response.read(75)
        if len(header) != 75 or header[:4] != b"\x1f\x8b\x08\x08" or header[-1:] != b"\0":
            raise ValueError("missing embedded report fingerprint")
        # The gzip header was consumed. Decompress from the first deflate byte.
        decoder = zlib.decompressobj(-zlib.MAX_WBITS)
        body = bytearray()
        expected = 512
        remaining = 8 * 1024**2 - len(header)
        while len(body) < expected and remaining:
            chunk = response.read(min(32 * 1024, remaining))
            if not chunk:
                break
            remaining -= len(chunk)
            body.extend(decoder.decompress(chunk, 16 * 1024**2 + 512 - len(body)))
            if expected == 512 and len(body) >= 512:
                entry = tarfile.TarInfo.frombuf(bytes(body[:512]), "utf-8", "strict")
                if entry.name != "shard-members.json" or not entry.isfile() or not 0 < entry.size <= 16 * 1024**2:
                    raise ValueError("invalid report membership manifest")
                expected += entry.size
        if expected == 512 or len(body) < expected:
            raise ValueError("incomplete report membership manifest")
    manifest = json.loads(body[512:expected])
    if not isinstance(manifest, dict):
        raise ValueError("invalid report membership manifest")
    names = sorted(manifest)
    fingerprint = json.dumps([["lean-module-shards-v1", "report"], mathlib, [(n, keys[n]) for n in names]],
                             separators=(",", ":")).encode()
    if not names or hashlib.sha256(fingerprint).hexdigest().encode() != header[10:74]:
        raise ValueError("report members differ from the source input keys")
    return names


def count_members(source, mathlib, keys, seen, assets):
    cache = Path(os.environ["REPORT_OBSERVER_CACHE"]) / source if os.environ.get("REPORT_OBSERVER_CACHE") else None
    if cache:
        cache.mkdir(parents=True, exist_ok=True)
    deadline = time.monotonic() + 75
    pending = updated = False
    for row in sorted(assets, key=lambda a: a["created_at"]):
        entry = cache / row["digest"][7:] if cache else None
        try:
            if entry and entry.is_file():
                names = json.loads(entry.read_bytes())
            elif time.monotonic() < deadline:
                names = report_members(row, mathlib, keys)
                if entry:
                    entry.write_text(json.dumps(names))
                    updated = True
            else:
                pending = True
                continue
            if not set(names) <= keys.keys():
                raise ValueError("unknown module in report observation")
            seen.update(names)
        except (ValueError, OSError, HTTPException, KeyError, tarfile.TarError, zlib.error) as error:
            print(f"Report membership unavailable for {row['name']}: {error}", flush=True)
            pending = True
    if updated and (export := os.environ.get("GITHUB_ENV")):
        with open(export, "a") as stream:
            print("REPORT_OBSERVER_UPDATED=true", file=stream)
    return pending


def release_assets(tag):
    release = api("releases/tags/" + tag)
    if release["draft"] or release["tag_name"] != tag:
        raise ValueError("unexpected report release")
    return release["assets"]


def active_attempts():
    path = "actions/workflows/report-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100"
    for page in retry_observation(api, path, pages=True):
        for row in page["workflow_runs"]:
            if authorized(row, row["id"], row["run_attempt"]):
                yield row["id"], row["run_attempt"]


def reconcile(run, attempt, *, sample=False):
    # Re-read the publisher and deployment after quota recovery before deciding what to write.
    return retry_observation(reconcile_once, run, attempt, sample=sample, rate_limits_only=True)


def reconcile_once(run, attempt, *, sample):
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
        # GitHub accepts up to 140 characters. The run summary carries the full snapshot.
        if len(description) > 140:
            description = description[:139] + "…"
        changed = changed or latest[0].get("description") != description or latest[0].get("environment_url") != environment_url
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
