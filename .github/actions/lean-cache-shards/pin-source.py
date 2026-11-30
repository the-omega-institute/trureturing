"""Pin a protected dev commit for this publication and its retries."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


SUPERSEDED_WORKFLOW_STEP = "Record superseded compiler workflow"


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


def published_source(kind):
    source = marker_source(kind)
    if source is None:
        return None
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
    if kind == "compiler":
        # The existing compiler marker can still address a combined-format release at rollout.
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            gh_read("release", "download", "lean-modules-" + source, "--repo",
                    os.environ["GITHUB_REPOSITORY"], "--pattern", "index.json", "--dir", directory, "--clobber")
            index = json.loads((Path(directory) / "index.json").read_bytes())
        if (index.get("schema") != "lean-module-shards-v1" or index.get("source") != source
                or index.get("version") != "lean-modules-" + source):
            raise ValueError("compiler marker and index differ")
        if "kind" not in index:
            return None
        if index["kind"] != "compiler":
            raise ValueError("expected a published compiler index")
    return source


def pin(*, published=None, skip_published=None, select_compiler=None):
    run = os.environ["GITHUB_RUN_ID"]
    name = "generation-pin-" + run
    directory = Path(os.environ["RUNNER_TEMP"]) / "pin"
    directory.mkdir(exist_ok=True)
    file = directory / "source"
    retry = os.environ["GITHUB_RUN_ATTEMPT"] != "1"
    artifacts = []
    if retry:
        artifacts = [item for page in api(f"actions/runs/{run}/artifacts?per_page=100", pages=True)
                     for item in page["artifacts"]]
    prior = [artifact for artifact in artifacts if artifact["name"] == name]
    if len(prior) > 1 or any(artifact["expired"] for artifact in prior):
        raise ValueError("expected a single unexpired source pin")
    tip = None if published else protected_tip("dev")
    if not prior and retry:
        if artifacts or any(job["name"] == "pin" and job["conclusion"] == "success"
                            and not any(step["name"] == SUPERSEDED_WORKFLOW_STEP and step["conclusion"] == "success"
                                        for step in job.get("steps", []))
                            for page in api(f"actions/runs/{run}/jobs?filter=all&per_page=100", pages=True)
                            for job in page["jobs"]):
            raise ValueError("successful earlier work has lost its source pin")
    if not prior and select_compiler:
        workflow_source = os.environ["GITHUB_WORKFLOW_SHA"]
        if workflow_source != tip:
            print(f"Skipping queued compiler workflow {workflow_source}; protected dev is {tip}", flush=True)
            with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
                print("source=\nupload=false\nsuperseded=true\nskipped_unpinned=true", file=output)
            return
    marker = marker_source(skip_published) if skip_published else None
    selected = select_compiler(tip, marker) if select_compiler else tip
    if prior:
        gh_read("run", "download", run, "-R", os.environ["GITHUB_REPOSITORY"], "-n", name, "--dir", str(directory))
        source = file.read_text().strip()
    else:
        source = published_source(published) if published else selected
        if source is None:
            with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
                print("source=\nupload=false", file=output)
            return
    if len(source) != 40 or any(ch not in "0123456789abcdef" for ch in source):
        raise ValueError("invalid pinned commit")
    if tip is not None and source != tip:
        ancestor = api(f"compare/{source}...{tip}?per_page=1")["merge_base_commit"]["sha"]
        if ancestor != source:
            raise ValueError("pinned source is outside protected dev history")
    status = None
    if marker and marker != source:
        status = api(f"compare/{marker}...{source}?per_page=1")["status"]
        if status not in ("ahead", "behind"):
            raise ValueError(f"{skip_published} marker and pinned source have incompatible histories: {status}")
    if prior and select_compiler and source != selected and source != marker:
        # This run's earlier jobs and workers already consume its immutable pin.
        print(f"Skipping prior compiler pin {source}; next publication source is {selected}", flush=True)
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            print("source=\nupload=false\nsuperseded=true", file=output)
        return
    file.write_text(source + "\n")
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"source={source}", file=output)
        print("upload=" + str(not prior).lower(), file=output)
        if marker == source:
            print("already_published=true", file=output)
        elif status == "behind":
            print("superseded=true", file=output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--published", choices=("compiler", "report"), help="pin the upstream publication")
    parser.add_argument("--skip-published", choices=("compiler", "report"), help="reuse the current publication")
    args = parser.parse_args()
    pin(published=args.published, skip_published=args.skip_published)
