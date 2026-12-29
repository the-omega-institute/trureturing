"""Read protected history and compiler pins."""

import json
import os
import re
import subprocess
import sys
import tempfile
import time


PREFIX = "lean-modules-"
SHA = re.compile(r"[0-9a-f]{40}")


def positive_id(value):
    if type(value) is not int or value < 1:
        raise ValueError("expected a positive GitHub ID or attempt number")
    return value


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
        graphql_limit = False
        if args[:2] == ("api", "graphql") and status == "200":
            errors = json.loads(body).get("errors", [])
            graphql_limit = any(error.get("type") == "RATE_LIMITED"
                                or "rate limit" in error.get("message", "").lower() for error in errors)
        if not result.returncode and not graphql_limit:
            return body, headers
        message = result.stderr.decode(errors="replace").strip() or "GitHub GraphQL rate limit exceeded"
        if status is None:
            match = re.search(r"HTTP (\d{3})", message)
            status = match[1] if match else None
        limited = graphql_limit or status == "429" or (status == "403" and (
            "rate limit" in message.lower() or "retry-after" in headers or headers.get("x-ratelimit-remaining") == "0"))
        if not limited or attempt == 3:
            raise RuntimeError(message)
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


def first_parents(tip, marker, *, api_request=None, deadline=None):
    """Walk protected dev in newest-first order, up to the exclusive lower bound."""
    if not SHA.fullmatch(tip):
        raise ValueError("invalid protected dev tip")
    if tip == marker:
        return []
    def timeout(cap):
        if deadline is None:
            return cap
        left = deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError("first-parent lookup timed out")
        return min(cap, left)

    depth = []
    if marker:
        comparison = (api_request or api)(f"compare/{marker}...{tip}?per_page=1")
        ahead = comparison["ahead_by"]
        if comparison["merge_base_commit"]["sha"] != marker or type(ahead) is not int or ahead < 1:
            raise ValueError("source_commit must be on the first-parent history of protected dev")
        # The total number of commits ahead bounds the length of the walk.
        depth = [f"--depth={ahead + 1}"]
    url = f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}.git"
    with tempfile.TemporaryDirectory(dir=os.environ.get("RUNNER_TEMP")) as history:
        subprocess.run(["git", "init", "--bare", "--quiet", history], check=True, timeout=timeout(30))
        subprocess.run(
            ["git", "-C", history, "fetch", "--quiet", "--no-tags", "--filter=tree:0", *depth, url, tip],
            check=True, timeout=timeout(300),
        )
        commits = subprocess.check_output(["git", "-C", history, "rev-list", "--first-parent", tip],
                                          text=True, timeout=timeout(60)).splitlines()
    if marker:
        if marker not in commits:
            raise ValueError("source_commit must be on the first-parent history of protected dev")
        return commits[:commits.index(marker)]
    return commits
