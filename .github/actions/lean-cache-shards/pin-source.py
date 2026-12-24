"""Pin a protected dev commit for this publication and its retries."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


SUPERSEDED_WORKFLOW_STEP = "Record superseded compiler workflow"
PREFIX = "lean-modules-"
VERIFIED_COMPILER_INDEX = "verified-compiler-index"
VERIFIED_REPORT_INDEX = "verified-report-index"
INDEX_SCHEMA = "lean-module-shards-v1"
MAX_INDEX = 128 * 1024 * 1024
DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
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


def exact_release(tag, source, ref):
    """Require a Release tag that points directly at its stated source."""
    if ref.get("type") != "commit" or ref.get("sha") != source:
        raise ValueError(f"Release tag {tag} differs from its protected source")
    try:
        release = api(f"releases/tags/{tag}")
    except RuntimeError as error:
        # Tags may exist without a Release. Preserve all other read failures.
        if re.search(r"\(HTTP 404\)$", str(error)):
            return {}
        raise
    if release["tag_name"] != tag:
        raise ValueError(f"unexpected Release for {tag}")
    if release["draft"] or release["prerelease"]:
        return {}
    assets = {row["name"]: row for row in release["assets"]}
    if len(assets) != len(release["assets"]):
        raise ValueError(f"duplicate Release asset name for {tag}")
    return assets


def uploaded(assets, name):
    row = assets.get(name)
    if row is None or (row["state"] == "starter" and row["size"] == 0):
        return None
    if (row["state"] != "uploaded" or type(row["size"]) is not int
            or not 0 < row["size"] <= MAX_INDEX or not DIGEST.fullmatch(row.get("digest") or "")):
        raise ValueError(f"invalid Release metadata for {name}")
    return row


def unique_object(pairs):
    value = dict(pairs)
    if len(value) != len(pairs):
        raise ValueError("duplicate field in publication metadata")
    return value


def read_asset(row):
    repository = os.environ["GITHUB_REPOSITORY"]
    asset = positive_id(row["id"])
    data, _ = gh_read("api", "-H", "Accept: application/octet-stream",
                          f"repos/{repository}/releases/assets/{asset}")
    if len(data) != row["size"] or "sha256:" + hashlib.sha256(data).hexdigest() != row["digest"]:
        raise ValueError(f"Release asset {row['name']} differs from its digest or size")
    value = json.loads(data, object_pairs_hook=unique_object)
    if not isinstance(value, dict):
        raise ValueError(f"expected an object in Release asset {row['name']}")
    return value


def publication_refs(kind="compiler"):
    suffix = "-report" if kind == "report" else ""
    refs = {}
    for page in api("git/matching-refs/tags/" + PREFIX + "?per_page=100", pages=True):
        for row in page:
            match = re.fullmatch(r"refs/tags/lean-modules-([0-9a-f]{40})" + suffix, row["ref"])
            if match:
                refs[match[1]] = row["object"]
    return refs


def index_status(kind, source, assets, marker):
    tag = PREFIX + source + ("-report" if kind == "report" else "")
    index = uploaded(assets, "index.json")
    if index is None:
        if uploaded(assets, "candidate-index.json"):
            return "staged"
        return "missing"
    verified_label = VERIFIED_REPORT_INDEX if kind == "report" else VERIFIED_COMPILER_INDEX
    verified = index.get("label") == verified_label
    promotion = uploaded(assets, "published.json") if kind == "report" or not verified and source != marker else None
    if (not verified and source != marker) or (kind == "report" and promotion is not None):
        if promotion is None:
            return "staged"
        # Historical receipts bind the exact index digest and version.
        evidence = json.dumps({"index_digest": index["digest"], "version": tag},
                              sort_keys=True, separators=(",", ":")).encode()
        if (promotion["size"] != len(evidence)
                or promotion["digest"] != "sha256:" + hashlib.sha256(evidence).hexdigest()):
            raise ValueError(f"{kind} promotion differs from its index for {tag}")
    value = read_asset(index)
    if value.get("schema") != INDEX_SCHEMA or value.get("version") != tag or value.get("source") != source:
        raise ValueError(f"{kind} index differs from its source for {tag}")
    if kind == "compiler" and "kind" not in value:
        # Combined-format releases cannot supply the split report publisher.
        return "legacy"
    if value.get("kind") != kind:
        raise ValueError(f"expected a {kind} index for {tag}")
    if kind == "report" and value.get("compiler_version") != PREFIX + source:
        raise ValueError(f"report index differs from its compiler source for {tag}")
    return "published"


def publication_status(kind, source):
    """Classify the exact version of a source already verified on protected dev."""
    if not SHA.fullmatch(source):
        raise ValueError("invalid publication source")
    if kind not in ("compiler", "report"):
        raise ValueError("invalid publication kind")
    tag = PREFIX + source + ("-report" if kind == "report" else "")
    refs = api(f"git/matching-refs/tags/{tag}")
    matching = [row["object"] for row in refs if row["ref"] == f"refs/tags/{tag}"]
    if not matching:
        return "missing"
    ref, = matching
    assets = exact_release(tag, source, ref)
    marker = marker_source(kind) if uploaded(assets, "index.json") else None
    return index_status(kind, source, assets, marker)


def release_sources(tip, marker, refs):
    """Visit tagged first parents, fetching history before the legacy marker only on demand."""
    recent = first_parents(tip, marker)
    if marker:
        recent.append(marker)
    yield from (source for source in recent if source in refs)
    if marker and refs.keys() - set(recent):
        for source in first_parents(marker, None)[1:]:
            if source in refs:
                yield source


def published_source(kind, *, tip=None, include_legacy=False):
    marker = marker_source(kind)
    refs = publication_refs(kind)
    if not refs:
        return None
    tip = tip or protected_tip("dev")
    suffix = "-report" if kind == "report" else ""
    for source in release_sources(tip, marker, refs):
        assets = exact_release(PREFIX + source + suffix, source, refs[source])
        status = index_status(kind, source, assets, marker)
        if status == "published" or (include_legacy and status == "legacy"):
            return source
    return None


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
        if artifacts or any(job["name"] in ("pin", "publish / pin") and job["conclusion"] == "success"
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
    marker = None
    if skip_published:
        marker = (published_source("compiler", tip=tip, include_legacy=True)
                  if skip_published == "compiler" else marker_source(skip_published))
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
