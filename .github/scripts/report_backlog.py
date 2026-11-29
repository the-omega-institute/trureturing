"""Select started compiler and report publications on protected dev in source order."""

import argparse
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import zipfile


_pin_spec = importlib.util.spec_from_file_location(
    "pin_source", Path(__file__).resolve().parents[1] / "actions/lean-cache-shards/pin-source.py"
)
pin = importlib.util.module_from_spec(_pin_spec)
_pin_spec.loader.exec_module(pin)

PREFIX = "lean-modules-"
REPORT_TAG = re.compile(r"lean-modules-([0-9a-f]{40})-report")
OWNER_LAYOUT = "report-compiler-owners-v1.json"
REPORT_PLANS = ("index.json", "publication-layout.json", OWNER_LAYOUT, "report-progress-v1.json")
INDEX_SCHEMA = "lean-module-shards-v1"
MAX_INDEX = 128 * 1024 * 1024
DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


COMPILER_WORKFLOW = "cache-release-publish.yml"
SHA = re.compile(r"[0-9a-f]{40}")
LIVE_RUN_STATES = {"in_progress", "waiting", "pending", "queued", "requested"}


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


def run_artifacts(run):
    return [item for page in pin.api(f"actions/runs/{run}/artifacts?per_page=100", pages=True)
            for item in page["artifacts"]]


def named_artifact(artifacts, name):
    matching = [item for item in artifacts if item["name"] == name]
    if len(matching) > 1 or any(item["expired"] for item in matching):
        raise ValueError(f"expected a single unexpired artifact named {name}")
    return matching[0] if matching else None


def first_parents(tip, marker, *, api=None, deadline=None):
    """Walk protected dev in newest-first order, stopping at the report marker."""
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
        comparison = (api or pin.api)(f"compare/{marker}...{tip}?per_page=1")
        ahead = comparison["ahead_by"]
        if comparison["merge_base_commit"]["sha"] != marker or type(ahead) is not int or ahead < 1:
            raise ValueError("report marker must be on the first-parent history of protected dev")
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
            raise ValueError("report marker must be on the first-parent history of protected dev")
        return commits[:commits.index(marker)]
    return commits


def exact_release(tag, source, ref):
    """Require a Release tag that points directly at its stated source."""
    if ref.get("type") != "commit" or ref.get("sha") != source:
        raise ValueError(f"Release tag {tag} differs from its protected source")
    try:
        release = pin.api(f"releases/tags/{tag}")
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
    data, _ = pin.gh_read("api", "-H", "Accept: application/octet-stream",
                          f"repos/{repository}/releases/assets/{asset}")
    if len(data) != row["size"] or "sha256:" + hashlib.sha256(data).hexdigest() != row["digest"]:
        raise ValueError(f"Release asset {row['name']} differs from its digest or size")
    value = json.loads(data, object_pairs_hook=unique_object)
    if not isinstance(value, dict):
        raise ValueError(f"expected an object in Release asset {row['name']}")
    return value


def read_report_plan(tag, source, assets, name):
    row = uploaded(assets, name)
    if row is None:
        return None
    plan = read_asset(row)
    if name in (OWNER_LAYOUT, "report-progress-v1.json"):
        expected = {"schema": "report-progress-v1", "source": source}
    elif name == "publication-layout.json":
        expected = {"version": tag, "kind": "report"}
    else:
        expected = {"schema": INDEX_SCHEMA, "version": tag, "source": source, "kind": "report",
                    "compiler_version": PREFIX + source}
    if any(plan.get(key) != value for key, value in expected.items()):
        raise ValueError(f"report plan {tag}/{name} differs from its source")
    return plan


def publication_status(kind, source):
    """Classify the exact version of a source already verified on protected dev."""
    if not SHA.fullmatch(source):
        raise ValueError("invalid publication source")
    if kind not in ("compiler", "report"):
        raise ValueError("invalid publication kind")
    tag = PREFIX + source + ("-report" if kind == "report" else "")
    refs = pin.api(f"git/matching-refs/tags/{tag}")
    matching = [row["object"] for row in refs if row["ref"] == f"refs/tags/{tag}"]
    if not matching:
        return "missing"
    ref, = matching
    assets = exact_release(tag, source, ref)
    index = uploaded(assets, "index.json")
    if index is None:
        return "missing"
    marker = pin.marker_source(kind)
    if marker is None:
        return "staged"
    if marker != source:
        promotion = uploaded(assets, "published.json")
        if promotion is None:
            return "staged"
        # Match lean_module_remote.Remote.record_promotion's canonical bytes.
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


def recorded_parent_source(run):
    """Read the run-scoped source pin even when its current attempt has failed."""
    artifact = named_artifact(
        [row for row in run_artifacts(run) if not row["expired"]], f"generation-pin-{run}",
    )
    if artifact is None:
        return None
    identifier = positive_id(artifact["id"])
    repository = os.environ["GITHUB_REPOSITORY"]
    data, _ = pin.gh_read("api", f"repos/{repository}/actions/artifacts/{identifier}/zip")
    if artifact.get("digest") != "sha256:" + hashlib.sha256(data).hexdigest():
        raise ValueError(f"compiler run {run} source pin differs from its digest")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        if archive.namelist() != ["source"] or archive.getinfo("source").file_size != 41:
            raise ValueError(f"invalid source pin archive for compiler run {run}")
        source = archive.read("source").decode().removesuffix("\n")
    if not SHA.fullmatch(source):
        raise ValueError(f"invalid pinned source for compiler run {run}")
    return source


def active_compiler_runs():
    """Query protected active compiler runs in newest-first order for this wake."""
    live = []
    for status in ("in_progress", "waiting"):
        for page in pin.api(
                f"actions/workflows/{COMPILER_WORKFLOW}/runs?branch=dev&status={status}&per_page=100",
                pages=True):
            live.extend(row for row in page["workflow_runs"]
                        if compiler_origin(row) and row["status"] == status)
    return sorted(live, key=lambda row: (row["run_started_at"], row["id"]), reverse=True)


def matching_parent(source, *saved_runs):
    """Find the current attempt that owns a pending source, with an optional saved run ID."""
    def read_run(run):
        row = pin.api(f"actions/runs/{run}")
        if row.get("id") != run or not compiler_origin(row):
            raise ValueError(f"invalid protected compiler run {run}")
        positive_id(row["run_attempt"])
        return row

    runs = dict.fromkeys(positive_id(row["id"]) for row in active_compiler_runs())
    for run in saved_runs:
        if run is not None:
            runs[positive_id(run)] = None
    ended = None
    for run in runs:
        read_run(run)
        if recorded_parent_source(run) == source:
            # The artifact is stable across attempts. Refresh the current attempt
            # after reading it, and let the planner verify that attempt's plan.
            row = read_run(run)
            if row["status"] in LIVE_RUN_STATES and row["conclusion"] is None:
                return row
            if ended is None:
                ended = row
    return ended


def compiler_source(tip, marker):
    """Prefer a requested unfinished compiler Release, otherwise resume in source order."""
    preferred = os.environ.get("COMPILER_RESUME_SOURCE")
    if preferred and not SHA.fullmatch(preferred):
        raise ValueError("COMPILER_RESUME_SOURCE must be a lowercase full commit SHA")
    if tip == marker:
        return tip
    refs = {}
    for page in pin.api("git/matching-refs/tags/" + PREFIX + "?per_page=100", pages=True):
        for row in page:
            match = re.fullmatch(r"refs/tags/lean-modules-([0-9a-f]{40})", row["ref"])
            if match:
                refs[match[1]] = row["object"]
    if not refs:
        return tip
    candidates = [source for source in reversed(first_parents(tip, marker)) if source in refs]
    if preferred in candidates:
        candidates.remove(preferred)
        candidates.insert(0, preferred)
    for source in candidates:
        tag = PREFIX + source
        assets = exact_release(tag, source, refs[source])
        if uploaded(assets, "published.json") and publication_status("compiler", source) == "published":
            continue
        for name in ("publication-layout.json", "compiler-plan-v2.json", "index.json"):
            row = uploaded(assets, name)
            if row is None:
                continue
            plan = read_asset(row)
            if name == "index.json" and "kind" not in plan:
                continue  # Historical combined-format index.
            if plan.get("kind") != "compiler" or plan.get("version") != tag:
                raise ValueError(f"compiler plan {tag}/{name} differs from its source")
            if name != "publication-layout.json" and (
                    plan.get("source") != source or plan.get("schema") != INDEX_SCHEMA):
                raise ValueError(f"compiler plan {tag}/{name} differs from its source")
            return source
    return tip


def select_backlog(*, parent_run=None):
    """Return Actions outputs for the oldest outstanding publication, if any."""
    outputs = dict(source="", pending_source="", pending_reason="", parent_run="", parent_attempt="", parent_active="")
    marker = pin.marker_source("report")
    refs = {row["ref"].removeprefix("refs/tags/"): row["object"]
            for row in pin.api("git/matching-refs/tags/" + PREFIX)}
    reports = {match[1]: tag for tag in refs if (match := REPORT_TAG.fullmatch(tag))}
    candidates = reports.keys() - {marker}
    tip = pin.protected_tip("dev")
    lineage = first_parents(tip, marker) if marker or candidates else ()
    for source in reversed(lineage):
        if source not in candidates:
            continue
        tag = reports[source]
        assets = exact_release(tag, source, refs[tag])
        for name in REPORT_PLANS:
            plan = read_report_plan(tag, source, assets, name)
            if plan is not None:
                break
        else:
            continue
        compiler = publication_status("compiler", source)
        if compiler == "published":
            return dict(outputs, source=source)
        progress_name = OWNER_LAYOUT if OWNER_LAYOUT in assets else "report-progress-v1.json"
        progress = plan if name == progress_name else read_report_plan(tag, source, assets, progress_name)
        saved = progress.get("compiler_parent") if progress else None
        saved_run = None
        if saved is not None:
            saved_run = positive_id(saved["run"])
            positive_id(saved["attempt"])
        parent = matching_parent(source, saved_run, parent_run)
        if parent and parent["id"] == saved_run and parent["run_attempt"] < saved["attempt"]:
            raise ValueError(f"compiler attempt for {source} predates its persisted report plan")
        active = parent is not None and parent["status"] in LIVE_RUN_STATES and parent["conclusion"] is None
        reason = f"compiler-{compiler}"
        if active:
            reason = "compiler-active"
        elif parent and parent["status"] == "completed" and parent["conclusion"] != "success":
            reason = "compiler-failed"
        return dict(outputs, pending_source=source, pending_reason=reason,
                    parent_run=parent["id"] if parent else "", parent_attempt=parent["run_attempt"] if parent else "",
                    parent_active=str(active).lower())
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--parent-run", type=int, help="saved compiler run ID to check for a pending report")
    mode.add_argument("--pin-compiler", action="store_true", help="pin the next compiler publication")
    args = parser.parse_args()
    if args.pin_compiler:
        pin.pin(skip_published="compiler", select_compiler=compiler_source)
        return
    result = select_backlog(parent_run=args.parent_run)
    if os.environ.get("GITHUB_OUTPUT"):
        outputs(**result)
    else:
        for name, value in result.items():
            print(f"{name}={value}")


if __name__ == "__main__":
    main()
