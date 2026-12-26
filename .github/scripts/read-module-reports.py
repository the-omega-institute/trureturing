"""Select published report rows and fetch replacement ZIPs from the published report shards."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile
from urllib.parse import quote


REPORT_TAG = re.compile(r"lean-modules-([0-9a-f]{40})-report")
REPORT_ASSET_TAG = re.compile(REPORT_TAG.pattern + r"(?:-part-([2-9]|[1-9][0-9]+))?")
PUBLICATION = "truth-release-publication.v1.json"
TRUTH_TAG = r"truth-release-([0-9a-f]{64})"
PENDING = "<!-- truth-public-admission-pending -->"
# Last confirmed publication when Report-driven catch-up was introduced.
# Earlier Reports stay archival. The record, not the tag target, gives the base.
CADENCE_BASE = "truth-release-b816f24b3df9d435e423276681801851a04962ddbbdcddaa775c219f564eb937"
OID = r"[0-9a-f]{40}"
# Only the row assembler and Blueprint index builder read predecessor data.
REUSE_FILES = {PUBLICATION, "raw-lean-report.json", "blueprint-index.v1.json"}
BUNDLE_FILES = REUSE_FILES | {
    "release-manifest.v1.json", "source-snapshot.v1.json", "truth-graph.v1.json",
    "truth-export.v1.json", "SHA256SUMS",
}


def download(base, version, asset, destination, *, optional=False):
    url = f"{base}/{quote(version, safe='')}/{quote(asset, safe='')}"
    result = subprocess.run([
        "curl", "--fail", "--location", "--silent", "--show-error", "--retry", "3",
        "--output", destination, "--write-out", "%{http_code}", "--", url,
    ], stdout=subprocess.PIPE, text=True)
    if optional and result.returncode == 22 and result.stdout == "404":
        return False
    result.check_returncode()
    return True


def copy_reports(shard, members, destination):
    wanted = {}
    for name in members:
        filename = name + ".zip"
        if filename != Path(filename).name or "\\" in filename:
            raise ValueError(f"unsafe report filename: {filename!r}")
        wanted[f"lean-inspector/modules/{filename}"] = destination / filename

    copied = set()
    with tarfile.open(shard, "r|gz") as archive:
        for member in archive:
            if member.isfile() and (output := wanted.get(member.name)) is not None:
                with archive.extractfile(member) as source, output.open("xb") as report:
                    shutil.copyfileobj(source, report)
                copied.add(member.name)
    missing = wanted.keys() - copied
    if missing:
        raise ValueError(f"report shard is missing {min(missing)}")


def gh_read(*args):
    pin = Path(__file__).resolve().parents[1] / "actions/lean-cache-shards/pin-source.py"
    return runpy.run_path(str(pin))["gh_read"](*args)[0]


def history_query(repository, query, **variables):
    owner, name = repository.split("/")
    args = ["api", "graphql", "--include", "-f", "query=" + query, "-f", "owner=" + owner, "-f", "name=" + name]
    for key, value in variables.items():
        if value is not None:
            args.extend(["-f", f"{key}={value}"])
    response = json.loads(gh_read(*args))
    if response.get("errors"):
        raise ValueError(f"GitHub release history query failed: {response['errors']}")
    return response["data"]["repository"]


def published_truth_releases(repository):
    query = """
      query($owner: String!, $name: String!, $endCursor: String) {
        repository(owner: $owner, name: $name) {
          releases(first: 100, after: $endCursor) {
            nodes {
              tagName publishedAt isPrerelease isDraft description
              releaseAssets(first: 4) { nodes { name size digest } }
            }
            pageInfo { hasNextPage endCursor }
          }
        }
      }"""
    releases = []
    cursor = None
    while True:
        page = history_query(repository, query, endCursor=cursor)["releases"]
        releases.extend(r for r in page["nodes"] if not r["isDraft"] and not r["isPrerelease"]
                        and re.fullmatch(TRUTH_TAG, r["tagName"]))
        if not page["pageInfo"]["hasNextPage"]:
            return sorted(releases, key=lambda r: r["publishedAt"], reverse=True)
        next_cursor = page["pageInfo"]["endCursor"]
        if not next_cursor or next_cursor == cursor:
            raise ValueError("invalid public Truth release cursor")
        cursor = next_cursor


def release_digest(tag):
    match = re.fullmatch(TRUTH_TAG, tag)
    if not match:
        raise ValueError(f"invalid Truth release tag: {tag!r}")
    return "sha256:" + match[1]


def publication_source(tag, record):
    if (record["schema"] != "truth-release-publication.v1" or record["release_digest"] != release_digest(tag)
            or not re.fullmatch(OID, record["source_commit"])):
        raise ValueError(f"publication record disagrees with the release tag: {tag}")
    return record["source_commit"]


def checked_asset(path, release):
    asset, = [row for row in release["releaseAssets"]["nodes"] if row["name"] == path.name]
    with path.open("rb") as stream:
        digest = "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest()
    if digest != asset["digest"] or path.stat().st_size != asset["size"]:
        raise ValueError(f"asset differs from published digest or size: {path.name}")


def release_source(repository, release):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / PUBLICATION
        tag = release["tagName"]
        download(f"https://github.com/{repository}/releases/download", tag, PUBLICATION, path)
        checked_asset(path, release)
        return publication_source(tag, json.loads(path.read_bytes()))


def source_history(repository, *, through=None):
    # Preserve publication order while fetching only small records in bounded batches.
    releases = published_truth_releases(repository)
    if through:
        end = next((i for i, row in enumerate(releases) if row["tagName"] == through), None)
        if end is None:
            raise ValueError("missing Truth publication at the Report cutover")
        releases = releases[:end + 1]
    with ThreadPoolExecutor(max_workers=6) as pool:
        for start in range(0, len(releases), 12):
            batch = releases[start:start + 12]
            sources = pool.map(lambda row: release_source(repository, row), batch)
            for release, source in zip(batch, sources):
                yield dict(release, source_commit=source)


def compare_sources(repository, base, head):
    if base == head:
        return "identical"
    body = gh_read("api", "--include", f"repos/{repository}/compare/{base}...{head}?per_page=1")
    return json.loads(body)["status"]


def select_release(repository, source, *, through=None):
    if not re.fullmatch(OID, source):
        raise ValueError("invalid pinned Truth source")
    releases = []
    for release in source_history(repository, through=through):
        if release["source_commit"] == source:
            return None, release
        releases.append(release)
    for release in releases:
        if PENDING in (release.get("description") or ""):
            continue
        status = compare_sources(repository, release["source_commit"], source)
        if status == "ahead":
            return release, None
        if status not in ("behind", "diverged"):
            raise ValueError(f"unexpected commit comparison: {status}")
    return None, None


def load_report_index(path, version):
    index = json.loads(path.read_bytes())
    tag = REPORT_TAG.fullmatch(version)
    if (not tag or index.get("schema") != "lean-module-shards-v1" or index.get("kind") != "report"
            or index.get("version") != version or index.get("source") != tag[1]
            or index.get("compiler_version") != version.removesuffix("-report")):
        raise ValueError(f"invalid published report index for {version}")
    members = set()
    targets = index["targets"]
    for owner, shard in index["shards"].items():
        asset = shard["asset"]
        if (not REPORT_ASSET_TAG.fullmatch(shard["version"]) or shard["artifact_kind"] != "report"
                or asset != shard["key"] or not asset.endswith("-report") or asset != Path(asset).name
                or "\\" in asset):
            raise ValueError(f"invalid report shard coordinate for {owner}")
        for name in shard["members"]:
            row = targets.get(name)
            if (not row or row["shard"] != owner or name in members or "report_inputs" not in row
                    or not re.fullmatch(r"[0-9a-f]{64}", row["key"])):
                raise ValueError(f"invalid report target {name} in shard {owner}")
            members.add(name)
    if members != targets.keys():
        raise ValueError("report index does not cover every target")
    return index


def copy_base_bundle(archive, destination):
    seen = set()
    with tarfile.open(archive, "r|gz") as contents:
        for member in contents:
            name = member.name.removeprefix("./")
            if name not in BUNDLE_FILES:
                continue
            if not member.isfile() or name in seen:
                raise ValueError(f"invalid Truth Release bundle member: {member.name}")
            seen.add(name)
            if name not in REUSE_FILES:
                continue
            with contents.extractfile(member) as source, (destination / name).open("xb") as output:
                shutil.copyfileobj(source, output)
    return seen == BUNDLE_FILES


def compatible_report(path):
    # Use the exact envelope produced by the source checkout's Inspector.
    sys.path.insert(0, os.environ.get("TRUTH_RELEASE_INSPECTOR") or str(Path.cwd() / "tools/lean-inspector"))
    import materials

    empty = materials.canonical_json({"modules": [], "schema": materials.REPORT_SCHEMA})
    before, after = empty.split(b"[]", 1)
    prefix, suffix = before + b"[", b"]" + after
    with path.open("rb") as source:
        if source.read(len(prefix)) != prefix or source.seek(0, os.SEEK_END) < len(empty):
            return False
        source.seek(-len(suffix), os.SEEK_END)
        return source.read(len(suffix)) == suffix


def prepare_base(base, index, release, stage, destination):
    tag = release["tagName"]
    asset = stage / PUBLICATION
    download(base, tag, PUBLICATION, asset)
    checked_asset(asset, release)
    coordinate = json.loads(asset.read_bytes())
    source = publication_source(tag, coordinate)
    if source != release["source_commit"]:
        raise ValueError(f"published coordinate differs from its release: {tag}")

    previous_version = "lean-modules-" + source + "-report"
    if not download(base, previous_version, "index.json", asset, optional=True):
        return set()
    previous = load_report_index(asset, previous_version)
    if previous["mathlib"] != index["mathlib"]:
        return set()
    old = previous["targets"]
    reusable = {name for name, row in index["targets"].items()
                if name in old and row["key"] == old[name]["key"]}

    asset = stage / (tag + ".tar.gz")
    download(base, tag, asset.name, asset)
    checked_asset(asset, release)
    bundle = stage / "bundle"
    bundle.mkdir()
    if not copy_base_bundle(asset, bundle):
        return set()
    if json.loads((bundle / PUBLICATION).read_bytes()) != coordinate:
        raise ValueError("the baseline bundle has another publication coordinate")
    if not compatible_report(bundle / "raw-lean-report.json"):
        print("Using current module ZIPs for an incompatible predecessor report", flush=True)
        return set()
    (bundle / "reuse.json").write_text(json.dumps(sorted(reusable)) + "\n", encoding="utf-8")
    bundle.rename(destination)
    return reusable


def module_inventory(index):
    # The protected Report is authoritative for the set, including reused rows.
    modules = {}
    for name in index["targets"]:
        if not all(name.split(".")) or any(c in name for c in "/\\\0"):
            raise ValueError(f"invalid published module name: {name!r}")
        modules[name] = name.replace(".", "/") + ".lean"
    if not modules:
        raise ValueError("empty published module inventory")
    return modules


def read_reports(base, version, destination, *, base_directory=None, previous=None, inventory=None, index_digest=None):
    tag = REPORT_TAG.fullmatch(version)
    if not tag:
        raise ValueError(f"invalid report release: {version}")
    source = tag[1]
    if previous and previous["source_commit"] == source:
        print(f"Source {source} is published as {previous['tagName']}", flush=True)
        return previous["tagName"]

    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base_directory.parent if base_directory is not None else None) as temporary:
        stage = Path(temporary)
        asset = stage / "asset"
        download(base, version, "index.json", asset)
        if inventory is not None:
            with asset.open("rb") as file:
                if "sha256:" + hashlib.file_digest(file, "sha256").hexdigest() != index_digest:
                    raise ValueError("Report index differs from the generation pin")
        index = load_report_index(asset, version)
        if inventory is not None:
            modules = module_inventory(index)
        reused = prepare_base(base, index, previous, stage, base_directory) if previous else set()
        needed = index["targets"].keys() - reused
        shards = 0
        for shard in index["shards"].values():
            members = needed.intersection(shard["members"])
            if members:
                download(base, shard["version"], shard["asset"], asset)
                with asset.open("rb") as stream:
                    if (asset.stat().st_size != shard["bytes"]
                            or hashlib.file_digest(stream, "sha256").hexdigest() != shard["sha256"]):
                        raise ValueError(f"report shard differs from the index: {shard['asset']}")
                copy_reports(asset, members, destination)
                shards += 1
        if inventory is not None:
            manifest = stage / "modules.json"
            manifest.write_text(json.dumps(modules) + "\n")
            manifest.replace(inventory)
        print(f"TRUTH_RELEASE_REPORTS reused={len(reused)} downloaded_shards={shards} release={version}", flush=True)
    return None


if __name__ == "__main__" and sys.argv[1:2] == ["select"]:
    parser = argparse.ArgumentParser(description="Select the published predecessor for a pinned source")
    parser.add_argument("source")
    parser.add_argument("selection", type=Path, nargs="?")
    args = parser.parse_args(sys.argv[2:])
    previous, covered = select_release(os.environ["GITHUB_REPOSITORY"], args.source, through=CADENCE_BASE)
    if args.selection:
        args.selection.write_text(json.dumps(previous))
    if covered:
        print(f"Source {args.source} already published in {covered['tagName']} at {covered['source_commit']}", flush=True)
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            print("existing=" + covered["tagName"], file=output)
elif __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", help="GitHub Releases download URL prefix")
    parser.add_argument("version", help="pinned lean-modules-<commit>-report tag")
    parser.add_argument("destination", type=Path, help="Inspector module report directory")
    parser.add_argument("--previous-bundle", type=Path, help="stage the prior record, report, Blueprint index and row selection here")
    parser.add_argument("--selection", type=Path, help="predecessor chosen for this source")
    parser.add_argument("--inventory", type=Path, help="write the confirmed module map for the Truth assembler")
    parser.add_argument("--index-digest", help="Report index SHA-256 from the generation pin")
    args = parser.parse_args()
    if (args.inventory is None) != (args.index_digest is None):
        parser.error("--inventory and --index-digest must be used together")
    read_reports(args.base, args.version, args.destination, base_directory=args.previous_bundle,
                 inventory=args.inventory, index_digest=args.index_digest,
                 previous=json.loads(args.selection.read_bytes()) if args.selection else None)
