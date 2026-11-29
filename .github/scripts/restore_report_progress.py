"""Restore exact report inputs from the protected publisher's in-progress Releases."""

import argparse
from http.client import HTTPException
from itertools import islice
import json
from pathlib import Path
import sys
import tempfile
import time
import zlib


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))

from lean_artifact_inventory import PROJECT_BUILD, import_closure
from lean_cache import publication_mathlib
from lean_cache_release import remaining
from lean_module_cache import REPORT_READ_ERRORS, SCHEMA, checkout_targets, shard_fingerprint
from lean_module_remote import TAG, Remote
from lean_module_shards import NAME, has_unsafe_parent, report_paths, restore_shard
from lean_release_index import valid_digest
from report_backlog import PREFIX, REPORT_TAG, first_parents


PROGRESS_SCHEMA = "report-progress-v1"
LAYOUT = PROGRESS_SCHEMA + ".json"
MAX_VERSIONS = 5
READ_SECONDS = 120
READ_ERRORS = REPORT_READ_ERRORS + (AttributeError, HTTPException, IndexError, RuntimeError, zlib.error)


def warn(context, error):
    print(f"Early report {context}: {type(error).__name__}: {str(error)[:300]!r}", file=sys.stderr)


def protected_tip(remote):
    branch = remote.api("branches/dev")
    tip = branch["commit"]["sha"]
    if (branch["name"] != "dev" or branch["protected"] is not True or not isinstance(tip, str)
            or not TAG.fullmatch(remote.version(tip))):
        raise ValueError("invalid protected dev branch")
    return tip


def versions(remote, tip, lineage):
    marker = remote.current()
    if tip == marker:
        return
    refs = remote.api("git/matching-refs/tags/" + PREFIX)
    by_source = {}
    for ref in refs:
        name = ref["ref"].removeprefix("refs/tags/")
        tag = REPORT_TAG.fullmatch(name)
        if tag and ref["object"].get("type") == "commit" and ref["object"].get("sha") == tag[1]:
            by_source[tag[1]] = name
    if not by_source.keys() - {marker}:
        return
    # The exclusive publisher resumes the oldest unfinished source after the
    # published marker. A lightweight tag listing has no reliable time order.
    deadline = time.monotonic() + remaining(remote.deadline)
    history = first_parents(tip, marker, api=remote.api, deadline=deadline)
    lineage.update(history)
    for source in reversed(history):
        if source in by_source:
            yield by_source[source]


def check_tag(remote, version, source):
    ref = remote.api("git/ref/tags/" + version)
    if (ref["ref"] != "refs/tags/" + version or ref["object"]["type"] != "commit"
            or ref["object"]["sha"] != source):
        raise ValueError("early report tag differs from its source")


def matching_groups(layout, source, mathlib, wanted, targets):
    if (not isinstance(layout, dict) or layout.get("schema") != PROGRESS_SCHEMA
            or layout.get("source") != source or not isinstance(layout.get("groups"), dict)):
        raise ValueError("invalid early report layout")
    if layout.get("mathlib") != mathlib:
        return {}, {}

    shards, selections, selected = {}, {}, set()
    for group, row in layout["groups"].items():
        members = row["members"]
        if not isinstance(members, dict) or not members:
            raise ValueError("invalid early report members")
        matches = {name for name in wanted & members.keys() if targets[name]["key"] == members[name]}
        if not matches:
            continue
        if not all(NAME.fullmatch(name) and valid_digest(key) for name, key in members.items()):
            raise ValueError("invalid early report input map")
        member_targets = {name: {"key": key} for name, key in members.items()}
        fingerprint = shard_fingerprint(mathlib, member_targets, members, kind="report")
        asset = f"early-report-{fingerprint}.tar.gz"
        if row["fingerprint"] != fingerprint or row["asset"] != asset:
            raise ValueError("early report fingerprint or asset differs from its input map")
        if matches & selected:
            raise ValueError("a requested report belongs to multiple early shards")
        shards[group] = dict(asset=asset, key=asset, artifact_kind="report",
                             fingerprint=fingerprint, members=sorted(members))
        selections[group] = matches
        selected.update(matches)
    return shards, selections


def report_candidates(remote, plan):
    """Select addresses from one catalog per Release, without opening any asset."""
    version = plan["version"]
    source = TAG.fullmatch(version)[1]
    check_tag(remote, version, source)
    wanted = {row["asset"]: group for group, row in plan["shards"].items()}
    rows, conflicts = {}, set()
    for tag, assets in remote.candidates(plan):
        names = wanted.keys() & assets.keys()
        if names and tag != version:
            try:
                check_tag(remote, tag, source)
            except READ_ERRORS as error:
                warn(tag, error)
                continue
        for name in names:
            asset = assets[name]
            group = wanted[name]
            digest = asset.get("digest")
            size = asset.get("size")
            if (asset.get("state") != "uploaded" or type(size) is not int or size < 75
                    or not isinstance(digest, str) or not digest.startswith("sha256:")
                    or not valid_digest(digest[7:])):
                continue
            row = dict(plan["shards"][group], version=tag, bytes=size, sha256=digest[7:])
            previous = rows.setdefault(group, row)
            if (previous["sha256"], previous["bytes"]) != (row["sha256"], size):
                conflicts.add(group)
    for group in conflicts:
        del rows[group]
        warn(group, ValueError("conflicting early report addresses"))
    return rows


def verified_reports(root, remote, plan, modules, members_by_group, destination=None):
    """Verify each physical tag and its archive. A publisher retry can discard the installed copies."""
    restored = set()
    for group, row in report_candidates(remote, plan).items():
        try:
            with tempfile.TemporaryDirectory() as directory:
                archive = Path(directory) / "report.tar.gz"
                remote.download(row, archive)
                with archive.open("rb") as payload:
                    header = payload.read(75)
                # pack_shard writes the 64-byte input fingerprint as the gzip FNAME.
                fingerprint = plan["shards"][group]["fingerprint"]
                if header[:4] != b"\x1f\x8b\x08\x08" or header[10:] != fingerprint.encode("ascii") + b"\x00":
                    raise ValueError("embedded report fingerprint differs from its input map")
                members = members_by_group[group]
                restored.update(restore_shard(archive, row, members, modules, destination or Path(directory) / "check",
                                              root=root, kind="report"))
        except READ_ERRORS as error:
            warn(f"shard {row['asset']}", error)
    return restored


def restore_version(root, remote, version, tip, mathlib, modules, targets, wanted, restored, *, lineage=None):
    layout = remote.publication_layout(version, LAYOUT)
    if layout is None:
        return False
    source = TAG.fullmatch(version)[1]
    shards, selections = matching_groups(layout, source, mathlib, wanted, targets)
    if not shards:
        return False
    if source != tip and (lineage is None or source not in lineage):
        deadline = time.monotonic() + remaining(remote.deadline)
        ancestors = first_parents(tip, source, api=remote.api, deadline=deadline)
        if lineage is not None:
            lineage.update(ancestors)
            lineage.add(source)
    plan = dict(kind="report", version=version, mathlib=mathlib, shards=shards, source_only=True)
    hits = verified_reports(root, remote, plan, modules, selections, root / PROJECT_BUILD)
    restored.update(hits)
    return bool(hits)


def local_report_present(destination, name):
    paths = report_paths(name)
    return (not has_unsafe_parent(destination, paths[0])
            and all((destination / path).is_file() and not (destination / path).is_symlink() for path in paths))


def restore(root, requested):
    result = dict(requested=0, already_present=0, restored=0, missed=0, versions=[])
    if not requested:
        return result
    restored = set()
    try:
        roots = set(requested)
        modules, targets = checkout_targets(root, kind="report", requested=requested, restore_only=True,
                                            scope_roots=roots)
        graph = {name: row["deps"] for name, row in targets.items()}
        scope = import_closure(graph, roots & targets.keys())
        reports = {name for name in scope if modules[name].report}
        present = {name for name in reports if local_report_present(root / PROJECT_BUILD, name)}
        result.update(requested=len(reports), already_present=len(present))
        wanted = {name for name in reports - present if targets[name]["key"]}
        if wanted:
            mathlib, _ = publication_mathlib(root)
            remote = Remote(root, time.monotonic() + READ_SECONDS, kind="report")
            tip = protected_tip(remote)
            lineage = {tip}
            for version in islice(versions(remote, tip, lineage), MAX_VERSIONS):
                try:
                    if restore_version(root, remote, version, tip, mathlib, modules, targets, wanted, restored,
                                       lineage=lineage):
                        result["versions"].append(version)
                except READ_ERRORS as error:
                    warn(version, error)
                wanted.difference_update(restored)
                if not wanted:
                    break
    except READ_ERRORS as error:
        warn("lookup unavailable", error)
    result["restored"] = len(restored)
    result["missed"] = result["requested"] - result["already_present"] - result["restored"]
    if restored:
        result["restored_module_names"] = sorted(restored)
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets-file", required=True, type=Path)
    args = parser.parse_args(argv)
    print(json.dumps(restore(ROOT, args.targets_file.read_text().split()), separators=(",", ":")))


if __name__ == "__main__":
    main()
