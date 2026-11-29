"""Populate module Actions Cache entries from a pinned unfinished report Release."""

import argparse
import os
from pathlib import Path
import tempfile

import report_backlog
import report_progress as progress
from lean_module_remote import COMPILER_PLAN
from restore_report_progress import check_tag, matching_groups, restore_owner_reports, verified_reports


def migrate_legacy_reports(root, remote, source, layout, modules, targets, verified):
    """Publish complete physical groups using only reports verified from this source."""
    compiler = progress.Remote(root)
    version = compiler.version(source)
    check_tag(compiler, version, source)
    plan = compiler.publication_layout(version, COMPILER_PLAN)
    if plan is None:
        return
    progress.check_inputs(root, source, plan, inventory=(modules, targets))
    if not plan.get("compiler_dag", {}).get("coherent"):
        return
    # The original plan and run are immutable witnesses for the legacy members.
    # A different attempt can continue through the ordinary active publisher.
    if progress.digest(plan) != layout.get("compiler_plan_digest"):
        print("Legacy report migration pending: saved layout identifies a different compiler plan.", flush=True)
        return
    progress.check_layout(layout, plan, targets)
    parent = layout["compiler_parent"]
    run, attempt = parent["run"], parent["attempt"]
    origin = compiler.api(f"actions/runs/{run}/attempts/{attempt}")
    if (not report_backlog.compiler_origin(origin) or (origin["id"], origin["run_attempt"]) != (run, attempt)
            or report_backlog.recorded_parent_source(run) != source):
        raise ValueError("legacy report migration requires its recorded protected compiler source")
    physical = compiler.confirmed(progress.matching(plan, plan["inherited"]))
    available = {n: row for row in physical.values() for n in row["members"]}
    available.update(progress.current_compilers(dict(plan, source_only=True), compiler, physical_rows=physical))
    rows = progress.paired_rows(plan, targets, physical, verified, available)
    complete = {g: row for g, row in rows.items() if set(row["members"]) <= verified}
    if not complete:
        return
    report_version = remote.version(source)
    check_tag(remote, report_version, source)
    progress.ensure_owner_layout(plan, targets, int(os.environ.get("LEAN_REPORT_WORKERS", "64")), remote, run, attempt)
    scoped = dict(kind="report", version=report_version, mathlib=plan["mathlib"], shards=complete, source_only=True)
    members = {g: set(row["members"]) for g, row in complete.items()}
    existing = verified_reports(root, remote, scoped, modules, members)
    with tempfile.TemporaryDirectory() as directory:
        for group, row in complete.items():
            if members[group] <= existing:
                continue
            archive = Path(directory) / row["asset"]
            packed = progress.pack_shard(root, modules, members[group], archive, row["fingerprint"], kind="report")
            saved = remote.save(scoped, group, archive, dict(row, **packed, version=report_version))
            if (saved["bytes"], saved["sha256"]) != (packed["bytes"], packed["sha256"]):
                raise ValueError("saved canonical report differs from its verified archive")
            hits = verified_reports(root, remote, dict(scoped, shards={group: row}), modules, {group: members[group]})
            if hits != members[group]:
                raise ValueError("canonical report readback differs from its physical group: " + group)
            print(f'Migrated {len(hits)} verified reports to {saved["version"]}/{row["asset"]}, '
                  f'{saved["bytes"]} bytes, sha256 {saved["sha256"]}', flush=True)
            archive.unlink()


def backfill(root, source):
    progress.publisher("report")
    remote = progress.Remote(root, kind="report")
    version = remote.version(source)
    if not progress.TAG.fullmatch(version) or progress.checkout(root) != source:
        raise ValueError("report cache backfill requires the exact pinned checkout")
    if not os.environ.get("LEAN_REPORT_CACHE_BRIDGE"):
        raise ValueError("report cache backfill requires the Actions Cache transport")
    layout = remote.publication_layout(version, progress.LAYOUT)
    owners = remote.publication_layout(version, progress.OWNER_LAYOUT)
    if layout is None and owners is None:
        return 0
    mathlib, _ = progress.publication_mathlib(root)
    modules, targets = progress.checkout_targets(root, kind="report")
    wanted = {name for name, row in targets.items() if "report_inputs" in row}
    shards, selections = matching_groups(layout, source, mathlib, wanted, targets) if layout else ({}, {})
    plan = dict(kind="report", version=version, mathlib=mathlib, shards=shards, source_only=True)
    with progress.report_cache_batch(plan, targets) as cache:
        verified = set()
        if owners:
            with tempfile.TemporaryDirectory() as directory:
                restore_owner_reports(root, remote, version, owners, source, mathlib, modules, targets, wanted,
                                      verified, destination=Path(directory), verified_shard=cache)
        if selections:
            legacy = verified_reports(root, remote, plan, modules, selections, root / progress.PROJECT_BUILD,
                                      verified_shard=cache)
            if legacy:
                migrate_legacy_reports(root, remote, source, layout, modules, targets, legacy)
                verified.update(legacy)
    return len(verified)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True)
    args = parser.parse_args()
    print(f"Verified {backfill(progress.ROOT, args.source)} previously published module reports.", flush=True)
