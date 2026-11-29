"""Populate module Actions Cache entries from a pinned unfinished report Release."""

import argparse
import os
from pathlib import Path
import tempfile

import report_progress as progress
from restore_report_progress import matching_groups, restore_owner_reports, verified_reports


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
            verified.update(verified_reports(root, remote, plan, modules, selections, verified_shard=cache))
    return len(verified)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True)
    args = parser.parse_args()
    print(f"Verified {backfill(progress.ROOT, args.source)} previously published module reports.", flush=True)
