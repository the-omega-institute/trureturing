"""Recover complete compiler-shaped report units from verified CI and Release inputs."""

import argparse
import os
from pathlib import Path
import tempfile

import report_backlog
import report_progress as progress
from lean_module_remote import COMPILER_PLAN
from restore_report_progress import check_tag, matching_groups, restore_actions, restore_owner_reports, verified_reports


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


def backfill_units(root, source, reports, compiler, plan, modules, targets, owners, legacy):
    bridge = os.environ["LEAN_REPORT_CACHE_BRIDGE"]
    progress.check_inputs(root, source, plan, inventory=(modules, targets))
    expected = {key for key, row in plan["compiler_dag"]["units"].items()
                if any("report_inputs" in targets[n] for n in row["members"])}
    if not expected:
        return 0
    receipts = {}
    reader = progress.ReportCompilerInputs(root)
    progress.current_compilers(dict(plan, source_only=True), reader, unit_receipts=receipts)
    if expected - receipts.keys():
        reader.snapshot()
        receipts.clear()
        progress.current_compilers(dict(plan, source_only=True), reader, unit_receipts=receipts)
    version = reports.version(source)
    official = reports.published(version)
    if official and expected - receipts.keys():
        raise RuntimeError("Published Report backfill is missing compiler unit receipts")
    fact_graph = progress.report_units.producer_fact_graph(root, targets)
    units = progress.compiler_report_units(plan, targets, receipts, fact_keys=fact_graph[0])
    if not units:
        return 0
    addresses = progress.cached_report_addresses(reports, {key: u["id"] for key, u in units.items()}, units=True)
    missing = {k: u for k, u in units.items() if k not in addresses}
    def publish(written):
        present = set(reports._report_unit_listing[2])
        present.update(units[k]["id"] for k in written)
        if not progress.report_units.publish_catalog(root, bridge, source, plan["mathlib"], units, targets,
                                                    present=present, fact_keys=fact_graph[0], planned=plan["compiler_dag"]["units"]):
            raise RuntimeError("Report backfill could not confirm the protected unit catalog")

    if not missing:
        publish(set())
        return 0
    wanted = {n for u in missing.values() for n in u["members"]}
    restored = set()
    if official:
        parent = compiler.published(compiler.version(source))
        if not parent or parent["source"] != source or official["source"] != source:
            raise ValueError("backfill requires the same published compiler source")
        progress.validate_report_pair(official, parent)

    def recover_reports(names):
        recovered = set()
        if official:
            progress.restore_artifacts(root, modules, targets, official, names, reports, root / progress.PROJECT_BUILD,
                                       "report", restored=recovered)
        else:
            if owners:
                restore_owner_reports(root, reports, version, owners, source, plan["mathlib"], modules, targets,
                                      names, recovered, destination=root / progress.PROJECT_BUILD)
            if legacy and names - recovered:
                rows, selections = matching_groups(legacy, source, plan["mathlib"], names - recovered, targets)
                scoped = dict(kind="report", version=version, mathlib=plan["mathlib"], shards=rows, source_only=True)
                recovered.update(verified_reports(root, reports, scoped, modules, selections, root / progress.PROJECT_BUILD))
                if recovered:
                    migrate_legacy_reports(root, reports, source, legacy, modules, targets, recovered)
        if remaining := names - recovered:
            recovered.update(restore_actions(root, plan["mathlib"], modules, targets, remaining, bridge))
        return recovered

    restored.update(recover_reports(wanted))
    unit_addresses = {units[k]["id"]: address for k, address in addresses.items()}

    with tempfile.TemporaryDirectory(prefix="report-backfill-parent-units-") as directory:
        downloads = (Path(directory), {})
        def restore_parent_units(names):
            return progress.report_units.restore_units(root, bridge, units, modules, names, addresses=unit_addresses,
                                                      trusted_report_cache=True, downloads=downloads)

        prepared = progress.report_units.compose_unit_facts(root, missing, fact_graph, restored,
                                                            restore_parent_units, recover_reports)
    written = progress.report_units.save_units(root, bridge, source, modules, missing, restored, prepared_facts=prepared)
    complete = {key for key, u in missing.items()
                if set(u["members"]) <= restored and u.get("facts", {}).keys() <= prepared}
    if written != complete or (official and complete != missing.keys()):
        raise RuntimeError("Report unit backfill has unconfirmed units; retry the same protected source")
    publish(written)
    print(f"Backfill confirmed {len(written)} new units, {len(addresses)} already present, "
          f"{len(missing) - len(written)} waiting for reports.", flush=True)
    return sum(len(units[key]["members"]) for key in written)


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
    compiler = progress.Remote(root)
    compiler_plan = compiler.publication_layout(compiler.version(source), COMPILER_PLAN)
    if not compiler_plan and layout is None and owners is None:
        return 0
    mathlib, _ = progress.publication_mathlib(root)
    modules, targets = progress.checkout_targets(root, kind="report")
    if compiler_plan and compiler_plan.get("compiler_dag", {}).get("coherent"):
        return backfill_units(root, source, remote, compiler, compiler_plan, modules, targets, owners, layout)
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
