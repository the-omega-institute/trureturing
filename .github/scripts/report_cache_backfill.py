"""Recover complete compiler-shaped report units from verified CI and Release inputs."""

import argparse
from itertools import batched
import json
import os
from pathlib import Path
import subprocess
import tempfile


import report_progress as progress
import lean_module_dag
from lean_module_remote import COMPILER_PLAN
import report_progress_origins as history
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
    reader = os.environ.get("TRURETURING_REPORT_COMPILER", "")
    if not Path(reader).is_absolute():
        raise ValueError("legacy report migration requires an absolute TRURETURING_REPORT_COMPILER path")
    origin = compiler.api(f"actions/runs/{run}/attempts/{attempt}")
    result = subprocess.run([reader, "verify-report-parent", source, str(run), str(attempt)],
                            input=json.dumps(origin), text=True, capture_output=True,
                            timeout=progress.host.remaining(compiler.deadline))
    if result.returncode:
        reason = result.stderr.strip() or f"exit {result.returncode}"
        raise ValueError(f"verify-report-parent failed for compiler run {run} attempt {attempt}: {reason}")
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


def inherited_unit_upgrades(root, bridge, compiler, plan, targets, fact_keys, *, reader=None):
    """Upgrade protected Report units only when every compiler member has the original output."""
    reader = reader or history.OriginReader(compiler, plan)
    seeds = plan["compiler_dag"].get("seeds", {})
    owners = seeds.get("owners", {})
    by_origin = {}
    for name, address in owners.items():
        seed = seeds["rows"][address]
        tag = progress.TAG.fullmatch(seed["version"])
        if name not in reader.native and seed.get("assembly") and tag and not tag[2] and tag[1] != plan["source"]:
            by_origin.setdefault(tag[1], {})[name] = address
    inherited = {}
    raw_by_origin = {}
    for origin, catalog in progress.report_units.read_historical_catalogs(root, bridge, plan["mathlib"], sorted(by_origin)):
        if not catalog["units"]:
            continue
        sources = by_origin[origin]
        owner = reader.plan(origin)
        if owner is None:
            continue
        bound = {n: {"key": value} for n, value in catalog["keys"].items()}
        origins = {}
        upgraded, raw = {}, {}
        for key, prior in catalog["units"].items():
            unit = owner["compiler_dag"]["units"].get(key)
            if unit is None or key in plan["compiler_dag"]["units"]:
                continue
            members = unit["members"]
            if any(n not in sources or n not in seeds["rows"][sources[n]]["members"]
                   or owner["targets"][n]["key"] != plan["targets"][n]["key"] for n in members):
                continue
            names = sorted(n for n in members if "report_inputs" in targets[n])
            if (not names or names != prior["members"]
                    or any(targets[n]["key"] != catalog["keys"][n] for n in names)):
                continue
            facts = {n: fact_keys[n] for n in names if n in fact_keys}
            if not facts:
                continue
            progress.report_units.validate_unit(key, prior, plan["mathlib"], bound)
            for address in {sources[n] for n in members} - origins.keys():
                origins[address] = reader.origins(owner, seeds["rows"][address])
            if any(origins[sources[n]].get(key) != prior["compiler_receipt"] for n in members):
                continue
            upgraded[key] = progress.report_units.unit_row(key, prior["compiler_receipt"], plan["mathlib"],
                                                           targets, names, facts=facts)
            raw[prior["id"]] = prior
        if upgraded:
            inherited[origin] = upgraded
            raw_by_origin[origin] = raw
        print(f"Inherited Report source {origin}: {len(upgraded)} matching whole units, "
              f"{len(origins)} compiler assembly manifests.", flush=True)
    # Preserve origin precedence when the modern catalogs arrive before the legacy catalogs.
    raw = {key: row for origin in sorted(raw_by_origin) for key, row in raw_by_origin[origin].items()}
    return dict(sorted(inherited.items())), raw


def recovery_catalog(root, bridge, source, reports, mathlib):
    # The publisher lock covers the read of the latest catalog and every subsequent batch.
    latest = progress.report_units.read_catalog(root, bridge, mathlib, for_publication=True)
    shared = reports.marker_source() == source
    if shared and latest and latest["source"] != source:
        comparison = reports.api(f"compare/{latest['source']}...{source}?per_page=1")
        shared = comparison["merge_base_commit"]["sha"] == latest["source"]
    if shared:
        return {"catalog": latest}
    prior = progress.report_units.read_catalog(root, bridge, mathlib, source=source, for_publication=True)
    return {"catalog": prior, "source_only": True}


class ReportArchiveReader:
    """Reuse immutable physical Reports across backfill batches under the tool pin's disk budget."""

    def __init__(self, remote, directory):
        self.remote = remote
        self.archives = lean_module_dag.SeedShardArchives(directory)

    def download(self, row, path):
        transport = "local"
        def download(row, scratch):
            nonlocal transport
            transport = self.remote.download(row, scratch)
        archive = self.archives.get(row, download, path)
        if archive != path:
            os.link(archive, path)
        return transport


def backfill_units(root, source, reports, compiler, plan, modules, targets, owners, legacy, *, archive_reader=None):
    bridge = os.environ["LEAN_REPORT_CACHE_BRIDGE"]
    progress.check_inputs(root, source, plan, inventory=(modules, targets))
    expected = {key for key, row in plan["compiler_dag"]["units"].items()
                if any("report_inputs" in targets[n] for n in row["members"])}
    receipts = {}
    reader = progress.ReportCompilerInputs(root)
    if expected:
        progress.current_compilers(dict(plan, source_only=True), reader, unit_receipts=receipts)
    if expected - receipts.keys():
        reader.snapshot()
        receipts.clear()
        progress.current_compilers(dict(plan, source_only=True), reader, unit_receipts=receipts)
    version = reports.version(source)
    official = reports.published(version)
    exact = os.environ.get("REPORT_PUBLISHED_BACKFILL") == "true"
    if exact and not official:
        raise ValueError("exact Report backfill requires a published Report")
    if official and expected - receipts.keys():
        raise RuntimeError("Published Report backfill is missing compiler unit receipts")
    fact_graph = progress.report_units.producer_fact_graph(root, targets)
    native = progress.compiler_report_units(plan, targets, receipts, fact_keys=fact_graph[0])
    inherited, raw = {}, {}
    history_reader = history.OriginReader(compiler, plan)
    catalog_state = recovery_catalog(root, bridge, source, reports, plan["mathlib"]) if exact else {}
    confirmed = set()
    if official and fact_graph[0]:
        inherited, raw = inherited_unit_upgrades(root, bridge, compiler, plan, targets, fact_graph[0], reader=history_reader)
    checked_publication = False
    from_official = set()
    raw_on_disk = set()
    parent_units = {}

    def cached_unit_addresses(keys):
        return progress.cached_report_addresses(reports, keys, units=True, read_page=reports.retry_metadata_get)

    def recover_units(units, upgrades, raw, *, official_only=False, addresses=None):
        nonlocal checked_publication
        parent_units.update(units)
        if not units:
            return 0
        if addresses is None:
            addresses = cached_unit_addresses({key: u["id"] for key, u in units.items()})
        present = dict(reports._report_unit_listing[2])
        missing = {k: u for k, u in units.items() if k not in addresses}

        def publish(written):
            confirmed.update(units[k]["id"] for k in written)
            live = set(present) | confirmed
            if not progress.report_units.publish_catalog(root, bridge, source, plan["mathlib"], native, targets,
                                                        present=live, fact_keys=fact_graph[0], planned=plan["compiler_dag"]["units"],
                                                        upgrades=upgrades, state=catalog_state):
                raise RuntimeError("Report backfill could not confirm the protected unit catalog")

        if not missing:
            publish(set())
            return 0
        if official and not checked_publication:
            parent = compiler.published(compiler.version(source))
            if not parent or parent["source"] != source or official["source"] != source:
                raise ValueError("backfill requires the same published compiler source")
            progress.validate_report_pair(official, parent)
            checked_publication = True
        wanted = {n for u in missing.values() for n in u["members"]}
        restored = set(wanted & (from_official if official_only else raw_on_disk))

        def recover_reports(names):
            recovered = names & (from_official if official_only else raw_on_disk)
            if official and (needed := names - recovered):
                loaded = set()
                progress.restore_artifacts(root, modules, targets, official, needed, archive_reader or reports,
                                           root / progress.PROJECT_BUILD, "report", restored=loaded)
                from_official.update(loaded)
                recovered.update(loaded)
            elif not official:
                if owners:
                    restore_owner_reports(root, reports, version, owners, source, plan["mathlib"], modules, targets,
                                          names, recovered, destination=root / progress.PROJECT_BUILD)
                if legacy and names - recovered:
                    rows, selections = matching_groups(legacy, source, plan["mathlib"], names - recovered, targets)
                    scoped = dict(kind="report", version=version, mathlib=plan["mathlib"], shards=rows, source_only=True)
                    recovered.update(verified_reports(root, reports, scoped, modules, selections, root / progress.PROJECT_BUILD))
                    if recovered:
                        migrate_legacy_reports(root, reports, source, legacy, modules, targets, recovered)
            if not official_only and (remaining := names - recovered):
                recovered.update(restore_actions(root, plan["mathlib"], modules, targets, remaining, bridge))
            raw_on_disk.update(recovered)
            return recovered

        unit_addresses = {row["id"]: present[row["id"]] for row in parent_units.values() if row["id"] in present}
        unit_addresses.update((units[k]["id"], address) for k, address in addresses.items())

        with tempfile.TemporaryDirectory(prefix="report-backfill-parent-units-") as directory:
            downloads = (Path(directory), {})
            def restore_parent_units(names):
                return progress.report_units.restore_units(root, bridge, parent_units, modules, names, addresses=unit_addresses,
                                                          trusted_report_cache=True, downloads=downloads)

            if raw and (remaining := wanted - restored):
                restored.update(progress.report_units.restore_units(root, bridge, raw, modules, remaining, addresses=present,
                                                                    trusted_report_cache=True, downloads=downloads))
            raw_on_disk.update(restored)
            if remaining := wanted - restored:
                restored.update(recover_reports(remaining))
            prepared = progress.report_units.compose_unit_facts(root, missing, fact_graph, restored,
                                                                restore_parent_units, recover_reports)
        backfill = progress.report_units.backfill_plan(missing, restored, prepared)
        written = progress.report_units.save_units(root, bridge, source, modules, missing, restored,
                                                   prepared_facts=prepared, backfill=backfill)
        if backfill is not None and backfill["expected"] is not None:
            keys = list(missing)
            complete = {keys[i] for i in backfill["expected"]}
        else:
            # Older publishers and rows replayed by the Python writer need the original check.
            complete = {key for key, u in missing.items()
                        if set(u["members"]) <= restored and u.get("facts", {}).keys() <= prepared}
        if written != complete or (official and complete != missing.keys()):
            if written or addresses:
                publish(written)
            raise RuntimeError("Report unit backfill has unconfirmed units; retry the same protected source")
        publish(written)
        print(f"Backfill confirmed {len(written)} new units, {len(addresses)} already present, "
              f"{len(missing) - len(written)} waiting for reports.", flush=True)
        return sum(len(units[key]["members"]) for key in written)

    known = {**native, **{k: v for rows in inherited.values() for k, v in rows.items()}}
    parent_units.update(known)

    def recover_known(keys):
        # Reconcile an already live prefix together on retry, then make each upload
        # batch discoverable before preparing the next batch of raw Reports and facts.
        selected = {k: known[k] for k in keys}
        if len(selected) <= 16:
            return recover_units(selected, inherited, raw)
        addresses = cached_unit_addresses({k: u["id"] for k, u in selected.items()})
        count = recover_units({k: selected.pop(k) for k in addresses}, inherited, raw, addresses=addresses)
        for batch in batched(selected, 16):
            count += recover_units({k: selected[k] for k in batch}, inherited, raw)
        return count

    demand = history.content_roots(root, plan) & fact_graph[0].keys() if official and fact_graph[0] else set()
    if not demand:
        return recover_known(known)
    catalog = catalog_state.get("catalog")
    if "catalog" not in catalog_state:
        catalog = progress.report_units.read_catalog(root, bridge, plan["mathlib"], for_publication=True)
        catalog_state["catalog"] = catalog
    if catalog:
        rows = {u["id"]: u for _, group in progress.report_units.catalog_groups(catalog) for u in group.values()
                if demand.intersection(u.get("facts", {}))}
        available = cached_unit_addresses({k: k for k in rows})
        for address in available:
            demand.difference_update(n for n, key in rows[address]["facts"].items() if fact_graph[0].get(n) == key)
    priority = {k for k, u in known.items() if demand.intersection(u.get("facts", {}))}
    count = recover_known(sorted(priority))
    covered = {n for u in known.values() for n in u.get("facts", {})}
    for batch in batched(sorted(demand - covered), 16):
        groups = history.demanded_units(history_reader, set(batch), targets, fact_graph[0], covered)
        rows = {k: u for group in groups.values() for k, u in group.items()}
        if rows:
            count += recover_units(rows, groups, {}, official_only=True)
            covered.update(n for u in rows.values() for n in u["facts"])
    print(f"Report origin recovery: {len(demand)} explicit roots after live fact hits, "
          f"{len(history_reader.plans)} historical plans, {len(history_reader.headers)} distinct assemblies, "
          f"{len(history_reader.resolved)} distinct member lookups.", flush=True)
    remaining = (k for k in known if k not in priority)
    return count + recover_known(remaining)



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
    coherent = compiler_plan and compiler_plan.get("compiler_dag", {}).get("coherent")
    if os.environ.get("REPORT_PUBLISHED_BACKFILL") == "true" and not coherent:
        raise ValueError("exact Report unit backfill requires a coherent compiler plan")
    if not compiler_plan and layout is None and owners is None:
        return 0
    if not coherent:
        mathlib, _ = progress.publication_mathlib(root)
    modules, targets = progress.checkout_targets(root, kind="report")
    if coherent:
        build = root / progress.PROJECT_BUILD
        build.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=build.parent) as directory:
            archives = ReportArchiveReader(remote, directory) if hasattr(lean_module_dag, "SeedShardArchives") else remote
            return backfill_units(root, source, remote, compiler, compiler_plan, modules, targets, owners, layout,
                                  archive_reader=archives)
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
