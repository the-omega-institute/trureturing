"""Recover a protected report worker's exact assignment before preparing compiler dependencies."""

from contextlib import ExitStack
from itertools import batched
import json
import os
from pathlib import Path
import subprocess

import report_progress as progress
from lean_artifact_inventory import Module
from lean_release_index import safe_path
from report_cache_facts import fact_key, producer_pin
from restore_report_progress import check_tag, matching_groups, restore_actions, verified_reports


def assigned_fact_graph(root, writes, targets, assigned):
    keys = {n: value for unit in writes for n, value in unit.get("facts", {}).items()}
    producer = producer_pin(root)
    if runtime := os.environ.get("TRURETURING_REPORT_ASSIGNED_FACTS"):
        request = [producer, keys, {n: targets[n]["key"] for n in keys}, {n: assigned.get(n) for n in keys}]
        result = subprocess.run([runtime, "report-assigned-facts"], input=json.dumps(request).encode(),
                                stdout=subprocess.PIPE)
        if result.returncode:
            raise ValueError("Report fact assignment differs from its protected input")
        verified, parents = json.loads(result.stdout)
        return verified, {n: set(deps) for n, deps in parents.items()}
    parents = {}
    for name in list(keys):
        deps = assigned.get(name)
        if (not isinstance(deps, dict) or name in deps or any(
                not progress.NAME.fullmatch(p) or not progress.valid_digest(key) for p, key in deps.items())
                or fact_key(producer, name, targets[name]["key"], deps) != keys[name]):
            raise ValueError("Report fact assignment differs from its protected input")
        for parent, value in deps.items():
            if keys.setdefault(parent, value) != value:
                raise ValueError("inconsistent parent input in Report fact assignment")
        parents[name] = set(deps)
    return keys, parents


def worker_inputs(root, execution, compiler, source, parent, lane, reports):
    layout = execution["layout"]
    mathlib, version = layout.get("mathlib"), layout.get("mathlib_version")
    if (not isinstance(source, str) or layout.get("schema") != progress.SCHEMA_PROGRESS
            or layout.get("layout_kind") != "compiler-owners" or layout.get("source") != source
            or compiler.get("schema") != progress.SCHEMA or compiler.get("kind") != "compiler"
            or compiler.get("source") != source or compiler.get("version") != "lean-modules-" + source
            or (compiler.get("mathlib"), compiler.get("mathlib_version")) != (mathlib, version)
            or execution["parent"] != parent or type(lane) is not int or len(execution["lanes"]) > 64
            or not progress.publication_matches(root, source, dict(layout, lanes=execution["lanes"]), lane=lane)):
        raise ValueError("report reuse differs from the protected assignment")
    tag = reports.version(source)
    check_tag(reports, tag, source)
    if not reports.matches_publication_layout(tag, progress.OWNER_LAYOUT, layout):
        raise ValueError("report reuse differs from its durable source layout")
    scope = execution["lanes"][lane]
    names = set(scope["modules"])
    keys = {n: key for row in layout["groups"].values() for n, key in row["members"].items() if n in names}
    if not names or names != keys.keys() or len(names) != len(scope["modules"]):
        raise ValueError("report reuse requires exact assigned module keys")
    targets, modules = {}, {}
    for n, key in keys.items():
        if not progress.NAME.fullmatch(n) or not progress.valid_digest(key) or n not in compiler["targets"]:
            raise ValueError("invalid report module in the protected assignment")
        source_path, build_path, utility = execution["reuse"]["modules"][n]
        build = Path(".") if build_path == "." else Path(safe_path(build_path))
        modules[n] = Module("", Path(safe_path(source_path)), build, report=True, report_utility=utility)
        targets[n] = {"key": key}

    shards = {g: execution["reuse"]["shards"][g] for g in scope["owners"]}
    assigned = set()
    for group, row in shards.items():
        members = set(row["members"])
        compiler_key = row["key"].removesuffix("-report")
        accepted_keys = (f"{version}-{group}.tar.gz", f"{mathlib}-{group}.tar.gz", f"{mathlib}-{group}")
        if (compiler_key not in accepted_keys or not progress.NAME.fullmatch(group) or not members or not members <= names or assigned & members
                or row != progress.shard_row(mathlib, version, targets, group, members, kind="report",
                                             compiler_key=compiler_key)):
            raise ValueError("report physical owner differs from the protected assignment")
        assigned.update(members)
    cached = execution["reuse"]["cached"]
    selected = names.intersection(cached)
    # Earlier owners supplied module names without their protected cache addresses.
    if isinstance(cached, dict):
        selected = {n: cached[n] for n in selected}
    plan = dict(kind="report", version=tag, mathlib=mathlib, source_only=True, shards=shards)
    if "units" in execution["reuse"]:
        all_keys = {n: {"key": value} for row in layout["groups"].values() for n, value in row["members"].items()}
        sources = {}
        for group in scope.get("source_shards", ()):
            row = execution["reuse"]["shards"][group]
            compiler_key = row["key"].removesuffix("-report")
            if (not progress.NAME.fullmatch(group) or not names.intersection(row["members"])
                    or row != progress.shard_row(mathlib, version, all_keys, group, row["members"],
                                                 kind="report", compiler_key=compiler_key)):
                raise ValueError("published Report shard differs from protected input keys")
            sources[group] = row
        plan["source_shards"] = sources
        units = {}
        for key in set(scope["unit_ids"]) | set(scope["read_units"]):
            unit = execution["reuse"]["units"][key]
            planned = compiler["compiler_dag"]["units"][key]["members"]
            members = sorted(set(planned).intersection(all_keys))
            expected = progress.report_units.unit_row(key, unit["compiler_receipt"], mathlib, all_keys, members,
                                                     facts=unit.get("facts"))
            if (unit != expected or (key in scope["unit_ids"] and
                    (scope["unit_ids"][key] != unit["id"] or not set(members) <= names))):
                raise ValueError("report unit differs from its protected compiler assignment")
            units[key] = unit
        plan["report_units"] = units
        if "fact_parents" in execution["reuse"]:
            writes = (units[key] for key in scope["unit_ids"])
            plan["fact_graph"] = assigned_fact_graph(root, writes, targets, execution["reuse"]["fact_parents"])
    return scope, modules, targets, plan, selected


def reuse_compiler_lane(root, scope, modules, targets, plan, reports, compiler, bridge, checkpoint):
    units = plan["report_units"]
    names = set(scope["modules"])
    reads = {key: units[key] for key in scope["read_units"]}
    restored = progress.report_units.restore_units(root, bridge, reads, modules, names, addresses=scope["addresses"],
                                                  trusted_report_cache=True)
    confirmed = set(restored)
    restored.update(progress.report_units.restore_source_shards(root, reports, plan, plan["source_shards"],
                                                                modules, names - restored))
    members = {key: set(row["members"]) for key, row in plan["shards"].items()}
    published = set()
    if members:
        def remember(key, archive, row, installed):
            published.add(key)
        restored.update(verified_reports(root, reports, plan, modules, members, root / progress.PROJECT_BUILD,
                                         verified_shard=remember))
    previous = names.intersection(scope["previous"]) - restored
    base = progress.seed_published_reports(root, plan["mathlib"], modules, targets, previous,
                                           reports, compiler, restored) if previous else None
    legacy = names.intersection(scope["legacy"]) - restored
    if legacy and (old := reports.publication_layout(plan["version"], progress.LAYOUT)):
        source = progress.TAG.fullmatch(plan["version"])[1]
        rows, selections = matching_groups(old, source, plan["mathlib"], legacy, targets)
        restored.update(verified_reports(root, reports, dict(plan, shards=rows), modules, selections,
                                         root / progress.PROJECT_BUILD))
    pending_groups = [g for g in members.keys() - published if members[g] <= restored]
    if pending_groups:
        published.update(progress.publish_groups(root, modules, targets, reports, plan, pending_groups,
                                                 {}, base, ready_reports=restored))
    writes = {key: units[key] for key in scope["unit_ids"]}
    source = progress.TAG.fullmatch(plan["version"])[1]
    prepared = progress.report_units.compose_unit_facts(root, writes, plan.get("fact_graph"), restored)
    saved = progress.report_units.save_units(root, bridge, source, modules, writes, restored, prepared_facts=prepared)
    confirmed.update(n for key in saved for n in units[key]["members"])
    complete = saved == writes.keys() and published == members.keys()
    if restored and checkpoint is not None and not complete:
        pending = checkpoint.with_suffix(".tmp")
        progress.write(pending, dict(version=plan["version"], modules={
            n: dict(key=targets[n]["key"], confirmed=n in confirmed, files=progress.local_report_hashes(root, n))
            for n in sorted(restored)}))
        pending.replace(checkpoint)
    print(f"Report reuse confirmed {len(saved)}/{len(writes)} units and "
          f"{len(published)}/{len(members)} physical shards.", flush=True)
    return complete


def reuse_reports(root, scope, modules, targets, plan, reports, compiler, bridge, *, cached=frozenset(), checkpoint=None):
    if "report_units" in plan:
        return reuse_compiler_lane(root, scope, modules, targets, plan, reports, compiler, bridge, checkpoint)
    names = set(scope["modules"])
    members = {g: set(row["members"]) for g, row in plan["shards"].items()}
    confirmed, restored, published = set(), set(), set()
    def get_cache(wanted, *, addresses=None):
        if wanted:
            try:
                hits = restore_actions(root, plan["mathlib"], modules, targets, wanted, bridge, addresses=addresses)
                confirmed.update(hits)
                restored.update(hits)
            except progress.REPORT_READ_ERRORS as error:
                print(f"Report cache lookup unavailable: {error}", flush=True)

    previous = names.intersection(scope["previous"])
    legacy = names.intersection(scope["legacy"])
    base = None
    def save_local_hits():
        if not restored or (names <= confirmed and published == members.keys()):
            return
        pending = checkpoint.with_suffix(".tmp")
        progress.write(pending, {"version": plan["version"], "modules": {
            name: {"key": targets[name]["key"], "confirmed": name in confirmed,
                   "files": progress.local_report_hashes(root, name)} for name in sorted(restored)
        }})
        pending.replace(checkpoint)

    with ExitStack() as resources:
        if checkpoint is not None:
            resources.callback(save_local_hits)
        cache = resources.enter_context(progress.report_cache_batch(plan, targets))
        def existing(group, archive, row, installed):
            if cache and (missing := installed - confirmed):
                confirmed.update(cache(group, archive, row, missing))
            published.add(group)

        assigned = cached if isinstance(cached, dict) else None
        if assigned is None:
            get_cache(cached)
        else:
            for batch in progress.batched(sorted(assigned), progress.REPORTS_PER_BUILD):
                get_cache(batch, addresses={n: assigned[n] for n in batch})
        if members:
            restored.update(verified_reports(root, reports, plan, modules, members,
                                             root / progress.PROJECT_BUILD, verified_shard=existing))
        copy = [g for g in members.keys() - published if members[g] <= previous]
        if previous - restored or copy:
            base, base_remote = progress.published_report_index(plan["mathlib"], reports, compiler)
            if base and base_remote is reports and copy:
                copied = progress.publish_groups(root, modules, targets, reports, plan, copy, {}, base,
                                                 cache_confirmed=confirmed, reuse_only=True)
                published.update(copied)
        pending = names - confirmed - restored
        get_cache(pending if assigned is not None else pending - cached)
        if legacy - restored - confirmed:
            layout = reports.publication_layout(plan["version"], progress.LAYOUT)
            if layout:
                source = progress.TAG.fullmatch(plan["version"])[1]
                rows, selections = matching_groups(layout, source, plan["mathlib"], legacy - restored - confirmed, targets)
                restored.update(verified_reports(root, reports, dict(plan, shards=rows), modules, selections,
                                                 root / progress.PROJECT_BUILD))
        if base and previous - confirmed - restored:
            progress.restore_artifacts(root, modules, targets, base, previous - confirmed - restored,
                                       base_remote, root / progress.PROJECT_BUILD, "report", restored=restored)
        for group in sorted(members.keys() - published):
            if members[group] <= restored:
                # Every input has already been installed and verified. No extraction is needed.
                saved = progress.publish_groups(root, modules, targets, reports, plan, [group], {}, None,
                                                ready_reports=members[group], cache_confirmed=confirmed)
                published.update(saved)
        for batch in batched(sorted(restored - confirmed) if cache else (), progress.REPORTS_PER_BUILD):
            confirmed.update(progress.cache_local_reports(root, modules, targets, batch, plan, cache))
    print(f"Report reuse confirmed {len(confirmed)}/{len(names)} exact module caches and "
          f"{len(published)}/{len(members)} assigned Release shards.", flush=True)
    return names <= confirmed and published == members.keys()


def main():
    progress.publisher("report")
    directory = Path(os.environ["RUNNER_TEMP"]) / "report-progress"
    execution = progress.read(directory / "report-plan.json")
    complete = False
    if "reuse" in execution:
        root = progress.ROOT
        compiler = progress.read(directory / "module-plan.json")
        run, attempt, lane = (int(os.environ[k]) for k in ("PARENT_RUN", "PARENT_ATTEMPT", "LANE"))
        reports = progress.Remote(root, kind="report", lane=lane, lanes=len(execution["lanes"]))
        compiler_remote = progress.Remote(root)
        scope, modules, targets, plan, cached = worker_inputs(root, execution, compiler, os.environ["SOURCE"],
                                                      dict(run=run, attempt=attempt), lane, reports)
        if progress.compiler_status(compiler_remote, compiler, run, attempt) in ("success", "published"):
            complete = True
        else:
            try:
                complete = reuse_reports(root, scope, modules, targets, plan, reports, compiler_remote,
                                         os.environ["LEAN_REPORT_CACHE_BRIDGE"], cached=cached,
                                         checkpoint=Path(os.environ["RUNNER_TEMP"]) / progress.REUSE_CHECKPOINT)
            except progress.REPORT_READ_ERRORS as error:
                print(f"Report reuse incomplete; continuing with source-pinned setup: {error}", flush=True)
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        print("complete=" + str(complete).lower(), file=stream)


if __name__ == "__main__":
    main()
