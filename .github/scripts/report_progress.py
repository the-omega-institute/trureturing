"""Publish independently ready report batches from one protected compiler source."""

import argparse
import codecs
from collections import defaultdict
from contextlib import contextmanager
from contextvars import ContextVar
from functools import cache
from graphlib import TopologicalSorter
from itertools import batched
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(os.environ.get("GITHUB_WORKSPACE") or Path(__file__).resolve().parents[2]).resolve()
if os.environ.get("TRURETURING_REPORT_TARGETS"):
    # The pinned readers on PYTHONPATH keep their runtime manifest in the package.
    sys.path.append(str(ROOT / "tools/scripts/worktree"))
else:
    sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))
if producer := os.environ.get("STRATALINT_LEAN_PRODUCER_DLL"):
    readers = Path(producer).parent.parent / "tools/scripts/worktree"
    if (readers / "lean_generation_facets.py").is_file():
        sys.path.insert(0, str(readers))

from lean_artifact_inventory import PROJECT_BUILD, import_closure, lean_artifact_paths, project_imports
import lean_cache_release as host
from lean_generation_checkpoints import publisher
from lean_generation_index import read
from lean_generation_plan import digest, file_digest, write
from lean_module_cache import (
    REPORT_READ_ERRORS, SCHEMA, assembly_plan, expanded, matching,
    shard_row as legacy_shard_row, validate_report_pair, work as publication_work,
)
from lean_module_dag import checked_receipts
from lean_module_remote import CAPACITY, TAG, CompilerCacheMiss, select_receipts
import report_progress_units as report_units
from report_progress_units import checkout_targets, select_units as compiler_report_units
from report_compiler_units import ReportCompilerInputs, ReportRemote as Remote
from lean_module_shards import NAME, pack_shard, report_paths
from lean_release_index import valid_digest
from restore_report_progress import _archive_checks, report_fingerprint, restore_artifacts


LAYOUT = "report-progress-v1.json"
REUSE_CHECKPOINT = "local-report-reuse.json"
OWNER_LAYOUT = "report-compiler-owners-v1.json"
SCHEMA_PROGRESS = "report-progress-v1"
PARENT = ".github/workflows/cache-release-publish.yml"
REPORTS_PER_GROUP = 16
REPORTS_PER_BUILD = 64
POLL_SECONDS = 30
ACTIVE_PROGRESS = ContextVar("report_worker_progress", default=None)


def shard_row(mathlib, mathlib_version, targets, name, members, *, kind=None, compiler_key=None):
    if kind == "report" and (runtime := os.environ.get("TRURETURING_REPORT_ROW")):
        request = [mathlib, compiler_key, [(n, targets[n]["key"]) for n in members]]
        row = _archive_checks(runtime)("report-row", request)
        if not isinstance(row, dict) or row.get("artifact_kind") != "report":
            raise ValueError("invalid report group or Actions key")
        return row
    return legacy_shard_row(mathlib, mathlib_version, targets, name, members, kind=kind, compiler_key=compiler_key)


def report_keys(targets):
    keys = {name: row["key"] for name, row in targets.items() if "report_inputs" in row}
    for name, key in keys.items():
        inputs = targets[name]["report_inputs"]
        if not valid_digest(key) or name not in inputs or not set(inputs) <= targets.keys():
            raise ValueError("invalid exact report inputs: " + name)
    return keys


# Reuse, backfill and historical publishers import these helpers through this module.
def checkout(root):
    from lean_compile_layers import checkout as read_checkout
    return read_checkout(root)


def publication_mathlib(root):
    from lean_cache import publication_mathlib as read_mathlib
    return read_mathlib(root)


def publication_matches(root, source, plan, *, lane=None):
    bounds = None if lane is None else [lane, len(plan["lanes"])]
    if runtime := os.environ.get("TRURETURING_REPORT_PUBLICATION"):
        request = [str(root), source, plan.get("mathlib"), plan.get("mathlib_version"), bounds]
        result = _archive_checks(runtime)("report-publication", request)
        return isinstance(result, str) and result == source
    # Historic publishers predate the native checkout and manifest reader.
    return (checkout(root) == source and publication_mathlib(root) == (plan.get("mathlib"), plan.get("mathlib_version"))
            and (lane is None or 0 <= lane < len(plan["lanes"])))


def check_inputs(root, source, compiler_plan, *, inventory=None):
    if not isinstance(source, str) or not re.fullmatch(r"[0-9a-f]{40}", source):
        raise ValueError("report checkout differs from its pinned source")
    if (compiler_plan.get("schema") != SCHEMA or compiler_plan.get("kind") != "compiler"
            or compiler_plan.get("source") != source or compiler_plan.get("version") != "lean-modules-" + source
            or not publication_matches(root, source, compiler_plan)):
        raise ValueError("compiler plan differs from the report checkout")
    modules, targets = inventory if inventory is not None else checkout_targets(root, kind="report")
    expected = {name: (row.get("compiler_input", row["key"]), row["deps"]) for name, row in targets.items()}
    actual = {name: (row["key"], row["deps"]) for name, row in compiler_plan["targets"].items()}
    if actual != expected:
        raise ValueError("compiler target inputs differ from the report checkout")
    return modules, targets


def compiler_prerequisites(plan):
    """Identify inputs that become available together in the physical checkpoint reader."""
    dag = plan.get("compiler_dag", {})
    targets = plan["targets"]
    masks = {}
    if dag.get("coherent"):
        units = dag["units"]
        # select_receipts requires every member of the unit, including across
        # physical splits, and a compatible receipt for every predecessor.
        unit_masks = {}
        for i, unit in enumerate(TopologicalSorter({k: u["deps"] for k, u in units.items()}).static_order()):
            mask = 1 << i
            for dep in units[unit]["deps"]:
                mask |= unit_masks[dep]
            unit_masks[unit] = mask
            masks.update(dict.fromkeys(units[unit]["members"], mask))
    else:
        # An unfinished legacy shard can split during publication. Only
        # inherited members have a common, already available readiness state.
        warm = {n for row in plan["inherited"].values() for n in row["members"]}
        masks = {name: 1 << i for i, name in enumerate(sorted(targets.keys() - warm))}
    graph = {name: row["deps"] for name, row in targets.items()}
    for name in TopologicalSorter(graph).static_order():
        mask = masks.get(name, 0)
        for dep in graph[name]:
            mask |= masks[dep]
        masks[name] = mask
    return masks


def make_layout(compiler_plan, targets, workers):
    if not 1 <= workers <= 256:
        raise ValueError("worker count must be within the Actions matrix limit")
    keys = report_keys(targets)
    masks = compiler_prerequisites(compiler_plan)
    by_shard = defaultdict(list)
    owners = {n: s for s, row in compiler_plan["shards"].items() for n in row["members"]}
    for name in sorted(keys):
        owner = compiler_plan["targets"][name]["shard"]
        if owners.get(name) != owner:
            raise ValueError("compiler shard disagrees with its target: " + name)
        mask = 0
        for dependency in targets[name]["report_inputs"]:
            mask |= masks[dependency]
        by_shard[owner, mask].append(name)

    groups = {}
    positions = defaultdict(int)
    # Allocate short, independent frontiers first. The first member gives a
    # stable tie-breaker across deserializations of the compiler DAG.
    for (owner, _), names in sorted(by_shard.items(), key=lambda pair: (pair[0][1].bit_count(), pair[1][0])):
        for members in batched(names, REPORTS_PER_GROUP):
            fingerprint = report_fingerprint(compiler_plan["mathlib"], targets, members)
            positions[owner] += 1
            name = f"{owner}-early-{positions[owner]}"
            groups[name] = {"members": {n: keys[n] for n in sorted(members)}, "fingerprint": fingerprint,
                            "asset": f"early-report-{fingerprint}.tar.gz"}

    lanes = [[] for _ in range(min(len(groups), workers))]
    loads = [0] * len(lanes)
    for name, row in groups.items():
        lane = min(range(len(lanes)), key=loads.__getitem__)
        lanes[lane].append(name)
        loads[lane] += len(row["members"])
    return {"schema": SCHEMA_PROGRESS, "source": compiler_plan["source"], "mathlib": compiler_plan["mathlib"],
            "compiler_plan_digest": digest(compiler_plan), "groups": groups, "lanes": lanes}


def owner_layout(compiler_plan, targets, workers):
    keys = report_keys(targets)
    groups = {}
    for owner, row in compiler_plan["shards"].items():
        members = {n: keys[n] for n in sorted(row["members"]) if n in keys}
        if any(compiler_plan["targets"][n]["shard"] != owner for n in members):
            raise ValueError("compiler owner differs from its target")
        if members:
            groups[owner] = {"members": members}
    if sum(len(row["members"]) for row in groups.values()) != len(keys):
        raise ValueError("compiler owners omit report targets")
    return dict(schema=SCHEMA_PROGRESS, layout_kind="compiler-owners", source=compiler_plan["source"],
                mathlib=compiler_plan["mathlib"], mathlib_version=compiler_plan["mathlib_version"],
                compiler_plan_digest=digest(compiler_plan), groups=groups, lanes=assign_groups(groups, set(), workers))


def check_layout(layout, compiler_plan, targets):
    # The saved digest identifies the attempt that first planned the reports.
    # Each attempt checks its own compiler targets and recomputes physical
    # readiness; the durable groups identify reports by their checkout keys.
    if (not isinstance(layout, dict) or layout.get("schema") != SCHEMA_PROGRESS
            or layout.get("source") != compiler_plan["source"] or layout.get("mathlib") != compiler_plan["mathlib"]
            or not valid_digest(layout.get("compiler_plan_digest"))):
        raise ValueError("invalid report progress source, mathlib or original compiler plan digest")
    parent = layout.get("compiler_parent")
    if (not isinstance(parent, dict) or parent.keys() != {"run", "attempt"}
            or any(type(value) is not int or value < 1 for value in parent.values())):
        raise ValueError("invalid recorded compiler run or attempt")
    groups = layout.get("groups")
    check_lanes(groups, layout.get("lanes"))
    remaining = report_keys(targets)
    for group, row in groups.items():
        members = row.get("members") if isinstance(row, dict) else None
        if not NAME.fullmatch(group) or not isinstance(members, dict) or not members:
            raise ValueError("invalid report progress group or membership")
        for name, key in members.items():
            if name not in remaining or remaining.pop(name) != key:
                raise ValueError("report group differs from the pinned inputs: " + name)
        if layout.get("layout_kind") == "compiler-owners":
            continue
        fingerprint = report_fingerprint(layout["mathlib"], targets, members)
        if row.get("fingerprint") != fingerprint or row.get("asset") != f"early-report-{fingerprint}.tar.gz":
            raise ValueError("report group differs from its fingerprint or asset: " + group)
    if remaining:
        raise ValueError("report groups omit pinned inputs: " + min(remaining))


def _lane_name(name):
    return type(name) is str and not re.search(r"[\ud800-\udfff]", name)


def check_lanes(groups, lanes):
    # Keep Python's short circuit and unhashable-name errors for malformed historical data.
    runtime = os.environ.get("TRURETURING_REPORT_LANES")
    if (runtime and type(groups) is dict and type(lanes) is list
            and all(_lane_name(name) for name in groups)
            and all(type(lane) is list and all(_lane_name(name) for name in lane) for lane in lanes)):
        result = _archive_checks(runtime)("report-lanes", [list(groups), lanes])
        if result == "admit":
            return
        if result == "layout":
            raise ValueError("invalid report progress groups or worker lanes")
        if result == "assignment":
            raise ValueError("report lanes must assign every group exactly once")
        raise ValueError("invalid report lane check response")
    if (not isinstance(groups, dict) or not isinstance(lanes, list) or len(lanes) > 256
            or any(not isinstance(lane, list) or not lane for lane in lanes)):
        raise ValueError("invalid report progress groups or worker lanes")
    assigned = [name for lane in lanes for name in lane]
    if len(assigned) != len(groups) or set(assigned) != groups.keys():
        raise ValueError("report lanes must assign every group exactly once")


def assign_groups(groups, ready, workers):
    """Give each lane ready work first, then balance the remaining reports."""
    runtime = os.environ.get("TRURETURING_REPORT_OWNER_LANES")
    if (runtime and type(ready) is set and not ready and type(workers) is int and workers > 0
            and type(groups) is dict and groups and all(_lane_name(name) for name in groups)):
        weights = {name: len(row["members"]) for name, row in groups.items()}
        count = min(workers, len(groups))
        lanes = _archive_checks(runtime)("report-owner-lanes", [count, weights])
        # Unlike saved layouts, this helper allows >256 lanes and zero weights.
        if (not isinstance(lanes, list) or len(lanes) != count
                or any(not isinstance(lane, list) for lane in lanes)
                or (all(weights.values()) and not all(lanes))):
            raise ValueError("invalid report owner lane response")
        assigned = [name for lane in lanes for name in lane]
        if (len(assigned) != len(groups) or not all(_lane_name(name) for name in assigned)
                or set(assigned) != groups.keys()):
            raise ValueError("invalid report owner lane response")
        return lanes
    lanes = [[] for _ in range(min(workers, len(groups)))]
    loads = [0] * len(lanes)
    for group in sorted(groups, key=lambda g: (g not in ready, -len(groups[g]["members"]), g)):
        lane = min(range(len(lanes)), key=loads.__getitem__)
        lanes[lane].append(group)
        loads[lane] += len(groups[group]["members"])
    return lanes


def release_asset_address(remote, version, name):
    # The source catalog may already have been refreshed while looking for new shards.
    now = time.monotonic()
    checks = getattr(remote, "_report_catalog_checks", {})
    refresh = now >= checks.get(version, 0)
    catalog = remote.catalog(version, refresh=refresh)
    if refresh:
        checks[version] = now + 300
        remote._report_catalog_checks = checks
    asset = catalog[1].get(name) if catalog else None
    if asset:
        return (version, name, asset["state"], asset["id"], asset.get("digest"), asset["size"])
    return None


def read_progress_layout(remote, version, name):
    address = release_asset_address(remote, version, name)
    layouts = getattr(remote, "_report_layouts", {})
    key = version, name
    if key not in layouts or layouts[key][0] != address:
        layouts[key] = (address, remote.publication_layout(version, name))
        remote._report_layouts = layouts
    return layouts[key][1]


def ensure_owner_layout(compiler_plan, targets, workers, remote, parent_run, parent_attempt):
    version = remote.version(compiler_plan["source"])
    filename = OWNER_LAYOUT
    layout = read_progress_layout(remote, version, filename)
    if layout is None:
        # The pinned tool normally reserves primary space for its own metadata.
        # Reserve this additional layout before matrix workers can write assets.
        _, assets = remote.catalog(version, create=True)
        if starter := assets.get(filename):
            if starter["state"] != "starter" or starter["size"] != 0 or starter["name"] != filename:
                raise ValueError("unexpected existing report progress metadata")
            url = f'https://api.github.com/repos/{host.REPO}/releases/assets/{starter["id"]}'
            with remote.http.request(url, method="DELETE"):
                pass
            _, assets = remote.catalog(version, refresh=True)
        if len(assets) >= CAPACITY:
            raise ValueError("primary report Release has no room for the progress layout")
        layout = owner_layout(compiler_plan, targets, workers)
        layout["compiler_parent"] = {"run": parent_run, "attempt": parent_attempt}
        remote.save_publication_layout(version, layout, filename)
        remote.catalog(version, refresh=True)
        if read_progress_layout(remote, version, filename) != layout:
            raise ValueError("primary report progress layout readback differs")
    else:
        check_layout(layout, compiler_plan, targets)
        if layout.get("layout_kind") != "compiler-owners" or layout["mathlib_version"] != compiler_plan["mathlib_version"]:
            raise ValueError("invalid report owner layout")
    return layout


def _address_row(row):
    # Encode integral JSON numbers losslessly across the local reader pipe.
    if not isinstance(row, dict) or "size_in_bytes" not in row:
        return row
    size = row["size_in_bytes"]
    integral = isinstance(size, int) or (isinstance(size, float) and size.is_integer())
    return dict(row, size_in_bytes=str(int(size)) if integral else None)


def cached_report_addresses(remote, keys, *, units=False, read_page=None):
    # The coordinator keeps its own read-only inventory between waves. New
    # addresses are newest first; periodically reconcile removals as well.
    if not keys:
        return {}
    if read_page is None:
        read_page = remote.api
    state = "_report_unit_listing" if units else "_report_cache_listing"
    refresh_at, since, present = getattr(remote, state, (0, None, {}))
    started = time.monotonic()
    if started >= refresh_at:
        since = None
    prefix = "lean-report-unit-v1-" if units else "lean-report-facet-v1-"
    page, newest = 1, since
    updates = {}
    while True:
        path = f"actions/caches?ref=refs%2Fheads%2Fdev&key={prefix}&sort=created_at&direction=desc&per_page=100&page={page}"
        rows = read_page(path)["actions_caches"]
        if page == 1:
            newest = rows[0]["created_at"] if rows else ""
        runtime = os.environ.get("TRURETURING_REPORT_ARCHIVE") or _standalone_wave_reader()
        action, entries = _archive_checks(runtime)("report-address-page", [units, since or None, list(map(_address_row, rows))])
        if action == "missing":
            raise KeyError(entries)
        if action == "invalid":
            raise TypeError(entries)
        if action not in ("replace", "merge", "next"):
            raise ValueError("invalid Report address page decision")
        for identity, key in entries:
            updates.setdefault(identity, key)
        if action != "next":
            if action == "replace":
                # A complete walk also drops evicted addresses. Start the refresh
                # interval after the last page so slow scans can serve later waves.
                finished = time.monotonic()
                refresh_at = finished + min(900, max(300, finished - started))
                present = updates
            else:
                present.update(updates)
            setattr(remote, state, (refresh_at, newest, present))
            return {n: present[key] for n, key in keys.items() if key in present}
        page += 1


@cache
def _standalone_wave_reader():
    # Direct prepare calls use the same protected profile as the coordinator.
    profile = Path(__file__).resolve().parents[2] / "Meta/report-publisher-facts"
    tool = "trureturing-compiled-judge-runtime"
    env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
               MISE_CEILING_PATHS=str(profile.parent), MISE_TRUSTED_CONFIG_PATHS=str(profile))
    return subprocess.check_output(["mise", "-q", "-C", profile, "exec", "http:" + tool,
                                    "--", "/usr/bin/which", tool], env=env, text=True).strip()


def _wave_decision(operation, request):
    runtime = os.environ.get("TRURETURING_REPORT_READY_WAVE") or _standalone_wave_reader()
    result = _archive_checks(runtime)(operation, request)
    if not isinstance(result, list):
        raise ValueError("invalid report wave observations")
    return result


def assign_ready_wave(layout, targets, usable, cached, physical, published, workers, exclude, *, restorable=frozenset(), shards_per_batch=4, units=None):
    inputs = {n: list(row["report_inputs"]) for n, row in targets.items() if "report_inputs" in row}
    groups = {g: list(row["members"]) for g, row in physical.items()}
    owners = {g: list(row["members"]) for g, row in layout["groups"].items()} if units is None else {}
    receipts = None if units is None else [[key, list(row["members"])] for key, row in units.items()]
    return _wave_decision("report-ready-wave", [
        workers, shards_per_batch, inputs, sorted(usable), sorted(cached), sorted(restorable),
        sorted(exclude), groups, sorted(published), receipts, owners,
    ])


def group_published_unit_reads(lanes, units, published_owner):
    lanes = [lane for lane in lanes if lane.get("units")]
    if len(lanes) < 2 or not published_owner:
        return
    request = [[[key, [[name, published_owner.get(name)] for name in units[key]["members"]]]
                for key in lane["units"]] for lane in lanes]
    result = _wave_decision("report-group-reads", request)
    if result:
        for lane, (keys, names) in zip(lanes, result, strict=True):
            lane.update(units=keys, modules=names)


def wave_evidence(layout, targets, physical, remote, compiler_remote, *, unit_rows=None):
    from restore_report_progress import matching_groups, report_candidates
    keys = report_keys(targets)
    if unit_rows is None:
        cached = cached_report_addresses(remote, keys)
    else:
        cached = cached_report_addresses(remote, {k: u["id"] for k, u in unit_rows.items()}, units=True)
    source = layout["source"]
    # The exclusive owner cannot promote a different report during this source phase.
    # Live compiler receipts, report assets and module caches are still queried each wave.
    identity = source, layout["mathlib"]
    if getattr(remote, "_report_base_identity", None) != identity:
        index, index_remote = published_report_index(layout["mathlib"], remote, compiler_remote)
        base_names = set()
        indexed_headers = set()
        if index:
            matches = {n: index["targets"][n]["shard"] for n in keys.keys() & index["targets"].keys()
                       if "report_inputs" in index["targets"][n] and keys[n] == index["targets"][n]["key"]}
            confirmed = index_remote.confirmed({g: index["shards"][g] for g in set(matches.values())})
            base_names.update(n for n, g in matches.items() if g in confirmed)
            if index.get("kind") == "report":
                indexed_headers = {(group, row["sha256"], row["bytes"], row["fingerprint"])
                                   for group, row in confirmed.items()}
        remote._report_headers = indexed_headers
        remote._report_base_names = base_names
        remote._report_base_identity = identity
    legacy_names = set()
    version = remote.version(source)
    legacy = read_progress_layout(remote, version, LAYOUT)
    old, _ = matching_groups(legacy, source, layout["mathlib"], set(keys), targets) if legacy else ({}, {})
    # Legacy names commit to their input fingerprints. A physical filename can be
    # reused after a compiler retry, so check its embedded fingerprint as well.
    rows = {**old, **physical}
    plan = dict(kind="report", version=version, source_only=True, shards=rows)
    hits = report_candidates(remote, plan) if rows else {}
    published = set()
    headers = remote._report_headers
    for group, row in hits.items():
        # An indexed or previously read archive binds these exact bytes to its report inputs.
        identity = (group, row["sha256"], row["bytes"], row["fingerprint"])
        if identity not in headers:
            _, catalog = remote.catalog(row["version"])
            asset = dict(catalog[row["asset"]], label=None)
            try:
                if not remote.matches_checkpoint(row["version"], asset, row["fingerprint"]):
                    continue
            except REPORT_READ_ERRORS as error:
                print(f"Report header for {group} unavailable: {error}", flush=True)
                continue
            headers.add(identity)
        if group in physical:
            published.add(group)
        else:
            legacy_names.update(row["members"])
    return cached, remote._report_base_names, legacy_names, published


def prepare(root, source, compiler_plan, workers, remote, parent_run, parent_attempt, *, compiler_remote=None,
            exclude=(), inventory=None):
    publisher("report")
    if any(type(value) is not int or value < 1 for value in (parent_run, parent_attempt)):
        raise ValueError("invalid compiler run or attempt")
    if not 1 <= workers <= 256:
        raise ValueError("worker count must be within the Actions matrix limit")
    workers = min(workers, 64)
    modules, targets = check_inputs(root, source, compiler_plan, inventory=inventory)
    layout = ensure_owner_layout(compiler_plan, targets, workers, remote, parent_run, parent_attempt)
    if compiler_remote is None:
        return layout
    checkpoint = {}
    if isinstance(compiler_remote, ReportCompilerInputs) and compiler_plan.get("compiler_dag", {}).get("coherent"):
        checkpoint = compiler_remote.snapshot()
    physical = compiler_remote.confirmed(matching(compiler_plan, compiler_plan["inherited"]))
    available = warm_compilers(compiler_plan, compiler_remote)
    receipts = {}
    available.update(current_compilers(dict(compiler_plan, source_only=True), compiler_remote,
                                       physical_rows=physical, unit_receipts=receipts))
    coherent = compiler_plan.get("compiler_dag", {}).get("coherent")
    facts, fact_parents = report_units.producer_fact_graph(root, targets) if coherent else ({}, {})
    units = compiler_report_units(compiler_plan, targets, receipts, fact_keys=facts) if coherent else {}
    graph = {n: row["deps"] for n, row in targets.items()}
    usable = set()
    for name in TopologicalSorter(graph).static_order():
        if name in available and all(dep in usable for dep in graph[name]):
            usable.add(name)
    paired = paired_rows(compiler_plan, targets, physical, report_keys(targets).keys(), available)
    cached, previous, legacy, published = wave_evidence(layout, targets, paired, remote, compiler_remote, unit_rows=units)
    cached_modules = {n for key in cached for n in units[key]["members"]}
    if units and (bridge := os.environ.get("LEAN_REPORT_CACHE_BRIDGE")):
        now = time.monotonic()
        previous_catalog, next_write = getattr(remote, "_report_unit_catalog", (None, 0))
        signature = digest([source, sorted(u["id"] for u in units.values()), sorted(cached)])
        if getattr(remote, "_report_catalog_source", None) != source:
            remote._report_catalog_source = source
            remote._report_catalog_state = {}
        if now >= next_write and signature != previous_catalog:
            try:
                present = remote._report_unit_listing[2]
                if report_units.publish_catalog(root, bridge, source, layout["mathlib"], units, targets,
                                                present=present, fact_keys=facts, planned=compiler_plan["compiler_dag"]["units"],
                                                state=remote._report_catalog_state):
                    previous_catalog = signature
            except REPORT_READ_ERRORS as error:
                print(f"Report unit catalog unavailable: {error}", flush=True)
            remote._report_unit_catalog = previous_catalog, now + 300
    restorable = previous | legacy
    shards_per_batch = int(os.environ.get("LEAN_REPORT_SHARDS_PER_BATCH") or 4)
    if not 1 <= shards_per_batch <= 64:
        raise ValueError("report shards per batch must be between 1 and 64")
    lanes = assign_ready_wave(layout, targets, usable, cached_modules, paired, published, workers, set(exclude),
                              restorable=restorable, shards_per_batch=shards_per_batch, units=units)
    owners = {n: key for key, u in units.items() for n in u["members"]}
    published_owner = {n: key for key in published for n in paired[key]["members"]}
    group_published_unit_reads(lanes, units, published_owner)
    for lane in lanes:
        relevant = sorted({owners[n] for n in lane["modules"] if n in owners})
        lane["unit_ids"] = {key: units[key]["id"] for key in lane.get("units", [])}
        lane["read_units"] = [key for key in relevant if key in cached]
        lane["addresses"] = {units[key]["id"]: cached[key] for key in lane["read_units"]}
        lane["source_shards"] = sorted({published_owner[n] for n in lane["modules"] if n in published_owner})
    for lane in lanes:
        # Only workers that can restore at least one exact key need these indexes.
        lane["previous"] = sorted(previous.intersection(lane["modules"]))
        lane["legacy"] = sorted(legacy.intersection(lane["modules"]))
    print(f'Assigned {sum(len(lane["modules"]) for lane in lanes)} ready report modules to {len(lanes)} workers; '
          f'{len(cached_modules)} modules in Actions Cache, {len(restorable)} restorable from Releases, '
          f'{len(published)} physical shards already uploaded.', flush=True)
    assigned = {n for lane in lanes for n in lane["modules"]}
    groups = {g for lane in lanes for g in (*lane["owners"], *lane["source_shards"])}
    reuse = dict(modules={n: [str(modules[n].source), str(modules[n].build), modules[n].report_utility]
                          for n in sorted(assigned)},
                 shards={g: paired[g] for g in sorted(groups)},
                 cached={})
    relevant = {key for lane in lanes for key in (*lane.get("units", ()), *lane["read_units"])}
    reuse["units"] = {key: units[key] for key in sorted(relevant)}
    if facts:
        writing = {n for lane in lanes for key in lane["unit_ids"] for n in units[key].get("facts", {})}
        reuse["fact_parents"] = {n: {p: facts[p] for p in sorted(fact_parents[n])} for n in sorted(writing)}
    observation = [len(units), len(cached), len(cached_modules), len(published)]
    return dict(wave=1, layout=layout, lanes=lanes, reuse=reuse, observation=observation,
                compiler_origins=compiler_remote.assembly_origins, unit_inventory=checkpoint,
                parent={"run": parent_run, "attempt": parent_attempt})



def partial_plan(layout, version, group_names):
    shards = {}
    for name in group_names:
        row = layout["groups"][name]
        shards[name] = {"members": sorted(row["members"]), "key": row["asset"], "asset": row["asset"],
                        "fingerprint": row["fingerprint"], "artifact_kind": "report"}
    return {"kind": "report", "version": version, "mathlib": layout["mathlib"], "source_only": True, "shards": shards}


def parent_state(remote, run, attempt):
    record = remote.api(f"actions/runs/{run}")
    if (record["id"] != run or record["run_attempt"] != attempt or record["path"] != PARENT
            or record["repository"]["full_name"] != host.REPO or record["head_branch"] != "dev"
            or (record.get("head_repository") or {}).get("full_name") != host.REPO
            or record["event"] not in ("push", "schedule", "workflow_dispatch")):
        raise ValueError("compiler parent is outside protected dev")
    if record["status"] == "completed":
        return record["conclusion"] or "unknown"
    return None


def warm_compilers(plan, remote):
    rows = {}
    for row in remote.confirmed(matching(plan, plan["inherited"])).values():
        rows.update(dict.fromkeys(row["members"], row))
    dag = plan.get("compiler_dag", {})
    if not dag.get("coherent"):
        return rows
    # Cold owners include Lake candidates. Only the warm seed owners passed
    # the compiler planner's exact-input and import selection.
    cold = {n for unit in dag["units"].values() for n in unit["members"]}
    seeds = dag["seeds"]
    owners = {n: key for n, key in seeds["owners"].items() if n not in cold and n not in rows}
    confirmed = remote.confirmed({key: seeds["rows"][key] for key in set(owners.values())})
    rows.update((n, confirmed[key]) for n, key in owners.items() if key in confirmed)
    return rows


def _receipt_request(units, entries, physical):
    # JSON coerces numeric object keys to strings. Leave non-wire inputs to
    # the original reader, including its ordering of malformed-input errors.
    def items(rows):
        if not isinstance(rows, dict) or not all(isinstance(k, str) for k in rows):
            raise TypeError
        return rows.items()

    def size(value):
        if type(value) is not int or not 0 <= value < 1 << 64:
            raise TypeError
        return value

    # Never let the JSON reader diagnose an unused malformed value before
    # the original reader has selected its inputs or detected a graph error.
    def text(value):
        if not isinstance(value, str):
            raise TypeError
        return value

    def names(value):
        if not isinstance(value, (tuple, list)) or not all(isinstance(s, str) for s in value):
            raise TypeError
        return value

    if not isinstance(physical, (list, tuple)):
        raise TypeError
    graph = {}
    for key, unit in items(units):
        graph[key] = {"deps": names(unit["deps"]), "members": names(unit["members"])}
        if "context" in unit:
            # receipt_cache_id depends only on presence, even for a null context.
            graph[key]["context"] = True
    cache = {key: {"sha256": text(row["sha256"]), "bytes": size(row["bytes"])}
             for key, row in items(entries)}
    parts = []
    for row in physical:
        origins = {}
        for key, origin in items(row["origins"]):
            if not isinstance(origin, (list, tuple)) or len(origin) != 3:
                raise TypeError
            origins[key] = [text(origin[0]), text(origin[1]), size(origin[2])]
        parts.append(dict(asset=text(row["asset"]), version=text(row["version"]),
                          members=names(row["members"]), origins=origins))
    return json.dumps([graph, cache, parts], ensure_ascii=False, allow_nan=False).encode()


def _coordinator_publication(module, env):
    # Resolve only the publisher paired with the coordinator's selected readers.
    runtime = env.get("TRURETURING_REPORT_WORKER_RUNTIME")
    if env.get("INPUT_OPERATION") != "coordinate" or not runtime or not os.path.isabs(runtime):
        return None
    package = Path(runtime).parent.resolve()
    readers = package / "tools/scripts/worktree"
    if (Path(runtime).name != "trureturing-compiled-judge-runtime"
            or not Path(runtime).is_file() or Path(runtime).is_symlink()
            or not os.path.isabs(env.get("PYTHONPATH", ""))
            or Path(env["PYTHONPATH"]).resolve() != readers
            or Path(module.__file__).resolve() != readers / "lean_module_shards.py"):
        return None
    publisher = package / "trureturing-compiler-publication"
    return publisher if publisher.is_file() and not publisher.is_symlink() else None


def observed_receipts(plan, entries, physical):
    """Select from this poll only, keeping the reader's row objects and insertion order."""
    from inspect import signature
    import lean_module_shards

    reader = os.environ.get("TRURETURING_REPORT_TARGETS")
    if not reader or not os.path.isabs(reader):
        return select_receipts(plan, entries, physical)
    units = plan["compiler_dag"]["units"]
    try:
        request = _receipt_request(units, entries, physical)
    except (KeyError, TypeError, ValueError, RecursionError):
        return select_receipts(plan, entries, physical)

    if os.environ.get("INPUT_OPERATION") == "coordinate":
        program = _coordinator_publication(lean_module_shards, os.environ)
        if program is None:
            return select_receipts(plan, entries, physical)
    else:
        # Older worker packages only bind managed calls and take no workspace.
        # A failure inside the reader must propagate without a second attempt.
        companion = getattr(lean_module_shards, "_worker_publication", None)
        program = reader
        if companion is not None:
            program = (companion(ROOT) if signature(companion).parameters else companion()) or reader
    result = subprocess.run([program, "report-observed-receipts"], input=request, capture_output=True)
    # Only the preceding publisher's unknown command and the explicit rolling
    # reader response are compatible. An actual publisher failure must surface.
    if not result.stdout and (result.returncode, result.stderr) in (
        (1, b"usage: trureturing-compiler-publication checkout|environment|recheck|release|compiler\n"),
        (2, b"report receipts require the rolling reader\n"),
    ):
        return select_receipts(plan, entries, physical)
    result.check_returncode()

    from lean_module_dag import unit_row
    from lean_module_remote import ACTIONS_CACHE

    choices = json.loads(result.stdout)
    if not isinstance(choices, dict) or choices.keys() - units.keys():
        raise ValueError("invalid report receipt selection")
    selected = {}
    for key in TopologicalSorter({k: u["deps"] for k, u in units.items()}).static_order():
        if key not in choices:
            continue
        cache_id, indices = choices[key]
        if (not isinstance(cache_id, str) or not isinstance(indices, list)
                or any(type(i) is not int or not 0 <= i < len(physical) for i in indices)):
            raise ValueError("invalid report receipt selection")
        row = unit_row(key, units[key]["members"])
        if indices:
            owners = [physical[i] for i in indices]
            _, sha, size = owners[0]["origins"][key]
            selected[key] = dict(row, cache_id=cache_id, sha256=sha, bytes=size,
                                 version=ACTIONS_CACHE, physical=owners)
        else:
            selected[key] = dict(row, cache_id=cache_id, **entries[cache_id])
    return selected


def current_compilers(plan, remote, *, physical_rows=None, unit_receipts=None):
    dag = plan.get("compiler_dag", {})
    if not dag.get("coherent"):
        scoped = expanded(plan, remote.splits(plan))
        matches = matching(scoped, remote.partials(scoped))
        if physical_rows is not None:
            physical_rows.update(matches)
        return {n: row for row in matches.values() for n in row["members"]}
    unit_reader = isinstance(remote, ReportCompilerInputs)
    try:
        physical = remote.physical_checkpoints(plan)
    except host.GitHubCommandError as error:
        if not unit_reader or not re.match(r"HTTP (500|502|503|504):", error.stderr or ""):
            raise
        # Unit receipts can supply build inputs. Physical owners must be verified on a later observation.
        print("Compiler Release inventory temporarily unavailable; using verified CI Cache unit receipts.", flush=True)
        physical = []
    if unit_reader:
        remote.poll()
    entries = remote.entries if unit_reader else {}
    receipts = observed_receipts(plan, entries, physical)
    if unit_reader or unit_receipts is not None:
        checked = checked_receipts(plan, receipts)
        if unit_receipts is not None:
            unit_receipts.update(checked)
    expected = {}
    if physical_rows is not None and physical:
        # The compiler owns the persisted split decision. A manifest alone may
        # belong to a superseded assembly or another partition of the same key.
        ready = assembly_plan(plan, receipts)
        splits = remote.splits(dict(ready, source_only=True)) if ready["shards"] else {}
        expected = assembly_plan(expanded(plan, splits), receipts)["shards"]
    owners = {n: key for key, unit in dag["units"].items() for n in unit["members"]}

    # This accepts physical splits, and binds every cold member in a shard
    # to a single coherent receipt selection.
    def selected(row):
        origins = row["origins"]
        return ({owners[n] for n in row["members"] if n in owners} == origins.keys()
                and all(key in receipts and origin == [receipts[key]["cache_id"],
                                                        receipts[key]["sha256"], receipts[key]["bytes"]]
                        for key, origin in origins.items()))

    rows = {}
    for row in sorted(physical, key=lambda r: (r["asset"], r["version"])):
        if selected(row):
            if physical_rows is not None:
                planned = expected.get(row["group"])
                if planned and all(row[k] == planned[k] for k in ("asset", "key", "members", "fingerprint")):
                    physical_rows.setdefault(row["group"], row)
            for name in row["members"]:
                rows.setdefault(name, row)
    if unit_reader:
        # A cache unit can unblock extraction. Only matched physical rows establish Release owners.
        previous = len(rows)
        for row in receipts.values():
            if row.get("physical"):
                # A mixed shard may still be waiting for a sibling unit. The same
                # compiler output can already be readable at its exact cache address.
                address = entries.get(row["cache_id"])
                if not address or any(address[k] != row[k] for k in ("version", "sha256", "bytes")):
                    continue
                row = row.copy()
                del row["physical"]
            for name in row["members"]:
                rows.setdefault(name, row)
        remote.unit_count = len(rows) - previous
    return rows


def _paired_shard(row, members, owned, available):
    if members.isdisjoint(owned):
        return False
    runtime = os.environ.get("TRURETURING_REPORT_PAIRED_SHARD")
    # Project only ordinary observations. Keep lazy error ordering for malformed receipts.
    if (runtime and type(row) is dict and type(row["members"]) in (dict, list, tuple)
            and type(row.get("sha256")) is str and type(available) is dict
            and type(owned) in (set, frozenset, dict, type({}.keys()))):
        observations = []
        for name in row["members"]:
            receipt = available.get(name, {})
            if type(receipt) is not dict or type(receipt.get("sha256")) not in (str, type(None)):
                break
            observations.append([name in members and name in owned, receipt.get("sha256") == row["sha256"]])
        else:
            try:
                result = _archive_checks(runtime)("report-paired-shard", observations)
                if type(result) is not bool:
                    raise ValueError("invalid report paired shard response")
            except (OSError, ValueError):
                # The old path never needed the publisher on a mismatched receipt.
                if not all(matches for _, matches in observations):
                    return False
                raise
            return result
    return not any(available.get(n, {}).get("sha256") != row["sha256"] for n in row["members"])


def paired_rows(compiler_plan, targets, physical, owned, available):
    """Use the exact same report address and member subset as the final report planner."""
    rows = {}
    for group, row in physical.items():
        members = {n for n in row["members"] if "report_inputs" in targets[n]}
        if not _paired_shard(row, members, owned, available):
            continue
        rows[group] = shard_row(compiler_plan["mathlib"], compiler_plan["mathlib_version"], targets,
                                group, members, kind="report", compiler_key=row["key"])
    return rows


def compiler_paths(name, module):
    paths = lean_artifact_paths(name, module)
    return paths | {overlay / path.relative_to(module.build) for overlay in module.shared_builds for path in paths}


def replace_compiler_inputs(root, modules, targets, remote, index, names, destination, installed):
    """Adopt authenticated outputs on the report runner after a local compiler selection conflict."""
    row, = index["shards"].values()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as directory:
        clean = Path(directory) / "incoming"
        backup = Path(directory) / "displaced"
        checked = {n: modules[n] for n in names}
        restored = restore_artifacts(root, checked, targets, index, names, remote, clean, "compiler")
        if restored != names:
            missing = ", ".join(sorted(names - restored))
            raise ValueError(f"incomplete report compiler prerequisites in clean restore of {row['asset']}: {missing}")
        for name in sorted(names):
            paths = compiler_paths(name, checked[name]) | compiler_paths(name, modules[name])
            displaced, adopted = [], []
            try:
                for path in sorted(paths):
                    live, incoming = destination / path, clean / path
                    if host.has_unsafe_parent(destination, path) or live.is_symlink() or (live.exists() and not live.is_file()):
                        raise ValueError(f"unsafe local compiler prerequisite {name}: {path}")
                    if live.exists():
                        old = backup / path
                        old.parent.mkdir(parents=True, exist_ok=True)
                        live.replace(old)
                        displaced.append(path)
                    if incoming.is_file():
                        live.parent.mkdir(parents=True, exist_ok=True)
                        incoming.replace(live)
                        adopted.append(path)
            except BaseException:
                for path in reversed(adopted):
                    (destination / path).unlink()
                for path in reversed(displaced):
                    (backup / path).replace(destination / path)
                raise
            installed[name] = row["sha256"]
            detail = f", including {displaced[0]}" if displaced else ""
            print(f"Installed verified compiler {name} from {row['asset']} ({row['sha256']}) "
                  f"after replacing {len(displaced)} local paths{detail}.", flush=True)


def install_compilers(root, modules, targets, remote, available, needed, installed):
    destination = root / PROJECT_BUILD
    if any(available[n].get("artifact_kind") not in (None, "compiler") for n in needed):
        raise ValueError("invalid report compiler prerequisite kind")
    tracker = ACTIVE_PROGRESS.get()
    done = sum(installed.get(n) == available[n]["sha256"] for n in needed)
    if tracker:
        tracker.activity("install compiler inputs", f"installed {done}/{len(needed)} required modules")
    for kind in (None, "compiler"):
        selected = {n: available[n] for n in needed if available[n].get("artifact_kind") == kind
                    and installed.get(n) != available[n]["sha256"]}
        if not selected:
            continue
        by_archive = defaultdict(set)
        for name, row in selected.items():
            by_archive[row["version"] + "/" + row["asset"]].add(name)
        for archive, names in by_archive.items():
            row = selected[min(names)]
            if tracker:
                tracker.activity("install compiler inputs",
                                 f"installed {done}/{len(needed)} required modules, reading {row['asset']} for {min(names)}")
            index = {"schema": SCHEMA, "kind": kind, "shards": {archive: row},
                     "targets": {n: dict(targets[n], shard=archive) for n in names}}
            fresh = names - installed.keys()
            if fresh:
                checked = {n: modules[n] for n in fresh}
                restored = restore_artifacts(root, checked, targets, index, fresh, remote, destination, "compiler")
                installed.update(dict.fromkeys(restored, row["sha256"]))
            else:
                restored = set()
            if retry := names - restored:
                conflicts = sorted(retry & fresh)
                if conflicts:
                    print(f"Existing runner outputs conflict with {row['asset']} for {', '.join(conflicts)}; "
                          "checking these compiler inputs in an empty directory.", flush=True)
                replace_compiler_inputs(root, modules, targets, remote, index, retry, destination, installed)
            done += len(names)
            if tracker:
                tracker.activity("install compiler inputs", f"installed {done}/{len(needed)} required modules")



class PrebuiltMiss(Exception):
    """Lake named only unavailable module facets in its required failures."""


def prebuilt_misses(output):
    runtime = os.environ.get("TRURETURING_REPORT_PREBUILT_MISSES")
    if runtime:
        # A refusal or reader fault must preserve the failing Inspector exit.
        result = _repair_query(runtime, "report-prebuilt-misses", output)
        if not isinstance(result, list) or not result:
            return ()

    # Bind any positive reply to this transcript, including order and duplicates.
    header, marker, summary = output.rpartition("Some required targets logged failures:\n")
    if not marker or not summary.endswith("error: build failed\n"):
        return ()
    names = summary.removesuffix("error: build failed\n").splitlines()
    if not names or any(not re.fullmatch(r"- [A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", line) for line in names):
        return ()
    names = [line[2:] for line in names]
    if runtime:
        return result if result == names else ()

    # Older publisher releases do not advertise this operation.
    diagnostics = re.findall(r"^✖ \[\d+/\d+\] Building ([\w.]+)\nerror: target is out-of-date and needs to be rebuilt$",
                             header, re.MULTILINE)
    if (sorted(diagnostics) != sorted(names) or header.count("error:") != len(names)
            or header.count("✖") != len(names)):
        return ()
    return names


def run_inspector(root, command, request):
    # Stream every diagnostic to Actions. Only small, complete outputs can be
    # classified as a recoverable prebuilt miss.
    limit = 2 * 1024**2
    diagnostic = bytearray()
    decoder = codecs.getincrementaldecoder("utf-8")(errors="replace")
    with tempfile.TemporaryFile() as stdin:
        stdin.write(request.encode())
        stdin.seek(0)
        with subprocess.Popen(command, cwd=root, stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
            while chunk := child.stdout.read1(64 * 1024):
                sys.stdout.write(decoder.decode(chunk))
                sys.stdout.flush()
                if len(diagnostic) <= limit:
                    diagnostic.extend(chunk[:limit + 1 - len(diagnostic)])
            sys.stdout.write(decoder.decode(b"", final=True))
            sys.stdout.flush()
            status = child.wait()
    if status:
        if len(diagnostic) <= limit and (missing := prebuilt_misses(diagnostic.decode(errors="replace"))):
            raise PrebuiltMiss(", ".join(missing))
        raise subprocess.CalledProcessError(status, command)


def zip_versions(root, names):
    versions = {}
    for name in names:
        try:
            stat = (root / PROJECT_BUILD / report_paths(name)[0]).stat()
        except OSError:
            continue
        versions[name] = (stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
    return versions


def prepare_mathlib_archives(root, modules, scope):
    # Mathlib's default cache starts at Mathlib.lean. Archive is a separate library in the same pin.
    if not scope or not (root / ".lake/packages/mathlib/Archive").is_dir():
        return
    external = {}
    project_imports(root, modules, sources=sorted(scope), external=external)
    archives = sorted({name for imports in external.values() for name in imports
                       if name == "Archive" or name.startswith("Archive.")})
    if archives:
        print("Preparing pinned Mathlib report inputs: " + ", ".join(archives), flush=True)
        subprocess.run(["lake", "-d", "tools/lean-inspector-reg", "--no-cache", "build",
                        *[f"@mathlib/+{name}:leanArts" for name in archives]], cwd=root, check=True)


def materialize(root, names, inputs):
    command = [sys.executable, "-u", "-B", str(Path(__file__).resolve()), "extract"]
    request = json.dumps(dict(reports=sorted(names), inputs=sorted(inputs)))
    tracker = ACTIVE_PROGRESS.get()
    if tracker:
        before = zip_versions(root, names)
        with tracker.lock:
            tracker.inspection = (root, names, before)
        tracker.activity("run Inspector", f"{len(names)} reports including {min(names)}, {len(inputs)} direct inputs")
    try:
        run_inspector(root, command, request)
        if tracker:
            changed = {n for n, v in zip_versions(root, names).items() if before.get(n) != v}
            tracker.observe("generated", changed)
    finally:
        if tracker:
            with tracker.lock:
                tracker.inspection = None


@contextmanager
def report_cache_batch(plan, targets):
    """Mirror only complete, source-bound report units supplied by the compiler."""
    bridge = os.environ.get("LEAN_REPORT_CACHE_BRIDGE")
    units = plan.get("report_units", {})
    if not bridge or not units:
        yield None
        return
    source = TAG.fullmatch(plan["version"])[1]
    by_members = {tuple(unit["members"]): unit for unit in units.values()}
    with tempfile.TemporaryDirectory(prefix="report-unit-confirm-") as temporary:
        def verified(group, archive, descriptor, names):
            unit = by_members.get(tuple(sorted(names)))
            if (unit is None or "facts" in unit or set(names) != set(descriptor["members"])
                    or descriptor.get("fingerprint") != unit["fingerprint"]):
                return set()
            saved = report_units.write_entry(ROOT, bridge, "put-unit", unit["id"], source, archive,
                                             descriptor["sha256"], descriptor["bytes"], Path(temporary))
            return set(names) if saved else set()
        yield verified


def previous_report_shard(plan, group, targets, base):
    """Match all current inputs against one shard in the promoted report index."""
    shard = plan["shards"][group]
    if (not base or base.get("kind") != "report" or base["mathlib"] != plan["mathlib"]
            or not shard["key"].endswith("-report")):
        return None
    tag = TAG.fullmatch(base["version"])
    if (base["schema"] != SCHEMA or not tag or not tag[2] or tag[3] or tag[1] != base["source"]
            or base["compiler_version"] != "lean-modules-" + base["source"]):
        raise ValueError("invalid promoted report index identity")
    names = shard["members"]
    previous = base["targets"]
    if not all(n in previous and previous[n]["key"] == targets[n]["key"] for n in names):
        return None
    owner = previous[names[0]]["shard"]
    row = base["shards"][owner]
    if row["members"] != names or any(previous[n]["shard"] != owner for n in names):
        return None
    fingerprint = report_fingerprint(plan["mathlib"], targets, names)
    address = TAG.fullmatch(row["version"])
    if (not address or not address[2] or row.get("artifact_kind") != "report" or row["asset"] != row["key"]
            or row["fingerprint"] != fingerprint or shard["fingerprint"] != fingerprint
            or not valid_digest(row["sha256"]) or type(row["bytes"]) is not int or row["bytes"] < 75):
        raise ValueError("invalid promoted report shard identity: " + owner)
    return row


def save_report_group(remote, plan, group, path, archive, progress, cache, cache_confirmed):
    shard = plan["shards"][group]
    missing = set(shard["members"]).difference(cache_confirmed or ())
    if cache and missing:
        saved = cache(group, path, archive, missing)
        if cache_confirmed is not None:
            cache_confirmed.update(saved)
    try:
        if tracker := ACTIVE_PROGRESS.get():
            tracker.activity("publish physical report shard", group)
        saved = remote.save(plan, group, path, {**archive, **shard, "version": plan["version"]})
    except ValueError as error:
        if str(error) != "immutable Release asset conflicts: " + shard["asset"]:
            raise
        print(f"Early report {group} has conflicting immutable bytes; "
              "the final report publisher will rebuild this group.", file=sys.stderr, flush=True)
        if progress:
            progress.settled(conflict=True)
        return False
    if saved["sha256"] != archive["sha256"] or saved["bytes"] != archive["bytes"]:
        raise ValueError("saved early report payload differs: " + group)
    if progress is None or progress.published == progress.recovered:
        print(f'Early report {group}: {len(shard["members"])} modules, '
              f'{saved["version"]}/{shard["asset"]}, sha256 {saved["sha256"]}', flush=True)
    if progress:
        progress.settled(conflict=False)
    return True


def publish_groups(root, modules, targets, remote, plan, groups, inputs, base, progress=None, *,
                   ready_reports=(), cache_confirmed=None, reuse_only=False):
    published, checked_tags, remaining = set(), set(), []
    with tempfile.TemporaryDirectory(prefix="report-progress-") as directory, report_cache_batch(plan, targets) as cache:
        path = Path(directory) / "report.tar.gz"
        for group in groups:
            old = previous_report_shard(plan, group, targets, base)
            if old is None:
                remaining.append(group)
                continue
            # An inherited row may point to an earlier source or an overflow part.
            # Its address and digest are bound by the promoted index.
            for tag in (base["version"], old["version"]):
                if tag not in checked_tags:
                    remote.require_source_tag(tag)
                    checked_tags.add(tag)
            if not remote.confirmed({group: old}):
                remaining.append(group)
                continue
            if tracker := ACTIVE_PROGRESS.get():
                tracker.activity("copy published report shard", group)
            try:
                remote.download(old, path)
            except (OSError, subprocess.SubprocessError) as error:
                print(f"Previous report shard {group} unavailable: {error}", file=sys.stderr, flush=True)
                remaining.append(group)
                continue
            with path.open("rb") as payload:
                header = payload.read(75)
            if header[:4] != b"\x1f\x8b\x08\x08" or header[10:] != old["fingerprint"].encode("ascii") + b"\0":
                raise ValueError("embedded report fingerprint differs from promoted index: " + group)
            if save_report_group(remote, plan, group, path, old, progress, cache, cache_confirmed):
                published.add(group)
        if reuse_only or not remaining:
            return published
        reports = {n for group in remaining for n in plan["shards"][group]["members"]}
        restored = reports.intersection(ready_reports)
        try:
            restore_artifacts(root, modules, targets, base, reports - restored, remote, root / PROJECT_BUILD, "report",
                              restored=restored)
        except REPORT_READ_ERRORS as error:
            print(f"Previous reports unavailable: {error}", file=sys.stderr, flush=True)
        pending = reports - restored
        if pending:
            materialize(root, sorted(pending), {n for report in pending for n in inputs[report]})
        for group in remaining:
            shard = plan["shards"][group]
            if tracker := ACTIVE_PROGRESS.get():
                tracker.activity("pack physical report shard", f"{group}, {len(shard['members'])} reports")
            archive = pack_shard(root, modules, shard["members"], path, shard["fingerprint"], kind="report")
            if save_report_group(remote, plan, group, path, archive, progress, cache, cache_confirmed):
                published.add(group)
    return published


def publish_ready(root, modules, targets, remote, plan, batch, inputs, base, progress):
    try:
        publish_groups(root, modules, targets, remote, plan, batch, inputs, base, progress)
        return {}
    except PrebuiltMiss:
        pass
    # Confirm each group's own no-build miss on a fresh Lake invocation. A
    # sibling can then publish even when one compiler facet is unavailable.
    misses = {}
    for group in batch:
        try:
            publish_groups(root, modules, targets, remote, plan, [group], inputs, base, progress)
        except PrebuiltMiss as error:
            print(f"Early report {group} waiting for a changed compiler archive. "
                  f"Lake requires a rebuilt compiler input: {error}", flush=True)
            progress.deferred_input()
            misses[group] = str(error)
    return misses


def _repair_query(runtime, operation, request):
    # A reader fault must not replace the original publication diagnostic.
    try:
        return _archive_checks(runtime)(operation, request)
    except (OSError, ValueError):
        return None


def _repair_missing(message):
    runtime = os.environ.get("TRURETURING_REPORT_REPAIR")
    if runtime and _lane_name(message):
        result = _repair_query(runtime, "report-repair-missing", message)
        if result is False:
            return None
        if (isinstance(result, str) and message == "published compiler prerequisite unavailable: " + result
                and NAME.fullmatch(result)):
            return result
    reason, _, missing = message.partition(": ")
    if reason == "published compiler prerequisite unavailable" and NAME.fullmatch(missing):
        return missing
    return None


def _repair_members(missing, required, members, targets, group):
    candidates = required.intersection(members)
    runtime = os.environ.get("TRURETURING_REPORT_REPAIR")
    if (runtime and _lane_name(missing) and type(members) in (list, dict, set, tuple, frozenset)
            and all(_lane_name(n) for n in members)):
        # Preserve the original lookup order. Out-of-scope entries need no index lookup.
        owners = {n: targets.get(n, {}).get("shard") == group for n in candidates}
        observations = [[n, n in candidates, owners.get(n, False)] for n in dict.fromkeys(members)]
        result = _repair_query(runtime, "report-repair-members", [missing, observations])
        if result is False:
            return set()
        if (isinstance(result, list) and all(_lane_name(n) and owners.get(n) for n in result)
                and len(result) == len(set(result)) == sum(owners.values())):
            return set(result)
        return {n for n, same in owners.items() if same}
    return {n for n in candidates if targets.get(n, {}).get("shard") == group}


def publish_final_lane(root, plan, lane, remote, wanted):
    compiler_remote = Remote(root)
    output = Path(os.environ["RUNNER_TEMP"]) / "module-worker"
    compiler_index = None
    repaired = set()
    while True:
        try:
            return publication_work(root, plan, lane, remote, output, compiler_remote=compiler_remote)
        except ValueError as error:
            missing = _repair_missing(str(error))
            if not missing:
                raise
            if compiler_index is None:
                compiler_index = compiler_remote.published(plan["compiler_version"])
                if (not compiler_index or compiler_index["source"] != plan["source"]
                        or compiler_index["version"] != plan["compiler_version"]):
                    raise
                modules, targets = checkout_targets(root, kind="compiler")
                graph = {n: row["deps"] for n, row in targets.items()}
                required = import_closure(graph, {d for n in wanted for d in plan["targets"][n]["report_inputs"]})
            if missing not in required or missing not in compiler_index["targets"]:
                raise
            group = compiler_index["targets"][missing]["shard"]
            if group in repaired:
                raise
            row = compiler_index["shards"][group]
            names = _repair_members(missing, required, row["members"], compiler_index["targets"], group)
            if missing not in names:
                raise
            # Lake can build inspector dependencies between report shards. Verify the published
            # keys against the checkout in both destinations before displacing local outputs.
            index = dict(compiler_index, shards={group: row})
            destination = root / PROJECT_BUILD
            restored = restore_artifacts(root, modules, targets, index, names, compiler_remote, destination, "compiler")
            if conflicts := names - restored:
                replace_compiler_inputs(root, modules, targets, compiler_remote, index, conflicts, destination, {})
            repaired.add(group)


def cache_final_lane(root, plan, lane):
    from restore_report_progress import restore_actions
    publisher("report")
    source = plan.get("source")
    if (plan.get("kind") != "report" or not isinstance(source, str)
            or plan["version"] != "lean-modules-" + source + "-report"
            or not publication_matches(root, source, plan, lane=lane)):
        raise ValueError("final report cache lane differs from its pinned checkout")
    remote = Remote(root, kind="report", lane=lane, lanes=len(plan["lanes"]))
    groups = plan["lanes"][lane]
    scoped = dict(plan, source_only=True, shards={g: plan["shards"][g] for g in groups})
    members = {g: scoped["shards"][g]["members"] for g in groups}
    wanted = {name for names in members.values() for name in names}
    if wanted:
        try:
            modules, targets = checkout_targets(root, kind="report", requested=sorted(wanted))
            if any(targets[n]["key"] != plan["targets"][n]["key"] for n in wanted):
                raise ValueError("final report cache inputs differ from the pinned checkout")
            inputs = {d for n in wanted for d in targets[n]["report_inputs"]}
            graph = {n: row["deps"] for n, row in targets.items()}
            prepare_mathlib_archives(root, modules, import_closure(graph, inputs))
            if bridge := os.environ.get("LEAN_REPORT_CACHE_BRIDGE"):
                units, matching = report_units.discover_units(root, bridge, plan["mathlib"], wanted, targets, source=source)
                hits = report_units.restore_units(root, bridge, units, modules, matching)
                if missing := wanted - hits:
                    hits.update(restore_actions(root, plan["mathlib"], modules, targets, missing, bridge))
                print(f"Final report lane {lane}: restored {len(hits)}/{len(wanted)} reports from CI Cache.", flush=True)
        except REPORT_READ_ERRORS as error:
            print(f"Existing report cache entries unavailable: {error}", file=sys.stderr, flush=True)
    result = publish_final_lane(root, plan, lane, remote, wanted)
    print(json.dumps(result), flush=True)


def build_batches(ready, members, *, first, reusable=frozenset(), shards_per_batch=1):
    batch = []
    size = 0
    missing = 0
    for group in ready:
        if first:
            yield [group]
            first = False
            continue
        count = len(members[group])
        new = sum(n not in reusable for n in members[group]) if reusable else count
        # Small groups share setup. Larger groups can share a worker while their missing reports fit one build.
        if batch and size + count > REPORTS_PER_BUILD and (
                len(batch) >= shards_per_batch or missing + new > REPORTS_PER_BUILD):
            yield batch
            batch = []
            size = missing = 0
        batch.append(group)
        size += count
        missing += new
    if batch:
        yield batch


def compiler_status(remote, plan, run, attempt):
    status = parent_state(remote, run, attempt)
    if status is None:
        # published() may reuse the primary catalog when its marker just advanced.
        remote.catalog(plan["version"], refresh=True)
        if remote.published(plan["version"]) is not None:
            status = "published"
    if status in ("success", "published"):
        print(f'Compiler {plan["version"]} ({run}/{attempt}) {status}. Handing off to final publication.', flush=True)
    return status


class ReportProgress:
    def __init__(self, lane, total, *, unit="groups", owned=None):
        self.unit = unit
        self.lane = lane
        self.total = total
        self.published = self.recovered = self.conflicts = self.input_misses = 0
        self.ready = None
        self.cached_modules = None
        self.ready_modules = self.unit_inputs = None
        self.last_log = float("-inf")
        self.lock = threading.Lock()
        self.stop = threading.Event()
        self.owned = owned
        self.batch = self.stage = self.detail = ""
        self.seen_stages = set()
        self.stage_started = None
        self.inspection = None
        self.observed = {key: set() for key in ("generated", "restored", "cache", "release")}

    def assign(self, label, names):
        with self.lock:
            sample = ", ".join(sorted(names)[:2])
            self.batch = f"{label} ({len(names)} reports" + (f" including {sample})" if sample else ")")

    def activity(self, stage, detail=""):
        with self.lock:
            if stage != self.stage:
                self.stage_started = time.monotonic()
            self.stage, self.detail = stage, detail
            first = stage not in self.seen_stages
            self.seen_stages.add(stage)
        self.emit(force=first)

    def observe(self, kind, names):
        with self.lock:
            scoped = names if self.owned is None else self.owned.intersection(names)
            first = bool(scoped) and not self.observed[kind]
            self.observed[kind].update(scoped)
            if self.unit == "modules" and kind in ("restored", "cache"):
                self.cached_modules = max(self.cached_modules or 0, len(self.observed["restored"] | self.observed["cache"]))
        self.emit(force=first)

    def waiting(self, pending, scopes, available, no_build, local):
        for item in sorted(pending):
            if item in local:
                continue
            missing = scopes[item] - available.keys()
            if missing:
                self.activity("wait for compiler inputs", f"{item} needs {len(missing)} missing inputs including "
                              + ", ".join(sorted(missing)[:3]))
                return
        if blocked := pending.intersection(no_build):
            self.activity("wait for changed prebuilt input", f"Lake reported a missing prebuilt facet for {min(blocked)}")
        else:
            self.activity("wait for physical compiler owner", f"pending report {min(pending)}")


    def emit(self, phase="progress", *, final=False, force=False):
        with self.lock:
            now = time.monotonic()
            if not (force or final) and now - self.last_log < 60:
                return
            self.last_log = now
            fraction = self.published * 1000 // self.total if self.total else 0
            filled = fraction * 20 // 1000
            bar = "#" * filled + "-" * (20 - filled)
            waiting = self.total - self.published - self.conflicts - self.input_misses
            waiting_for = "awaiting physical report shard" if self.unit == "modules" else "waiting for inputs"
            readiness = (f"ready {self.ready} | {waiting_for} {waiting - self.ready}" if self.ready is not None
                         else f"readiness unchecked {waiting}")
            line = (f"Early report lane {self.lane} {phase} | verified published {self.unit} [{bar}] "
                    f"{self.published}/{self.total} ({fraction / 10:.1f}%) | recovered {self.recovered} | "
                    f"{readiness} | deferred conflicts {self.conflicts} | deferred compiler inputs {self.input_misses}")
            if self.cached_modules is not None:
                line += f" | confirmed Actions Cache modules {self.cached_modules}/{self.total}"
            if self.ready_modules is not None:
                line += f" | reports with complete inputs {self.ready_modules} | compiler modules from unit cache {self.unit_inputs}"
            if self.batch:
                line += f" | batch {self.batch}"
            if self.stage:
                line += f" | stage {self.stage} ({int(now - self.stage_started)}s)" + (f" | {self.detail}" if self.detail else "")
                if phase == "heartbeat" and self.inspection:
                    root, names, before = self.inspection
                    changed = sum(before.get(n) != v for n, v in zip_versions(root, names).items())
                    line += f" | ZIPs written in active batch {changed}/{len(names)} (awaiting Inspector exit)"
                line += (f" | restored module cache hits {len(self.observed['restored'])}"
                         f" | Inspector-generated ZIPs {len(self.observed['generated'])}"
                         f" | upload-confirmed modules {len(self.observed['cache'])}"
                         f" | reused Release reports {len(self.observed['release'])}")
            print(line, flush=True)
            if final and (summary := os.environ.get("GITHUB_STEP_SUMMARY")):
                with Path(summary).open("a") as out:
                    print(f"### Early report lane {self.lane}\n\n```text\n{line}\n```", file=out)

    def inventory(self, *, recovered=None, ready=None, input_misses=0):
        with self.lock:
            if recovered is not None:
                self.recovered = self.published = recovered
            self.ready = ready
            self.input_misses = input_misses

    def cached(self, count):
        with self.lock:
            self.cached_modules = max(self.cached_modules or 0, count)

    def recover(self, count):
        with self.lock:
            self.published += count
            self.recovered += count

    def settled(self, *, conflict, count=1):
        with self.lock:
            self.ready -= count
            if conflict:
                self.conflicts += count
            else:
                self.published += count

    def deferred_input(self):
        with self.lock:
            self.ready -= 1
            self.input_misses += 1

    def heartbeat(self):
        while not self.stop.wait(60):
            self.emit("heartbeat", force=True)


def check_wave(layout, lanes, canonical):
    if runtime := os.environ.get("TRURETURING_REPORT_WAVE"):
        known = [n for group in layout["groups"].values() for n in group["members"]]
        assignments = [[scope["modules"], scope["owners"]] for scope in lanes]
        result = _archive_checks(runtime)("report-wave", [canonical, known, assignments])
        if result == "admit":
            return
        if result == "layout":
            raise ValueError("invalid report wave layout")
        raise ValueError("invalid or overlapping report wave assignment")
    # Publishers through .42 do not expose the worker admission command.
    if not canonical or len(lanes) > 64:
        raise ValueError("invalid report wave layout")
    known = {n for group in layout["groups"].values() for n in group["members"]}
    assigned, owners = set(), set()
    for scope in lanes:
        names, packs = scope["modules"], scope["owners"]
        if (not names or not set(names) <= known or assigned.intersection(names) or owners.intersection(packs)
                or len(set(names)) != len(names) or len(set(packs)) != len(packs)):
            raise ValueError("invalid or overlapping report wave assignment")
        assigned.update(names)
        owners.update(packs)


def work(root, layout, compiler_plan, lane, parent_run, parent_attempt, remote, compiler_remote, *, lanes=None):
    publisher("report")
    lanes = layout["lanes"] if lanes is None else lanes
    if not 0 <= lane < len(lanes):
        raise ValueError("worker lane is outside the report progress plan")
    canonical = layout.get("layout_kind") == "compiler-owners"
    if isinstance(lanes[lane], dict):
        check_wave(layout, lanes, canonical)
        owned = set(lanes[lane]["modules"])
        total = len(owned)
        packs = lanes[lane]["owners"]
        batch_label = f"physical owner {packs[0]}" if packs else "independently ready modules"
        sample = owned
    else:
        check_lanes(layout["groups"], lanes)
        owned = {n for g in lanes[lane] for n in layout["groups"][g]["members"]}
        total = len(owned) if canonical else len(lanes[lane])
        first_group = next(iter(lanes[lane]), None)
        batch_label = f"assigned lane {lane}, first group {first_group or 'empty'}"
        sample = layout["groups"][first_group]["members"] if first_group else ()
    progress = ReportProgress(lane, total, unit="modules" if canonical else "groups", owned=owned)
    progress.assign(batch_label, sample)
    progress.activity("validate pinned checkout and report plan")
    token = ACTIVE_PROGRESS.set(progress)
    heartbeat = threading.Thread(target=progress.heartbeat, daemon=True)
    heartbeat.start()
    phase = "failed"
    try:
        phase = run_lane(root, layout, compiler_plan, lanes[lane], parent_run, parent_attempt, remote, compiler_remote, progress)
    finally:
        progress.stop.set()
        heartbeat.join()
        ACTIVE_PROGRESS.reset(token)
        progress.emit(phase, final=True)
    if phase == "incomplete wave":
        raise RuntimeError("report wave still has unconfirmed assignments")


def cache_local_reports(root, modules, targets, names, plan, cache):
    if tracker := ACTIVE_PROGRESS.get():
        tracker.activity("verify module reports", f"{len(names)} reports including {names[0]}")
    with tempfile.TemporaryDirectory(prefix="ready-module-reports-") as directory:
        path = Path(directory) / "batch.tar.gz"
        fingerprint = report_fingerprint(plan["mathlib"], targets, names)
        descriptor = pack_shard(root, modules, names, path, fingerprint, kind="report")
        return cache(names[0], path, descriptor, names)


def published_report_index(mathlib, reports, compiler):
    index = reports.latest()
    remote = reports
    if index is None:
        index = compiler.latest()
        if index and index.get("combined_report_version"):
            index = compiler.published(index["combined_report_version"])
        if not index or index.get("kind") is not None:
            return None, compiler
        remote = compiler
    if index["mathlib"] != mathlib:
        return None, remote
    if remote is reports:
        parent = compiler.published(index["compiler_version"])
        if not parent:
            raise ValueError("published report lacks its paired compiler index")
        validate_report_pair(index, parent)
    return index, remote


def seed_published_reports(root, mathlib, modules, targets, missing, reports, compiler, seeded):
    """Recover current inputs from the promoted index while compiler owners are still pending."""
    if not missing:
        return
    try:
        index, remote = published_report_index(mathlib, reports, compiler)
        if index is None:
            return
        groups = defaultdict(set)
        for name in missing & index["targets"].keys():
            row = index["targets"][name]
            if "report_inputs" in row and targets[name]["key"] == row["key"]:
                groups[row["shard"]].add(name)
    except REPORT_READ_ERRORS as error:
        print(f"Previous report index unavailable: {error}", file=sys.stderr, flush=True)
        return
    for group, names in groups.items():
        try:
            restore_artifacts(root, modules, targets, index, names, remote, root / PROJECT_BUILD, "report",
                              restored=seeded)
        except REPORT_READ_ERRORS as error:
            print(f"Previous report shard {group} unavailable: {error}", file=sys.stderr, flush=True)
    if groups and remote is reports:
        return index


def build_ready_reports(root, modules, targets, compiler_remote, available, installed, scopes, batch):
    """Yield built reports and isolate recognized compiler misses within a batch."""
    def extract(names):
        if tracker := ACTIVE_PROGRESS.get():
            tracker.assign("independently ready", names)
        dependencies = set().union(*(scopes[n] for n in names))
        try:
            install_compilers(root, modules, targets, compiler_remote, available, dependencies, installed)
        except CompilerCacheMiss as error:
            missing_key = error.args[0]
            siblings = [n for n in names if not any(available[d].get("cache_id") == missing_key for d in scopes[n])]
            print(f"Compiler unit {missing_key} unavailable; deferred {len(names) - len(siblings)} reports.", flush=True)
            if len(siblings) == len(names):
                raise
            for name in list(available):
                if available[name].get("cache_id") == missing_key:
                    del available[name]
            if siblings:
                yield from extract(siblings)
            return
        try:
            materialize(root, names, {d for n in names for d in targets[n]["report_inputs"]})
        except PrebuiltMiss:
            if len(names) > 1:
                middle = len(names) // 2
                yield from extract(names[:middle])
                yield from extract(names[middle:])
            return
        yield names

    ready = [name for name in batch if scopes[name] <= available.keys()]
    if ready:
        yield from extract(ready)


def cache_ready_modules(root, modules, targets, compiler_remote, plan, available, installed,
                       scopes, previous, unavailable, cache, confirmed, retry_after):
    """Check independently ready inputs before any complete physical report shard is required."""

    def send(names):
        saved = cache_local_reports(root, modules, targets, names, plan, cache)
        confirmed.update(saved)
        for name in set(names) - saved:
            retry_after[name] = time.monotonic() + POLL_SECONDS

    snapshots = {n: tuple(available[d]["sha256"] for d in sorted(scope))
                 for n, scope in scopes.items() if scope <= available.keys()}
    ready = sorted(n for n, snapshot in snapshots.items()
                   if previous.get(n) != snapshot and unavailable.get(n) != snapshot)
    pending = sorted(n for n, snapshot in snapshots.items() if previous.get(n) == snapshot and n not in confirmed
                     and time.monotonic() >= retry_after.get(n, 0))
    retry = pending[:REPORTS_PER_BUILD]
    if retry:
        if tracker := ACTIVE_PROGRESS.get():
            tracker.assign("cache upload retry", retry)
        send(retry)
    batch = ready[:REPORTS_PER_BUILD]
    built = set()
    for names in build_ready_reports(root, modules, targets, compiler_remote, available, installed, scopes, batch):
        send(names)
        built.update(names)
        previous.update({n: snapshots[n] for n in names})
    for name in set(batch) - built:
        if scopes[name] <= available.keys():
            unavailable[name] = snapshots[name]
    return len(ready) > len(batch) or len(pending) > len(retry)


def local_report_hashes(root, name):
    from restore_report_progress import local_report_present
    build = root / PROJECT_BUILD
    if not local_report_present(build, name):
        return None
    return [file_digest(build / path) for path in report_paths(name)]


def resume_local_reports(root, version, targets, owned):
    # The protected reuse step writes this outside the downloaded assignment in this runner's temp directory.
    temporary = os.environ.get("RUNNER_TEMP")
    path = Path(temporary) / REUSE_CHECKPOINT if temporary else None
    if path is None or not path.is_file():
        return set(), set()
    state = read(path)
    seeded, confirmed = set(), set()
    if state.get("version") == version:
        for name in owned & state["modules"].keys():
            row = state["modules"][name]
            if row["key"] == targets[name]["key"] and row["files"] and row["files"] == local_report_hashes(root, name):
                seeded.add(name)
                if row["confirmed"]:
                    confirmed.add(name)
    return seeded, confirmed


def work_compiler_lane(root, layout, compiler_plan, scope, remote, compiler, progress, modules, targets,
                       available, physical, receipts):
    from restore_report_progress import verified_reports
    bridge = os.environ["LEAN_REPORT_CACHE_BRIDGE"]
    names = set(scope["modules"])
    version = remote.version(layout["source"])
    fact_graph = report_units.producer_fact_graph(root, targets)
    unit_rows = compiler_report_units(compiler_plan, targets, receipts, fact_keys=fact_graph[0])
    writes = {key: unit_rows[key] for key, expected in scope["unit_ids"].items()
              if key in unit_rows and unit_rows[key]["id"] == expected}
    if any(not set(u["members"]) <= names for u in writes.values()):
        return "incomplete wave"
    rows = paired_rows(compiler_plan, targets, physical, names, available)
    owners = {key: rows[key] for key in scope["owners"] if key in rows and set(rows[key]["members"]) <= names}
    plan = dict(kind="report", version=version, mathlib=layout["mathlib"], source_only=True, shards=owners)
    seeded, _ = resume_local_reports(root, version, targets, names)
    reads = {key: unit_rows[key] for key in scope["read_units"] if key in unit_rows}
    addresses = scope.get("addresses")
    cached = report_units.restore_units(root, bridge, reads, modules, names - seeded, addresses=addresses,
                                       trusted_report_cache=True)
    seeded.update(cached)
    progress.observe("restored", cached)
    members = {key: set(row["members"]) for key, row in owners.items()}
    recovered = verified_reports(root, remote, plan, modules, members, root / PROJECT_BUILD) if members else set()
    progress.recover(len(recovered))
    seeded.update(recovered)
    base = seed_published_reports(root, layout["mathlib"], modules, targets, names.intersection(scope["previous"]) - seeded,
                                  remote, compiler, seeded)
    source_rows = {key: rows[key] for key in scope.get("source_shards", ()) if key in rows}
    seeded.update(report_units.restore_source_shards(root, remote, plan, source_rows, modules, names - seeded))
    graph = {n: row["deps"] for n, row in targets.items()}
    installed = {}

    def generate(missing):
        scopes = {n: import_closure(graph, targets[n]["report_inputs"]) for n in missing}
        ready = sorted(n for n, inputs in scopes.items() if inputs <= available.keys())
        generated = set()
        if ready:
            dependencies = set().union(*(scopes[n] for n in ready))
            progress.activity("restore verified compiler inputs", f"{len(dependencies)} inputs for {len(ready)} reports")
            prepare_mathlib_archives(root, modules, dependencies)
            for batch in batched(ready, REPORTS_PER_BUILD):
                for built in build_ready_reports(root, modules, targets, compiler, available, installed, scopes, batch):
                    generated.update(built)
        return generated

    seeded.update(generate(names - seeded))

    def recover_parent_reports(missing):
        recovered = set()
        seed_published_reports(root, layout["mathlib"], modules, targets, missing, remote, compiler, recovered)
        recovered.update(generate(missing - recovered))
        return recovered

    with tempfile.TemporaryDirectory(prefix="report-parent-units-") as directory:
        downloads = (Path(directory), {})
        def restore_parent_units(missing):
            return report_units.restore_units(root, bridge, unit_rows, modules, missing,
                                              trusted_report_cache=True, downloads=downloads)

        prepared = report_units.compose_unit_facts(root, writes, fact_graph, seeded,
                                                  restore_parent_units, recover_parent_reports)
    saved = report_units.save_units(root, bridge, layout["source"], modules, writes, seeded, prepared_facts=prepared)
    progress.cached(len({n for key in saved for n in writes[key]["members"]} | cached))
    complete_groups = {key for key in members if members[key] <= recovered}
    pending = {key: len(names - recovered) for key, names in members.items()
               if key not in complete_groups and names <= seeded}
    progress.inventory(ready=sum(pending.values()))
    if pending:
        published = publish_groups(root, modules, targets, remote, plan, sorted(pending), {}, base, ready_reports=seeded)
        complete_groups.update(published)
        for key in published:
            progress.settled(conflict=False, count=pending[key])
    assigned = scope["unit_ids"].keys()
    print(f"Report worker confirmed {len(saved)}/{len(assigned)} compiler units and "
          f"{len(complete_groups)}/{len(scope['owners'])} physical Report shards.", flush=True)
    return "complete" if saved == assigned and complete_groups == set(scope["owners"]) else "incomplete wave"


def run_owner_lane(root, layout, compiler_plan, groups, parent, remote, compiler_remote, progress, modules, targets):
    from restore_report_progress import matching_groups, restore_actions, verified_reports

    explicit = isinstance(groups, dict)
    owned = set(groups["modules"]) if explicit else {n for g in groups for n in layout["groups"][g]["members"]}
    terminal = compiler_status(compiler_remote, compiler_plan, *parent)
    if terminal in ("success", "published"):
        return "handoff to final publication"
    graph = {n: row["deps"] for n, row in targets.items()}
    progress.activity("read compiler inventory", "checking warm, physical and unit receipts")
    physical = compiler_remote.confirmed(matching(compiler_plan, compiler_plan["inherited"]))
    available = warm_compilers(compiler_plan, compiler_remote)
    receipts = {}
    if explicit and "unit_ids" in groups:
        available.update(current_compilers(dict(compiler_plan, source_only=True), compiler_remote,
                                           physical_rows=physical, unit_receipts=receipts))
    else:
        available.update(current_compilers(dict(compiler_plan, source_only=True), compiler_remote, physical_rows=physical))
    if terminal and parent_state(compiler_remote, *parent) != terminal:
        raise ValueError("compiler attempt changed during the final report inventory")
    if explicit and "unit_ids" in groups:
        return work_compiler_lane(root, layout, compiler_plan, groups, remote, compiler_remote, progress, modules,
                                  targets, available, physical, receipts)
    rows = paired_rows(compiler_plan, targets, physical, owned, available)
    selected = set(groups["owners"]) if explicit else {g for g, r in rows.items() if min(r["members"]) in owned}
    # A later compiler receipt can change the partition. Only the coordinator
    # can assign the replacement pack and its complete current membership.
    rows = {g: r for g, r in rows.items() if g in selected and set(r["members"]) <= owned}
    version = remote.version(layout["source"])
    plan = dict(kind="report", version=version, mathlib=layout["mathlib"], source_only=True, shards=rows)
    legacy_names = owned.intersection(groups.get("legacy", owned)) if explicit else owned
    previous_names = owned.intersection(groups.get("previous", owned)) if explicit else owned
    seeded, confirmed = resume_local_reports(root, version, targets, owned) if explicit else (set(), set())
    if seeded:
        progress.observe("restored", confirmed)
        print(f"Retained {len(seeded)}/{len(owned)} exact local reports after setup, "
              f"including {len(confirmed)} confirmed Actions Cache modules.", flush=True)
    missing = owned - seeded
    if missing and (bridge := os.environ.get("LEAN_REPORT_CACHE_BRIDGE")):
        try:
            progress.activity("restore module cache", f"checking {len(missing)} exact report keys")
            confirmed.update(restore_actions(root, layout["mathlib"], modules, targets, missing, bridge,
                                             on_verified=lambda names: progress.observe("restored", names)))
            seeded.update(confirmed)
        except REPORT_READ_ERRORS as error:
            print(f"Existing module Actions Cache unavailable: {error}", file=sys.stderr, flush=True)
    progress.activity("recover published reports", "checking existing Release reports")
    if legacy_names - seeded and (legacy := remote.publication_layout(version, LAYOUT)):
        old_rows, selections = matching_groups(legacy, layout["source"], layout["mathlib"], legacy_names - seeded, targets)
        if old_rows:
            legacy_hits = verified_reports(root, remote, dict(plan, shards=old_rows), modules, selections, root / PROJECT_BUILD)
            seeded.update(legacy_hits)
    base = seed_published_reports(root, layout["mathlib"], modules, targets, previous_names - seeded, remote, compiler_remote, seeded)
    progress.observe("release", seeded - confirmed)
    members = {g: set(row["members"]) for g, row in rows.items()}
    if members:
        progress.activity("verify physical report shards", f"{len(members)} owners including {min(members)}")
    with report_cache_batch(plan, targets) as cache:
        def cache_verified(group, archive, row, names):
            confirmed.update(cache(group, archive, row, names))
        recovered = (verified_reports(root, remote, plan, modules, members,
                                      verified_shard=cache_verified if cache else None) if members else set())
        progress.observe("release", recovered)
        progress.recover(len(recovered))
        installed, previous, unavailable, retry = {}, {}, {}, {}
        scopes = {n: import_closure(graph, targets[n]["report_inputs"]) for n in owned}
        missing = owned - seeded - recovered
        ready_inputs = {d for n in missing if scopes[n] <= available.keys() for d in scopes[n]}
        prepare_mathlib_archives(root, modules, ready_inputs)
        if cache:
            for batch in batched(sorted(seeded - confirmed - recovered), REPORTS_PER_BUILD):
                progress.assign("recovered reports", batch)
                confirmed.update(cache_local_reports(root, modules, targets, batch, plan, cache))
            # Physical groups may be larger than an extraction batch. Iterate
            # over the finite assignment just once, including any surviving siblings.
            for batch in batched(sorted(owned - seeded - recovered), REPORTS_PER_BUILD):
                cache_ready_modules(root, modules, targets, compiler_remote, plan, available, installed,
                                    {n: scopes[n] for n in batch}, previous, unavailable, cache, confirmed, retry)
    produced = seeded | previous.keys()
    progress.cached(len(confirmed))
    ready_members = {n for names in members.values() if (names - produced).isdisjoint(unavailable)
                     and all(scopes[m] <= available.keys() for m in names - produced) for n in names}
    progress.inventory(ready=len(ready_members - recovered))
    if isinstance(compiler_remote, ReportCompilerInputs):
        with progress.lock:
            progress.ready_modules = sum(scopes[n] <= available.keys() for n in owned - confirmed - recovered)
            progress.unit_inputs = compiler_remote.unit_count
    progress.emit()
    for group, names in members.items():
        if names <= recovered:
            continue
        progress.assign(f"physical owner {group}", names)
        missing = names - produced
        needed = set().union(*(scopes[n] for n in missing))
        if not needed <= available.keys() or missing.intersection(unavailable):
            continue
        try:
            install_compilers(root, modules, targets, compiler_remote, available, needed, installed)
            saved_groups = publish_groups(root, modules, targets, remote, plan, [group],
                                          {n: targets[n]["report_inputs"] for n in names}, base,
                                          ready_reports=names & produced, cache_confirmed=confirmed)
        except (CompilerCacheMiss, PrebuiltMiss) as error:
            print(f"Report pack {group} deferred until a new inventory: {error}", flush=True)
            continue
        if group not in saved_groups:
            # An immutable-name conflict can still contain the exact requested reports.
            progress.activity("recover conflicting physical report shard", group)
            hits = verified_reports(root, remote, dict(plan, shards={group: rows[group]}), modules, {group: names})
            if hits != names:
                raise ValueError("conflicting report shard does not supply its assigned modules: " + group)
        progress.settled(conflict=False, count=len(names - recovered))
        recovered.update(names)
        progress.cached(len(confirmed))
        progress.emit()
    outstanding = owned - (confirmed if cache else (recovered | confirmed))
    missing_groups = {g for g in selected if g not in members or not members[g] <= recovered}
    if outstanding:
        if pending_upload := outstanding.intersection(retry.keys() | recovered | seeded):
            progress.activity("wait for module cache retry", f"{len(pending_upload)} reports including {min(pending_upload)}")
        else:
            progress.waiting(outstanding, scopes, available, unavailable, seeded | previous.keys())
    elif missing_groups:
        progress.activity("wait for physical compiler owner", min(missing_groups))
    if explicit and (outstanding or missing_groups):
        return "incomplete wave"
    if terminal:
        return f"compiler {terminal}"
    return "complete"


def run_lane(root, layout, compiler_plan, groups, parent_run, parent_attempt, remote, compiler_remote, progress):
    next_check = time.monotonic() + POLL_SECONDS
    terminal = compiler_status(compiler_remote, compiler_plan, parent_run, parent_attempt)
    if terminal in ("success", "published"):
        return "handoff to final publication"
    modules, targets = check_inputs(root, layout["source"], compiler_plan)
    check_layout(layout, compiler_plan, targets)
    version = remote.version(layout["source"])
    canonical = layout.get("layout_kind") == "compiler-owners"
    if not remote.matches_publication_layout(version, OWNER_LAYOUT if canonical else LAYOUT, layout):
        raise ValueError("worker layout differs from the primary report Release")
    if canonical:
        return run_owner_lane(root, layout, compiler_plan, groups, (parent_run, parent_attempt), remote,
                              compiler_remote, progress, modules, targets)
    plan = partial_plan(layout, version, groups)
    from restore_report_progress import verified_reports
    members = {group: set(shard["members"]) for group, shard in plan["shards"].items()}
    with report_cache_batch(plan, targets) as cache:
        verified = verified_reports(root, remote, plan, modules, members, **({"verified_shard": cache} if cache else {}))
    pending = {group for group, names in members.items() if not names <= verified}
    progress.inventory(recovered=len(members) - len(pending))
    if not pending:
        progress.inventory(ready=0)
        return "complete"

    graph = {name: row["deps"] for name, row in targets.items()}
    inputs = {n: targets[n]["report_inputs"] for g in pending for n in plan["shards"][g]["members"]}
    scopes = {g: import_closure(graph, {n for member in plan["shards"][g]["members"] for n in inputs[member]})
              for g in pending}
    warm = warm_compilers(compiler_plan, compiler_remote)
    try:
        base = remote.latest()
    except REPORT_READ_ERRORS as error:
        print(f"Previous report index unavailable: {error}", file=sys.stderr, flush=True)
        base = None
    if base is not None and base["mathlib"] != plan["mathlib"]:
        base = None
    installed = {}
    blocked = {}
    first = True
    while pending:
        if time.monotonic() >= next_check:
            terminal = compiler_status(compiler_remote, compiler_plan, parent_run, parent_attempt)
            if terminal in ("success", "published"):
                return "handoff to final publication"
        # The initial check covers a short setup; each later poll needs a new observation.
        next_check = 0
        current = current_compilers(dict(compiler_plan, source_only=True), compiler_remote)
        available = {**warm, **current}
        if terminal is not None:
            # Bracket the last physical inventory with the run/attempt check.
            # A concurrent rerun must not supply inputs to this final pass.
            if parent_state(compiler_remote, parent_run, parent_attempt) != terminal:
                raise ValueError("compiler attempt changed during the final report inventory")
        for group, (snapshot, _) in list(blocked.items()):
            if scopes[group] <= available.keys() and any(available[n]["sha256"] != sha for n, sha in snapshot.items()):
                del blocked[group]
        ready = sorted(g for g in pending - blocked.keys() if scopes[g] <= available.keys())
        progress.inventory(ready=len(ready), input_misses=len(blocked))
        progress.emit()
        next_poll = time.monotonic() + POLL_SECONDS
        for batch in build_batches(ready, members, first=first):
            progress.assign(f"physical group {batch[0]}", set().union(*(members[g] for g in batch)))
            needed = set().union(*(scopes[g] for g in batch))
            install_compilers(root, modules, targets, compiler_remote, available, needed, installed)
            misses = publish_ready(root, modules, targets, remote, plan, batch, inputs, base, progress)
            for group, reason in misses.items():
                blocked[group] = ({n: available[n]["sha256"] for n in scopes[group]}, reason)
            pending.difference_update(set(batch) - misses.keys())
            progress.emit("first batch" if first else "progress", force=first)
            first = False
            if terminal is None and time.monotonic() >= next_poll:
                break
        if pending and not ready:
            progress.waiting(pending, scopes, available, blocked, set())
        if terminal is not None:
            print(f"Compiler attempt {parent_run}/{parent_attempt} {terminal}. "
                  f"{len(pending)} pending groups in {version}/{LAYOUT}.", flush=True)
            for group in sorted(pending):
                if group in blocked:
                    print(f"{group}: compiler input still requires a rebuild: {blocked[group][1]}", flush=True)
                    continue
                missing = sorted(scopes[group] - available.keys())
                print(f"{group}: {len(missing)} missing compiler prerequisites"
                      + (" including " + ", ".join(missing[:5]) if missing else " (ready to retry)"), flush=True)
            return f"compiler {terminal}"
        if ready:
            continue
        # Spread idle polls and cap their aggregate rate as the matrix widens.
        delay = max(POLL_SECONDS, remote.lanes * 3) + (remote.lane or 0) % 17
        time.sleep(min(delay, host.remaining(compiler_remote.deadline)))
    return "deferred to final publication" if progress.conflicts or progress.input_misses else "complete"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("extract", help="invoke the source-pinned prebuilt report materializer")
    planning = commands.add_parser("prepare")
    planning.add_argument("--source", required=True)
    planning.add_argument("--workers", type=int, required=True)
    planning.add_argument("--output", type=Path, required=True)
    planning.add_argument("--exclude-modules", type=Path, help="JSON list of module names currently in flight")
    worker = commands.add_parser("work")
    worker.add_argument("--plan", type=Path, required=True)
    worker.add_argument("--lane", type=int, required=True)
    worker.add_argument("--parent-run", type=int, required=True)
    worker.add_argument("--parent-attempt", type=int, required=True)
    final = commands.add_parser("cache-final-lane")
    final.add_argument("--plan", type=Path, required=True)
    final.add_argument("--lane", type=int, required=True)
    for command in (planning, worker):
        command.add_argument("--compiler-plan", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "cache-final-lane":
        # The pinned lane writer rechecks the complete checkout inside work().
        if os.environ.get("TRURETURING_REPORT_TARGETS"):
            import lean_module_cache
            lean_module_cache.checkout_targets = checkout_targets
        cache_final_lane(ROOT, read(args.plan), args.lane)
        return
    if args.command == "extract":
        from lean_generation_facets import materialize as pinned_materialize
        request = json.load(sys.stdin)
        try:
            pinned_materialize(Path.cwd(), request["reports"], set(request["inputs"]), prebuilt=True)
        except subprocess.CalledProcessError as error:
            raise SystemExit(error.returncode)
        return
    compiler_plan = read(args.compiler_plan)
    if args.command == "prepare":
        layout = prepare(ROOT, args.source, compiler_plan, args.workers, Remote(ROOT, kind="report"),
                         int(os.environ["PARENT_RUN"]), int(os.environ["PARENT_ATTEMPT"]), compiler_remote=ReportCompilerInputs(ROOT),
                         exclude=read(args.exclude_modules) if args.exclude_modules else ())
        write(args.output, layout)
        if output := os.environ.get("GITHUB_OUTPUT"):
            matrix = {"include": [{"lane": lane} for lane in range(len(layout["lanes"]))]}
            with open(output, "a", encoding="utf-8") as stream:
                print("matrix=" + json.dumps(matrix, separators=(",", ":")), file=stream)
                print("has_work=" + str(bool(matrix["include"])).lower(), file=stream)
    else:
        execution = read(args.plan)
        if args.parent_run < 1 or args.parent_attempt < 1:
            parser.error("parent run and attempt must be positive")
        layout = execution.get("layout", execution)
        lanes = execution["lanes"]
        compiler_remote = (ReportCompilerInputs(ROOT, execution["unit_inventory"])
                           if execution.get("unit_inventory") else Remote(ROOT))
        if "layout" in execution:
            if execution["parent"] != {"run": args.parent_run, "attempt": args.parent_attempt}:
                raise ValueError("report worker assignment belongs to another compiler attempt")
            compiler_remote.assembly_origins.update(execution["compiler_origins"])
        remote = Remote(ROOT, kind="report", lane=args.lane, lanes=len(lanes))
        work(ROOT, layout, compiler_plan, args.lane, args.parent_run, args.parent_attempt, remote, compiler_remote, lanes=lanes)


if __name__ == "__main__":
    main()
