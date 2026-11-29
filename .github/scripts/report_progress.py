"""Publish independently ready report batches from one protected compiler source."""

import argparse
from collections import defaultdict
from itertools import batched
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import time

ROOT = Path(os.environ.get("GITHUB_WORKSPACE") or Path(__file__).resolve().parents[2]).resolve()
sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))

from lean_artifact_inventory import PROJECT_BUILD, import_closure
from lean_cache import publication_mathlib
import lean_cache_release as host
from lean_compile_layers import checkout
from lean_generation_checkpoints import publisher
from lean_generation_facets import materialize
from lean_generation_index import read
from lean_generation_plan import digest, write
from lean_module_cache import (
    REPORT_READ_ERRORS, SCHEMA, expanded, matching, restore_artifacts, shard_fingerprint,
    checkout_targets,
)
from lean_module_remote import CAPACITY, Remote, select_receipts
from lean_module_shards import pack_shard
from lean_release_index import valid_digest


LAYOUT = "report-progress-v1.json"
SCHEMA_PROGRESS = "report-progress-v1"
PARENT = ".github/workflows/cache-release-publish.yml"
REPORTS_PER_GROUP = 16
GROUPS_PER_BUILD = 4
POLL_SECONDS = 30


def report_keys(targets):
    keys = {name: row["key"] for name, row in targets.items() if "report_inputs" in row}
    for name, key in keys.items():
        inputs = targets[name]["report_inputs"]
        if not valid_digest(key) or name not in inputs or not set(inputs) <= targets.keys():
            raise ValueError("invalid exact report inputs: " + name)
    return keys


def check_inputs(root, source, compiler_plan):
    if not isinstance(source, str) or not re.fullmatch(r"[0-9a-f]{40}", source) or checkout(root) != source:
        raise ValueError("report checkout differs from its pinned source")
    mathlib, version = publication_mathlib(root)
    if (compiler_plan.get("schema") != SCHEMA or compiler_plan.get("kind") != "compiler"
            or compiler_plan.get("source") != source or compiler_plan.get("version") != "lean-modules-" + source
            or compiler_plan.get("mathlib") != mathlib or compiler_plan.get("mathlib_version") != version):
        raise ValueError("compiler plan differs from the report checkout")
    modules, targets = checkout_targets(root, kind="report")
    expected = {name: (row.get("compiler_input", row["key"]), row["deps"]) for name, row in targets.items()}
    actual = {name: (row["key"], row["deps"]) for name, row in compiler_plan["targets"].items()}
    if actual != expected:
        raise ValueError("compiler target inputs differ from the report checkout")
    return modules, targets


def make_layout(compiler_plan, targets, workers):
    if not 1 <= workers <= 256:
        raise ValueError("worker count must be within the Actions matrix limit")
    keys = report_keys(targets)
    # Put earlier compiler units first within each namespace. Bound the group
    # size and give already usable compiler inputs their own groups.
    unit_ranks = {name: unit["rank"] for unit in compiler_plan.get("compiler_dag", {}).get("units", {}).values()
                  for name in unit["members"]}
    by_shard = defaultdict(list)
    owners = {n: s for s, row in compiler_plan["shards"].items() for n in row["members"]}
    for name in sorted(keys):
        owner = compiler_plan["targets"][name]["shard"]
        if owners.get(name) != owner:
            raise ValueError("compiler shard disagrees with its target: " + name)
        cold = any(n in unit_ranks for n in targets[name]["report_inputs"])
        by_shard[owner, cold].append(name)

    groups = {}
    positions = defaultdict(int)
    for (owner, _cold), names in sorted(by_shard.items()):
        ordered = sorted(names, key=lambda name: (-unit_ranks.get(name, 0), name))
        for members in batched(ordered, REPORTS_PER_GROUP):
            fingerprint = shard_fingerprint(compiler_plan["mathlib"], targets, members, "report")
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


def check_layout(layout, compiler_plan, targets):
    expected = make_layout(compiler_plan, targets, len(layout["lanes"]) or 1)
    parent = layout.get("compiler_parent")
    if (not isinstance(parent, dict) or parent.keys() != {"run", "attempt"}
            or any(type(value) is not int or value < 1 for value in parent.values())):
        raise ValueError("invalid recorded compiler run or attempt")
    if layout != dict(expected, compiler_parent=parent):
        raise ValueError("report progress layout differs from the pinned inputs or partition")


def prepare(root, source, compiler_plan, workers, remote, parent_run, parent_attempt):
    publisher("report")
    if any(type(value) is not int or value < 1 for value in (parent_run, parent_attempt)):
        raise ValueError("invalid compiler run or attempt")
    if not 1 <= workers <= 256:
        raise ValueError("worker count must be within the Actions matrix limit")
    _, targets = check_inputs(root, source, compiler_plan)
    version = remote.version(source)
    layout = remote.publication_layout(version, LAYOUT)
    if layout is None:
        # The pinned tool normally reserves primary space for its own metadata.
        # Reserve this additional layout before matrix workers can write assets.
        _, assets = remote.catalog(version, create=True)
        if starter := assets.get(LAYOUT):
            if starter["state"] != "starter" or starter["size"] != 0 or starter["name"] != LAYOUT:
                raise ValueError("unexpected existing report progress metadata")
            url = f'https://api.github.com/repos/{host.REPO}/releases/assets/{starter["id"]}'
            with remote.http.request(url, method="DELETE"):
                pass
            _, assets = remote.catalog(version, refresh=True)
        if len(assets) >= CAPACITY:
            raise ValueError("primary report Release has no room for the progress layout")
        layout = make_layout(compiler_plan, targets, workers)
        layout["compiler_parent"] = {"run": parent_run, "attempt": parent_attempt}
        remote.save_publication_layout(version, layout, LAYOUT)
        remote.catalog(version, refresh=True)
        if remote.publication_layout(version, LAYOUT) != layout:
            raise ValueError("primary report progress layout readback differs")
    else:
        check_layout(layout, compiler_plan, targets)
    return layout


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


def current_compilers(plan, remote):
    dag = plan.get("compiler_dag", {})
    if not dag.get("coherent"):
        scoped = expanded(plan, remote.splits(plan))
        return {n: row for row in matching(scoped, remote.partials(scoped)).values() for n in row["members"]}
    physical = remote.physical_checkpoints(plan)
    # Report workers only read durable compiler shards. Derive the coherent
    # receipt chain from their manifests without listing the compiler's private
    # Actions checkpoints or depending on their eviction policy.
    receipts = select_receipts(plan, {}, physical) if physical else {}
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
            for name in row["members"]:
                rows.setdefault(name, row)
    return rows


def exact_compilers(plan, remote):
    index = remote.published(plan["version"])
    if index is None:
        return None
    targets = index["targets"]
    planned = plan["targets"]
    if (any(index.get(field) != plan[field] for field in ("schema", "version", "source", "mathlib"))
            or index.get("kind") not in (None, "compiler") or targets.keys() != planned.keys()
            or any(row.get("compiler_input", row["key"]) != planned[n]["key"] for n, row in targets.items())
            or (plan.get("compiler_dag", {}).get("coherent") and index.get("compiler_imports_verified") != 1)):
        raise ValueError("published compiler index differs from the pinned inputs")
    rows = remote.confirmed(index["shards"])
    return {n: rows[t["shard"]] for n, t in targets.items()
            if t["shard"] in rows and n in rows[t["shard"]]["members"]}


def install_compilers(root, modules, targets, remote, available, needed, installed):
    destination = root / PROJECT_BUILD
    if any(available[n].get("artifact_kind") not in (None, "compiler") for n in needed):
        raise ValueError("invalid report compiler prerequisite kind")
    for kind in (None, "compiler"):
        selected = {n: available[n] for n in needed if available[n].get("artifact_kind") == kind
                    and installed.get(n) != available[n]["sha256"]}
        if not selected:
            continue
        owners = {n: row["version"] + "/" + row["asset"] for n, row in selected.items()}
        index = {"schema": SCHEMA, "kind": kind, "shards": {owners[n]: row for n, row in selected.items()},
                 "targets": {n: dict(targets[n], shard=owners[n]) for n in selected}}
        restored = restore_artifacts(root, modules, targets, index, selected.keys(), remote, destination, "compiler")
        if restored != selected.keys():
            raise ValueError("incomplete report compiler prerequisites")
        installed.update((n, selected[n]["sha256"]) for n in restored)


def publish_groups(root, modules, targets, remote, plan, groups, inputs, base):
    reports = {n for group in groups for n in plan["shards"][group]["members"]}
    restored = set()
    try:
        restore_artifacts(root, modules, targets, base, reports, remote, root / PROJECT_BUILD, "report",
                          restored=restored)
    except REPORT_READ_ERRORS as error:
        print(f"Previous reports unavailable: {error}", file=sys.stderr, flush=True)
    pending = reports - restored
    if pending:
        materialize(root, sorted(pending), {n for report in pending for n in inputs[report]}, prebuilt=True)
    with tempfile.TemporaryDirectory(prefix="report-progress-") as directory:
        for group in groups:
            shard = plan["shards"][group]
            path = Path(directory) / shard["asset"]
            archive = pack_shard(root, modules, shard["members"], path, shard["fingerprint"], kind="report")
            saved = remote.save(plan, group, path, dict(shard, **archive, version=plan["version"]))
            if saved["sha256"] != archive["sha256"] or saved["bytes"] != archive["bytes"]:
                raise ValueError("saved early report payload differs: " + group)
            print(f'Early report {group}: {len(shard["members"])} modules, sha256 {saved["sha256"]}', flush=True)
            path.unlink()


def work(root, layout, compiler_plan, lane, parent_run, parent_attempt, remote, compiler_remote):
    publisher("report")
    modules, targets = check_inputs(root, layout["source"], compiler_plan)
    check_layout(layout, compiler_plan, targets)
    if not 0 <= lane < len(layout["lanes"]):
        raise ValueError("worker lane is outside the report progress plan")
    version = remote.version(layout["source"])
    if remote.publication_layout(version, LAYOUT) != layout:
        raise ValueError("worker layout differs from the primary report Release")
    plan = partial_plan(layout, version, layout["lanes"][lane])
    pending = plan["shards"].keys() - matching(plan, remote.partials(plan)).keys()
    if not pending:
        return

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
    exact = None
    while pending:
        terminal = parent_state(compiler_remote, parent_run, parent_attempt)
        if terminal is not None and terminal != "success":
            print(f"Compiler attempt {parent_run}/{parent_attempt} ended with {terminal}", flush=True)
            return
        if exact is None:
            # Candidate discovery refreshes Release metadata before an exact
            # index that may have been promoted since the preceding poll.
            current = current_compilers(dict(compiler_plan, source_only=True), compiler_remote)
            exact = exact_compilers(compiler_plan, compiler_remote)
        available = exact if exact is not None else {**warm, **current}
        ready = sorted(g for g in pending if scopes[g] <= available.keys())
        for batch in batched(ready, GROUPS_PER_BUILD):
            needed = set().union(*(scopes[g] for g in batch))
            install_compilers(root, modules, targets, compiler_remote, available, needed, installed)
            publish_groups(root, modules, targets, remote, plan, batch, inputs, base)
            pending.difference_update(batch)
        if not pending:
            return
        if terminal is not None:
            print(f"Compiler attempt {parent_run}/{parent_attempt} {terminal}. "
                  f"{len(pending)} early report groups lack compiler prerequisites.", flush=True)
            if terminal == "success" and exact is not None:
                raise ValueError("verified compiler publication omits required report compiler artifacts")
            return
        print(f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} "
              f"Lane {lane}: {len(pending)} early report groups waiting for compiler shards", flush=True)
        time.sleep(min(POLL_SECONDS, host.remaining(compiler_remote.deadline)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    planning = commands.add_parser("prepare")
    planning.add_argument("--source", required=True)
    planning.add_argument("--workers", type=int, required=True)
    planning.add_argument("--output", type=Path, required=True)
    worker = commands.add_parser("work")
    worker.add_argument("--plan", type=Path, required=True)
    worker.add_argument("--lane", type=int, required=True)
    worker.add_argument("--parent-run", type=int, required=True)
    worker.add_argument("--parent-attempt", type=int, required=True)
    for command in (planning, worker):
        command.add_argument("--compiler-plan", type=Path, required=True)
    args = parser.parse_args()
    compiler_plan = read(args.compiler_plan)
    if args.command == "prepare":
        layout = prepare(ROOT, args.source, compiler_plan, args.workers, Remote(ROOT, kind="report"),
                         int(os.environ["PARENT_RUN"]), int(os.environ["PARENT_ATTEMPT"]))
        write(args.output, layout)
        if output := os.environ.get("GITHUB_OUTPUT"):
            matrix = {"include": [{"lane": lane} for lane in range(len(layout["lanes"]))]}
            with open(output, "a", encoding="utf-8") as stream:
                print("matrix=" + json.dumps(matrix, separators=(",", ":")), file=stream)
                print("has_work=" + str(bool(matrix["include"])).lower(), file=stream)
    else:
        layout = read(args.plan)
        if args.parent_run < 1 or args.parent_attempt < 1:
            parser.error("parent run and attempt must be positive")
        remote = Remote(ROOT, kind="report", lane=args.lane, lanes=len(layout["lanes"]))
        work(ROOT, layout, compiler_plan, args.lane, args.parent_run, args.parent_attempt, remote, Remote(ROOT))


if __name__ == "__main__":
    main()
