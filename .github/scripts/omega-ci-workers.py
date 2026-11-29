"""Plan bounded Actions matrices and verify each frozen assignment's receipts."""
import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
import hashlib
import heapq
import importlib
import json
import math
import os
from pathlib import Path

compiler = importlib.import_module("compiler-release-coordinator")
# Actions accepts at most 256 matrix jobs in a single workflow job.
MATRIX_LIMIT = 256


def dump(path, value):
    path.write_text(json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n")


def batches(units, unit_size=8):
    deps = {key: row["deps"] for key, row in units.items()}
    if {dep for parents in deps.values() for dep in parents} - deps.keys():
        raise ValueError("Omega plan omits a prerequisite")
    order = list(TopologicalSorter(deps).static_order())
    if len(order) <= unit_size:
        return [[order], [], []]
    # Measure the two sides of each possible cut on the actual dependency graph.
    # Bitsets count shared ancestors once even when multiple imports reach them.
    indexes = {key: index for index, key in enumerate(order)}
    children = defaultdict(list)
    for key, parents in deps.items():
        for parent in parents:
            children[parent].append(key)

    def reachability(keys, neighbors):
        bits = {}
        counts = {}
        for key in keys:
            reached = 1 << indexes[key]
            for other in neighbors[key]:
                reached |= bits[other]
            bits[key] = reached
            counts[key] = reached.bit_count()
        return counts

    ancestors = reachability(order, deps)
    followers = reachability(reversed(order), children)
    # Widely shared prerequisites belong early; high fan-in joins belong late.
    # Try thresholds around the average side of a square cut and choose the
    # smallest achievable largest connected assignment. Edges never point back.
    scale = 1 << ((len(order).bit_length() - 1) // 2)
    thresholds = sorted({max(2, scale // 2), scale, scale * 2, scale * 4})
    best = None
    score = None
    for shared in thresholds:
        for joined in thresholds:
            levels = {key: 0 if followers[key] >= shared else 2 if ancestors[key] >= joined else 1
                      for key in order}
            candidate = split_components(order, deps, levels, max(unit_size, math.isqrt(len(order))))
            active = [wave for wave in candidate if wave]
            largest = [max(map(len, wave)) for wave in active]
            cost = (sum(largest), max(largest), sum(map(len, active)))
            if score is None or cost < score:
                best, score = active, cost
    return best + [[] for _ in range(3 - len(best))]


def split_components(order, deps, levels, batch_size):
    graph = defaultdict(set)
    for key, parents in deps.items():
        for parent in parents:
            if levels[parent] == levels[key]:
                graph[key].add(parent)
                graph[parent].add(key)
    waves = []
    for wave in range(3):
        remaining = {key for key, level in levels.items() if level == wave}
        components = []
        # Deterministic component membership and assignment for replay.
        for key in order:
            if key not in remaining:
                continue
            remaining.remove(key)
            component = set()
            pending = [key]
            while pending:
                node = pending.pop()
                component.add(node)
                adjacent = graph[node] & remaining
                remaining.difference_update(adjacent)
                pending.extend(adjacent)
            components.append(component)
        if not components:
            waves.append([])
            continue
        # Fill each runner with a batch of small independent components. A component
        # larger than the target keeps its owner. This avoids a job per tiny leaf
        # just because a large connected component inflated the average.
        loads = []
        owner = {}
        count = 0
        for component in sorted(components, key=len, reverse=True):
            if loads and (loads[0][0] + len(component) <= batch_size or count == MATRIX_LIMIT):
                load, slot = heapq.heappop(loads)
            else:
                load, slot = 0, count
                count += 1
            owner.update((key, slot) for key in component)
            heapq.heappush(loads, (load + len(component), slot))
        groups = [[] for _ in loads]
        for key in order:
            if key in owner:
                groups[owner[key]].append(key)
        waves.append(groups)
    return waves


def identity(plan):
    return {
        "repository": os.environ["GITHUB_REPOSITORY"],
        "sha": os.environ["GITHUB_SHA"],
        "run": int(os.environ["GITHUB_RUN_ID"]),
        "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "plan": hashlib.sha256(plan.read_bytes()).hexdigest(),
    }


def layout(plan):
    data = compiler.read(plan)
    waves = batches(data["compiler_dag"]["units"])
    # Include setup once per worker and never assign a zero-second budget.
    group_count = sum(len(wave) for wave in waves)
    total_units = sum(len(group) for wave in waves for group in wave)
    setup_weight = max(1, math.ceil(total_units / group_count))
    assignments = {}
    consumed = 0
    weight = total_units + setup_weight * group_count
    seconds = 120 * 60
    for wave, groups in enumerate(waves):
        for slot, keys in enumerate(groups):
            next_count = consumed + len(keys) + setup_weight
            allowance = (next_count * seconds // weight) - (consumed * seconds // weight)
            assignments[f"{wave}-{slot}"] = {"wave": wave, "keys": keys, "seconds": allowance}
            consumed = next_count
    return assignments


def publish_plan(plan):
    assignments = layout(plan)
    dump(plan.parent / "workers.json", assignments)
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        for wave in range(3):
            rows = [{"batch": key} for key, item in assignments.items() if item["wave"] == wave]
            print(f"wave{wave}={json.dumps({'include': rows}, separators=(',', ':'))}", file=stream)
            print(f"used{wave}={'true' if rows else 'false'}", file=stream)


def complete(plan, assignments, parts, expected):
    """Require the assigned outputs from each producing job in this run."""
    data = compiler.read(plan)
    origin = identity(plan)
    found = {directory.name for directory in parts.iterdir()} if parts.is_dir() else set()
    if found != set(expected):
        raise ValueError(f"Omega result group mismatch: missing {set(expected)-found}, extra {found-set(expected)}")
    receipts = {}
    for batch in sorted(expected):
        folder = parts / batch
        result_file = folder / "result.json"
        result = compiler.read(result_file)
        claim = dict(origin, batch=batch, result=hashlib.sha256(result_file.read_bytes()).hexdigest())
        if compiler.read(folder / "receipt.json") != claim or set(result) != set(assignments[batch]["keys"]):
            raise ValueError(f"Omega result does not match run, plan, or assignment {batch}")
        compiler.validate_receipts(data, result)
        if result.keys() & receipts.keys():
            raise ValueError("duplicate Omega worker receipt")
        receipts.update(result)
    return receipts


def prepare(plan, batch, parts, destination):
    data = compiler.read(plan)
    units = data["compiler_dag"]["units"]
    assignments = compiler.read(plan.parent / "workers.json")
    item = assignments[batch]
    previous = {key for key, other in assignments.items() if other["wave"] < item["wave"]}
    receipts = complete(plan, assignments, parts, previous)
    schedule = compiler.ReadyUnits(units, item["keys"], receipts)
    needed = schedule.dependency_receipts(item["keys"])
    ordered = []
    while schedule.waiting:
        ready = schedule.take_units(8, slots=1)
        if not ready:
            raise ValueError(f"Omega batch {batch} lacks prerequisite receipts")
        ordered.extend(ready)
        # The worker executes these units serially and checks each actual receipt.
        schedule.receipts.update(dict.fromkeys(ready))
    if len(ordered) != len(item["keys"]) or set(ordered) != set(item["keys"]):
        raise ValueError("Omega assignment differs from its scheduled units")
    destination.mkdir(parents=True)
    dump(destination / "assignment.json", ordered)
    dump(destination / "receipts.json", needed)
    roots = sorted({units[key]["module"] for key in ordered
                    if units[key]["module"].split(".")[0] in {"D5", "Reg", "Trureturing"}})
    (destination / "targets.txt").write_text("".join(name + "\n" for name in roots))
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"minutes={item['seconds'] / 60}", file=output)
        print(f"verify-release={'true' if data['verify_release'] else 'false'}", file=output)
        if roots:
            print(f"targets-file={destination/'targets.txt'}", file=output)


def seal(plan, batch, result):
    rows = compiler.read(result)
    assignments = compiler.read(plan.parent / "workers.json")
    if set(rows) != set(assignments[batch]["keys"]):
        raise ValueError(f"Omega worker {batch} did not produce its assigned results")
    compiler.validate_receipts(compiler.read(plan), rows)
    claim = dict(identity(plan), batch=batch, result=hashlib.sha256(result.read_bytes()).hexdigest())
    dump(result.parent / "receipt.json", claim)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="operation", required=True)
    for name in ("plan", "prepare", "seal", "collect"):
        sub = commands.add_parser(name)
        sub.add_argument("plan", type=Path)
        if name in ("prepare", "seal"):
            sub.add_argument("batch")
        if name in ("prepare", "collect"):
            sub.add_argument("parts", type=Path)
        if name in ("prepare", "seal"):
            sub.add_argument("destination", type=Path)
    args = parser.parse_args()
    if args.operation == "plan":
        publish_plan(args.plan)
    elif args.operation == "prepare":
        prepare(args.plan, args.batch, args.parts, args.destination)
    elif args.operation == "seal":
        seal(args.plan, args.batch, args.destination)
    else:
        assignments = compiler.read(args.plan.parent / "workers.json")
        receipts = complete(args.plan, assignments, args.parts, assignments)
        if receipts.keys() != compiler.read(args.plan)["compiler_dag"]["units"].keys():
            raise ValueError("Omega workers did not complete the entire plan")


if __name__ == "__main__":
    main()
