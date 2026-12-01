"""Plan bounded Actions matrices and verify each frozen assignment's receipts."""
import argparse
from collections import defaultdict
from graphlib import CycleError, TopologicalSorter
import hashlib
import heapq
import importlib
import json
import math
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/D5Checks"))
from host_lake import unit_profile

compiler = importlib.import_module("compiler-release-coordinator")
# Actions accepts at most 256 matrix jobs in a single workflow job.
MATRIX_LIMIT = 256
MIN_BATCH_SIZE = 8
LARGE_HOSTED_AUDIT = 60
LARGE_PAIRED_AUDIT = 32


def dump(path, value):
    path.write_text(json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n")


def batches(units, unit_size=MIN_BATCH_SIZE):
    deps = {key: row["deps"] for key, row in units.items()}
    if {dep for parents in deps.values() for dep in parents} - deps.keys():
        raise ValueError("Omega plan omits a prerequisite")
    order = list(TopologicalSorter(deps).static_order())
    if not order:
        return [[], [], []]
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


def current_identity(plan):
    return {
        "repository": os.environ["GITHUB_REPOSITORY"],
        "sha": os.environ["GITHUB_SHA"],
        "run": int(os.environ["GITHUB_RUN_ID"]),
        "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "plan": hashlib.sha256(plan.read_bytes()).hexdigest(),
    }


def plan_identity(plan):
    current = current_identity(plan)
    start = compiler.read(plan.parent / "origin.json")
    attempt = start.get("attempt")
    expected = dict(current, attempt=attempt)
    artifact = os.environ["OMEGA_PLAN_ARTIFACT"]
    if (type(attempt) is not int or not 1 <= attempt <= current["attempt"] or start != expected
            or artifact != f"omega-consumer-plan-{attempt}"):
        raise ValueError("downloaded Omega plan differs from its selected artifact, run or commit")
    return dict(start, plan_attempt=attempt)


def audit_load(keys, units):
    imports = defaultdict(set)
    for key in keys:
        unit = units[key]
        if unit["kind"] != "audit":
            continue
        basis = (unit["module"],) if unit.get("basis_only") else tuple(unit.get("basis", ()))
        for backend in unit.get("comparisons", ()):
            imports[backend, basis].update(unit["owners"])
    sizes = [len(basis) + len(owners) for (_, basis), owners in imports.items()]
    hosted = {basis: len(basis) + len(owners) for (backend, basis), owners in imports.items()
              if backend == "hosted"}
    paired = {basis: len(imports["hosted", basis] & imports.get(("strict", basis), set())) for basis in hosted}
    hosted_size = max(hosted.values(), default=0)
    paired_size = max(paired.values(), default=0)
    # Distinct import environments run separate comparisons in the same worker.
    # Count a hosted environment only once when its owners also get paired replay.
    mixed_large = any(hosted_count * LARGE_PAIRED_AUDIT + paired_count * LARGE_HOSTED_AUDIT
                      >= 2 * LARGE_HOSTED_AUDIT * LARGE_PAIRED_AUDIT
                      for hosted_basis, hosted_count in hosted.items()
                      for paired_basis, paired_count in paired.items() if hosted_basis != paired_basis)
    audit_stage = 0
    if hosted_size >= 2 * LARGE_HOSTED_AUDIT or paired_size >= 2 * LARGE_PAIRED_AUDIT or mixed_large:
        audit_stage = 2
    elif hosted_size >= LARGE_HOSTED_AUDIT or paired_size >= LARGE_PAIRED_AUDIT:
        audit_stage = 1
    return sum(sizes) + max(sizes, default=0), audit_stage


def audit_tail_weight(keys, units):
    # The worker runs each Lake workspace separately, even for the same audit basis.
    profiles = defaultdict(list)
    for key in keys:
        if units[key]["kind"] == "audit":
            profiles[unit_profile(units[key])].append(key)
    loads = [audit_load(group, units) for group in profiles.values()]
    if sum(stage > 0 for _, stage in loads) < 2:
        return 0
    return len(keys) + sum(load for load, _ in loads)


def layout(plan, seconds=7200):
    units = compiler.read(plan)["compiler_dag"]["units"]
    waves = batches(units)
    # Include setup once per worker and never assign a zero-second budget.
    group_count = sum(len(wave) for wave in waves)
    total_units = sum(len(group) for wave in waves for group in wave)
    if not 0 < seconds <= 7200:
        raise ValueError("no valid Omega compute allowance remaining")
    if not group_count:
        return {}
    seconds = math.floor(seconds)
    setup_weight = math.ceil(total_units / group_count)
    assignments = {}
    weights = {}
    for wave, groups in enumerate(waves):
        # A connected batch larger than the packing target shares its peers' surplus.
        deferred = None
        if len(groups) > 1:
            largest = max(range(len(groups)), key=lambda slot: len(groups[slot]))
            if len(groups[largest]) > max(MIN_BATCH_SIZE, math.isqrt(total_units)):
                deferred = largest
        connected_tail = deferred
        audits = {slot: audit_load(keys, units) for slot, keys in enumerate(groups)} if wave == 2 else {}
        tail_weight = len(groups[deferred]) + audits.get(deferred, (0, 0))[0] if deferred is not None else 0
        for slot, (_, stage) in audits.items():
            if stage == 2 and (weight := audit_tail_weight(groups[slot], units)) > tail_weight:
                deferred, tail_weight = slot, weight
        for slot, keys in enumerate(groups):
            batch = f"{wave}-{slot}"
            assignments[batch] = {"wave": wave, "keys": keys}
            weights[batch] = len(keys) + setup_weight
            if slot in audits and (deferred != connected_tail or slot != deferred):
                load, stage = audits[slot]
                weights[batch] += load
                # Keep an oversized connected component after ordinary audits when
                # a heavier pair of workspace replays needs the final surplus.
                if slot == connected_tail and slot != deferred:
                    stage = max(stage, 2)
                if stage and slot != deferred:
                    assignments[batch]["audit_stage"] = stage
            if slot == deferred:
                assignments[batch]["deferred"] = True
    weight = sum(weights.values())
    consumed = 0
    for batch, item in assignments.items():
        next_count = consumed + weights[batch]
        item["seconds"] = next_count * seconds // weight - consumed * seconds // weight
        if not item["seconds"]:
            raise ValueError("insufficient compute allowance for all planned workers")
        consumed = next_count
    owners = {key: batch for batch, item in assignments.items() for key in item["keys"]}
    # Send receipts from the producing batches in the dependency closure. A
    # worker never needs another consumer's axiom report to compile an import.
    for batch, item in assignments.items():
        parents = {owners[dep] for key in item["keys"] for dep in units[key]["deps"]} - {batch}
        ancestors = set(parents)
        for other in parents:
            ancestors.update(assignments[other]["inputs"])
        item["inputs"] = sorted(ancestors)
    required = {dep for key, unit in units.items() for dep in unit["deps"] if owners[key] != owners[dep]}
    for key in reversed(list(TopologicalSorter({k: row["deps"] for k, row in units.items()}).static_order())):
        # Restoring a linked tool uses its executable and the compiler receipts.
        # Its linker inputs only need blobs at the job which actually links it.
        if key in required and units[key]["kind"] != "tool":
            required.update(units[key]["deps"])
    for item in assignments.values():
        item["exports"] = [key for key in item["keys"] if key in required]
    return assignments


def phase(item):
    if item.get("deferred"):
        return item["wave"], 3
    return item["wave"], item.get("audit_stage", 0)


def wave_allowances(assignments, wave, remaining, *, stage=0):
    """Divide verified remaining time among this stage and its later stages."""
    selected = {key: item for key, item in assignments.items()
                if phase(item)[0] == wave and phase(item)[1] >= stage}
    weight = sum(item["seconds"] for item in selected.values())
    shares = {}
    prefix = 0
    for batch, item in sorted(selected.items()):
        nominal = item["seconds"]
        share = (prefix + nominal) * remaining // weight - prefix * remaining // weight
        if share <= 0:
            raise ValueError("Omega compute allowance exhausted before the next wave")
        if phase(item) == (wave, stage):
            shares[batch] = share
        prefix += nominal
    return shares


def available(plan, usage, wave, *, stage=0):
    assignments = compiler.read(plan.parent / "workers.json")
    origin = plan_identity(plan)
    current_attempt = int(os.environ["GITHUB_RUN_ATTEMPT"])
    remaining = sum(item["seconds"] for item in assignments.values())
    if not 0 < remaining <= 7200:
        raise ValueError("invalid Omega plan compute allowance")
    expected = {key for key, item in assignments.items() if phase(item) < (wave, stage)}
    found = {p.parent.name for p in usage.glob("*/usage.json")}
    if found != expected:
        raise ValueError(f"missing or unexpected Omega compute charges: {expected ^ found}")
    for previous, previous_stage in sorted({phase(assignments[key]) for key in expected}):
        shares = wave_allowances(assignments, previous, remaining, stage=previous_stage)
        for key, limit in shares.items():
            record = compiler.read(usage / key / "usage.json")
            attempt, left = record.get("attempt"), record.get("remaining")
            if (type(attempt) is not int or not origin["plan_attempt"] <= attempt <= current_attempt
                    or type(left) is not int or not 0 <= left <= limit
                    or record != dict(origin, attempt=attempt, batch=key, limit=limit, remaining=left)):
                raise ValueError(f"invalid Omega compute charge for {key}")
            remaining -= limit - left
    return remaining


def save_usage(plan, batch, budget, allocation, destination):
    """The canonical ci_compute timer owns the remaining-seconds file."""
    origin = plan_identity(plan)
    left = math.floor(float(budget.read_text()))
    limit = int(allocation.read_text())
    if not 0 <= left <= limit <= 7200 or not limit:
        raise ValueError("invalid remaining Omega compute time")
    dump(destination, dict(origin, attempt=int(os.environ["GITHUB_RUN_ATTEMPT"]), batch=batch,
                           limit=limit, remaining=left))


def publish_plan(plan, seconds=7200):
    assignments = layout(plan, seconds)
    dump(plan.parent / "origin.json", current_identity(plan))
    dump(plan.parent / "workers.json", assignments)
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        for wave in range(3):
            peers = [{"batch": key} for key, item in assignments.items() if phase(item) == (wave, 0)]
            tail = next((key for key, item in assignments.items() if phase(item) == (wave, 3)), "")
            matrix = {"peers": {"include": peers}, "tail": tail}
            for stage, name in [(1, "audits"), (2, "large_audits")]:
                audits = [{"batch": key} for key, item in assignments.items() if phase(item) == (wave, stage)]
                if audits:
                    matrix[name] = {"include": audits}
            print(f"wave{wave}={json.dumps(matrix, separators=(',', ':'))}", file=stream)
            print(f"used{wave}={'true' if peers or tail or len(matrix) > 2 else 'false'}", file=stream)


def complete(plan, assignments, parts, expected):
    """Require the assigned outputs from each producing job in this run."""
    data = compiler.read(plan)
    origin = plan_identity(plan)
    current_attempt = int(os.environ["GITHUB_RUN_ATTEMPT"])
    found = {directory.name for directory in parts.iterdir()} if parts.is_dir() else set()
    if found != set(expected):
        raise ValueError(f"Omega result group mismatch: missing {set(expected)-found}, extra {found-set(expected)}")
    receipts = {}
    for batch in sorted(expected):
        folder = parts / batch
        result_file = folder / "result.json"
        result = compiler.read(result_file)
        receipt = compiler.read(folder / "receipt.json")
        producing_attempt = receipt.get("attempt")
        claim = dict(origin, attempt=producing_attempt, batch=batch, result=hashlib.sha256(result_file.read_bytes()).hexdigest())
        if (type(producing_attempt) is not int or not origin["plan_attempt"] <= producing_attempt <= current_attempt
                or receipt != claim or set(result) != set(assignments[batch]["keys"])):
            raise ValueError(f"Omega result does not match run, plan, or assignment {batch}")
        compiler.validate_receipts(data, result)
        if result.keys() & receipts.keys():
            raise ValueError("duplicate Omega worker receipt")
        receipts.update(result)
    return receipts


def profile_order(units, ordered):
    positions = set(ordered)
    profiles = defaultdict(list)
    dependencies = defaultdict(set)
    for key in ordered:
        group = unit_profile(units[key])
        profiles[group].append(key)
        for parent in units[key]["deps"]:
            if parent in positions:
                other = unit_profile(units[parent])
                if other != group:
                    dependencies[group].add(other)
        dependencies.setdefault(group, set())
    try:
        # The physical workspace groups can usually run once each.
        group_order = list(TopologicalSorter(dependencies).static_order())
        return [key for group in group_order for key in profiles[group]]
    except CycleError:
        # Distinct owners can alternate workspace imports without a unit cycle.
        # Drain the ready units in the current workspace before switching.
        pass
    position = {key: index for index, key in enumerate(ordered)}
    remaining = {}
    successors = defaultdict(list)
    ready = defaultdict(list)
    for key in ordered:
        parents = units[key]["deps"]
        count = sum(parent in position for parent in parents)
        remaining[key] = count
        if not count:
            heapq.heappush(ready[unit_profile(units[key])], (position[key], key))
        for parent in parents:
            if parent in position:
                successors[parent].append(key)
    result = []
    while ready:
        # Finish a prerequisite profile before a dependent profile when possible.
        # Favor the profile with the greatest remaining critical-path rank.
        def priority(profile):
            return (-max(units[key]["rank"] for _, key in ready[profile]), ready[profile][0][0])

        profile = min(ready, key=priority)
        queue = ready[profile]
        while queue:
            _, key = heapq.heappop(queue)
            result.append(key)
            for child in successors[key]:
                remaining[child] -= 1
                if remaining[child] == 0:
                    heapq.heappush(ready[unit_profile(units[child])], (position[child], child))
        del ready[profile]
    if len(result) != len(ordered):
        raise ValueError("Omega assignment contains a dependency cycle")
    return result


def prepare(plan, batch, parts, destination, *, usage):
    data = compiler.read(plan)
    units = data["compiler_dag"]["units"]
    assignments = compiler.read(plan.parent / "workers.json")
    item = assignments[batch]
    wave, stage = phase(item)
    balance = available(plan, usage, wave, stage=stage)
    limit = wave_allowances(assignments, wave, balance, stage=stage)[batch]
    pins = Path(__file__).resolve().parents[2] / "Meta/omega-prerequisite-results"
    receipts = json.loads(subprocess.check_output(
        ["mise", "-C", str(pins), "exec", "http:trureturing-omega-audit-profile", "http:chrono-ci", "--",
         "trureturing-omega-audit-profile", "prerequisite-results", plan.resolve(), batch, parts.resolve()],
        env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"},
    ))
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
    (destination / "allowance").write_text(str(limit))
    dump(destination / "assignment.json", profile_order(units, ordered))
    dump(destination / "receipts.json", needed)
    dump(destination / "export-keys.json", item["exports"])
    roots = sorted({units[key]["module"] for key in ordered
                    if units[key]["module"].split(".")[0] in {"D5", "Reg", "Trureturing"}})
    (destination / "targets.txt").write_text("".join(name + "\n" for name in roots))
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"seconds={limit}", file=output)
        print(f"install-release={str(bool(ordered)).lower()}", file=output)
        cached = any(units[key]["kind"] == "audit" or units[key]["backend"] in {"strict", "reference"}
                     for key in ordered)
        print(f"use-omega-cache={str(cached).lower()}", file=output)
        if roots:
            print(f"targets-file={destination/'targets.txt'}", file=output)


def seal(plan, batch, result):
    rows = compiler.read(result)
    assignments = compiler.read(plan.parent / "workers.json")
    if set(rows) != set(assignments[batch]["keys"]):
        raise ValueError(f"Omega worker {batch} did not produce its assigned results")
    compiler.validate_receipts(compiler.read(plan), rows)
    origin = plan_identity(plan)
    claim = dict(origin, attempt=int(os.environ["GITHUB_RUN_ATTEMPT"]), batch=batch,
                 result=hashlib.sha256(result.read_bytes()).hexdigest())
    dump(result.parent / "receipt.json", claim)


def artifact_suffix(names):
    return "{" + ",".join(names) + "}" if len(names) > 1 else "".join(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="operation", required=True)
    for name in ("plan", "inputs", "prepare", "seal", "charge", "collect"):
        sub = commands.add_parser(name)
        sub.add_argument("plan", type=Path)
        if name == "plan":
            sub.add_argument("--remaining", type=float, required=True)
        if name == "prepare":
            sub.add_argument("--usage", type=Path, required=True)
        if name == "charge":
            sub.add_argument("--budget", type=Path, required=True)
            sub.add_argument("--allocation", type=Path, required=True)
        if name in ("inputs", "prepare", "seal", "charge"):
            sub.add_argument("batch")
        if name in ("prepare", "collect"):
            sub.add_argument("parts", type=Path)
        if name in ("prepare", "seal", "charge"):
            sub.add_argument("destination", type=Path)
    args = parser.parse_args()
    if args.operation == "plan":
        publish_plan(args.plan, args.remaining)
    elif args.operation == "inputs":
        assignments = compiler.read(args.plan.parent / "workers.json")
        item = assignments[args.batch]
        prior = [key for key, other in assignments.items() if phase(other) < phase(item)]
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
            print(f"suffix={artifact_suffix(item['inputs'])}", file=stream)
            print(f"usage-suffix={artifact_suffix(prior)}", file=stream)
            later = any(phase(other) > phase(item) for other in assignments.values())
            print(f"usage-needed={str(later).lower()}", file=stream)
            needed = any(args.batch in other["inputs"] for other in assignments.values())
            print(f"receipts-needed={str(needed).lower()}", file=stream)
    elif args.operation == "prepare":
        prepare(args.plan, args.batch, args.parts, args.destination, usage=args.usage)
    elif args.operation == "charge":
        save_usage(args.plan, args.batch, args.budget, args.allocation, args.destination)
    elif args.operation == "seal":
        seal(args.plan, args.batch, args.destination)
    else:
        assignments = compiler.read(args.plan.parent / "workers.json")
        if assignments:
            waves = 1 + max(item["wave"] for item in assignments.values())
            remaining = available(args.plan, args.parts, waves)
            print(f"Omega compute remaining after all workers: {remaining}s")
        receipts = complete(args.plan, assignments, args.parts, assignments)
        if receipts.keys() != compiler.read(args.plan)["compiler_dag"]["units"].keys():
            raise ValueError("Omega workers did not complete the entire plan")


if __name__ == "__main__":
    main()
