"""Select the immediate Report dependencies and their reproducible cache inputs."""

from graphlib import CycleError, TopologicalSorter
import json
import os
from pathlib import Path
import subprocess

from lean_generation_plan import digest
from lean_release_index import valid_digest


def producer_pin(root):
    checkout = Path.cwd() if root is None else Path(root)
    pin = checkout / "Meta/tools-release.json"
    return json.loads(pin.read_bytes())["sha256"] if pin.is_file() else None


def fact_key(producer, name, own, parents):
    return digest(["lean-report-root-facts-v1", producer, name, own, sorted(parents.items())])


def fact_inputs(targets, *, root=None):
    """Collapse compiler-only imports and bind the facts of each direct Report parent."""
    producer = producer_pin(root)
    reports = {n for n, row in targets.items() if "report_inputs" in row}
    graph = {n: row["deps"] for n, row in targets.items()}
    if runtime := os.environ.get("TRURETURING_REPORT_FACT_INPUTS"):
        request = [producer, {n: sorted(deps) for n, deps in graph.items()},
                   {n: sorted(targets[n]["report_inputs"]) for n in reports},
                   {n: targets[n]["key"] for n in reports if isinstance(targets[n].get("key"), str)}]
        # The complete compiler graph can be large. Stream it into the reader
        # before it starts sending back the smaller report dependency graph.
        with subprocess.Popen([runtime, "report-fact-inputs"], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, text=True, encoding="utf-8") as child:
            json.dump(request, child.stdin, separators=(",", ":"))
            child.stdin.close()
            keys, parents = json.load(child.stdout)
            if child.wait():
                raise ValueError("invalid report cache inputs")
        return keys, {name: set(deps) for name, deps in parents.items()}
    nearest = {}
    parents = {}
    for name in TopologicalSorter(graph).static_order():
        dependencies = set()
        for parent in graph.get(name, ()):
            dependencies.update(nearest[parent])
        if name in reports:
            # The registry's compiler input is already part of the module's Report key.
            # A refutation can also directly depend on a Report outside the Lean imports.
            dependencies.update((set(targets[name]["report_inputs"]) & reports) - {name})
            parents[name] = dependencies
            nearest[name] = {name}
        else:
            nearest[name] = dependencies
    order = TopologicalSorter(parents)
    try:
        order.prepare()
    except CycleError:
        # Non-import utility references can form a cycle. Independent components still cache.
        pass
    keys = {}
    while ready := order.get_ready():
        for name in ready:
            own = targets[name].get("key")
            deps = parents[name]
            if isinstance(own, str) and valid_digest(own) and deps <= keys.keys():
                keys[name] = fact_key(producer, name, own, {p: keys[p] for p in deps})
        order.done(*ready)
    return keys, parents


def _runtime_frontiers(runtime, roots, members, parents, fetch):
    """Only the host transport opens archives. The runtime chooses each dependency wave."""
    graph = [sorted(roots), sorted(members), {name: sorted(deps) for name, deps in parents.items()}]
    with subprocess.Popen([runtime, "report-frontiers"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True, encoding="utf-8") as child:
        try:
            print(json.dumps(graph), file=child.stdin, flush=True)
            for line in child.stdout:
                message = json.loads(line)
                if "request" in message:
                    hits = fetch(set(message["request"]))
                    reply = {name: sorted(rows) for name, rows in hits.items()}
                    print(json.dumps(reply), file=child.stdin, flush=True)
                    continue
                child.stdin.close()
                if child.stdout.read() or child.wait():
                    raise ValueError("incomplete report frontier result")
                return set(message["visited"]), set(message["covered"])
            raise ValueError("missing report frontier result")
        finally:
            child.kill()


def restore_frontiers(roots, members, parents, fetch):
    """Lookup each missing frontier once and stop as soon as a protected root covers a branch."""
    if runtime := os.environ.get("TRURETURING_REPORT_FRONTIER"):
        return _runtime_frontiers(runtime, roots, members, parents, fetch)
    # Older pinned runtimes do not supply the native traversal command.
    visited = set()
    covered = set()
    pending = set(roots) & members
    while pending:
        visited.update(pending)
        hits = fetch(pending)
        for name in pending:
            covered.update(hits.get(name, ()))
        children = {p for n in pending - hits.keys() for p in parents.get(n, ())}
        pending = (children & members) - visited - covered
        if not pending:
            # Explicit utility references selected by the reader can live outside the import DAG.
            extra = members - visited - covered
            if extra:
                downstream = {p for n in extra for p in parents.get(n, ())}
                pending = extra - downstream or {min(extra)}
    return visited, covered
