"""Select the immediate Report dependencies and their reproducible cache inputs."""

import json
import os
from pathlib import Path
import subprocess

from lean_generation_plan import digest


def producer_pin(root):
    checkout = Path.cwd() if root is None else Path(root)
    pin = checkout / "Meta/tools-release.json"
    return json.loads(pin.read_bytes())["sha256"] if pin.is_file() else None


def fact_key(producer, name, own, parents):
    return digest(["lean-report-root-facts-v1", producer, name, own, sorted(parents.items())])


def _runtime(variable, command):
    # Installed workers supply their own executable. Direct script callers
    # and transport tests use the same locked profile as PR restoration.
    env = os.environ
    if runtime := env.get(variable):
        args = [runtime, command]
    else:
        runtime = "trureturing-compiled-judge-runtime"
        profile = Path(__file__).resolve().parents[2] / "Meta/pr-report-restore"
        env = dict(env, MISE_ACTIVATE_AGGRESSIVE="1", MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
                   MISE_CEILING_PATHS=str(profile.parent), MISE_TRUSTED_CONFIG_PATHS=str(profile))
        args = ["mise", "-C", profile, "exec", "http:" + runtime, "--", runtime, command]
    return subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, encoding="utf-8", env=env)


def fact_inputs(targets, *, root=None):
    """Collapse compiler-only imports and bind the facts of each direct Report parent."""
    producer = producer_pin(root)
    reports = {n for n, row in targets.items() if "report_inputs" in row}
    graph = {n: row["deps"] for n, row in targets.items()}
    request = [producer, {n: sorted(deps) for n, deps in graph.items()},
               {n: sorted(targets[n]["report_inputs"]) for n in reports},
               {n: targets[n]["key"] for n in reports if isinstance(targets[n].get("key"), str)}]
    # The complete compiler graph can be large. Stream it into the reader
    # before it starts sending back the smaller report dependency graph.
    with _runtime("TRURETURING_REPORT_FACT_INPUTS", "report-fact-inputs") as child:
        json.dump(request, child.stdin, separators=(",", ":"))
        child.stdin.close()
        keys, parents = json.load(child.stdout)
        if child.wait():
            raise ValueError("invalid report cache inputs")
    return keys, {name: set(deps) for name, deps in parents.items()}


def restore_frontiers(roots, members, parents, fetch):
    """Only the host transport opens archives. The runtime chooses each dependency wave."""
    graph = [sorted(roots), sorted(members), {name: sorted(deps) for name, deps in parents.items()}]
    with _runtime("TRURETURING_REPORT_FRONTIER", "report-frontiers") as child:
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
