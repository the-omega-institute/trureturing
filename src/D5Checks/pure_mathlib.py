"""Reject unnecessary Omega imports by elaborating declarations against their native dependencies."""
from graphlib import TopologicalSorter
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from portable import BASIS, ROOT, import_graph, root
from host_lake import lake_layout


LIBRARIES = BASIS | {"OmegaMath"}
MARKER = "compile_only_with_mathlib"
HOST = {"D5", "Reg", "Trureturing"}


def candidates(graph, selected):
    """Reject command-only imports and identify direct libraries that could be redundant."""
    omega = set()
    commands = {"OmegaBuild.Commands"}
    for name in TopologicalSorter(graph).static_order():
        deps = graph.get(name, ())
        if root(name) in LIBRARIES or omega.intersection(deps):
            omega.add(name)
        if commands.intersection(deps):
            commands.add(name)
    host = {n for n in selected if root(n) in HOST}
    invalid = sorted((host & commands) - omega)
    if invalid:
        raise ValueError(f"Pure Mathlib modules must omit {MARKER} and its OmegaBuild.Commands import:\n"
                         + "\n".join(invalid))
    result = []
    for name in sorted(host & omega):
        deps = graph[name]
        direct = {d for d in deps if root(d) in LIBRARIES}
        if direct and omega.isdisjoint(deps - direct):
            result.append(name)
    return result


def official_imports(graph, module):
    """Collect upstream imports exposed by the removed project modules and their official facades."""
    pending = [module]
    visited = set()
    upstream = set()
    while pending:
        dep = pending.pop()
        if dep in visited:
            continue
        visited.add(dep)
        if root(dep) in {"Mathlib", "Init"}:
            upstream.add(dep)
        elif root(dep) in LIBRARIES:
            pending.extend(graph[dep])
    return upstream


def example_uses(path, name):
    # The pinned elaborator creates a local _example reference, even though the kernel
    # declaration is discarded. The .ilean also records the constants used at each source span.
    index = json.loads(path.read_text())
    if index["version"] != 5 or index["module"] != name:
        raise ValueError(f"{path}: unexpected Lean reference index")
    examples = {}
    for key, refs in index["references"].items():
        const = json.loads(key).get("c", {})
        local_name = const.get("n", "")
        if const.get("m") == name and local_name.split(".")[-1] == "_example" and refs["definition"]:
            examples[key] = refs["definition"]
        for use in refs["usages"]:
            if len(use) > 4 and isinstance(use[4], str) and use[4].split(".")[-1] == "_example":
                examples.setdefault((key, "usages"), []).append(use)
    return examples


def probe(name, path, original, setup, imports, environment, cwd, replacements):
    """Use Lake's compiler settings and exact module name. All writes go to a private directory."""
    lean = environment["LEAN"]
    if setup["name"] != name or not original.is_file():
        raise ValueError(f"missing official artifact or incorrect module setup for {name}")
    # A public import supplies names to downstream callers, even if local proofs omit them.
    if any(imp["isExported"] and root(imp["module"]) in LIBRARIES for imp in imports):
        return False
    with tempfile.TemporaryDirectory(prefix="omega-unused-import-") as directory:
        setup_file = Path(directory) / "probe.json"
        filtered = [i for i in imports if root(i["module"]) not in LIBRARIES]
        for imp in imports:
            if root(imp["module"]) in LIBRARIES:
                for dep in sorted(replacements[imp["module"]]):
                    upstream = {**imp, "module": dep}
                    if upstream not in filtered:
                        filtered.append(upstream)
        setup_file.write_text(json.dumps({**setup, "imports": filtered}))
        alternate = Path(directory) / "probe.olean"
        source = path.read_text()

        def elaborate():
            result = subprocess.run([lean, "--setup", str(setup_file), "--json", "--stdin",
                                     "-o", str(alternate), "-i", str(alternate.with_suffix(".ilean")), str(path)],
                                    cwd=cwd, input=source,
                                    text=True, capture_output=True, env=environment)
            if result.returncode == 0:
                return []
            errors = []
            for line in result.stdout.splitlines():
                if line.startswith("{"):
                    msg = json.loads(line)
                    if msg.get("severity") == "error" and msg.get("fileName") == str(path):
                        errors.append(msg)
            if result.returncode != 1 or not errors or result.stderr:
                raise RuntimeError(f"{name}: Lean probe failed\n{result.stderr}\n{result.stdout}")
            for msg in errors:
                # Resource exhaustion and missing build products give no evidence of import use.
                # Lean's suggestions can include names such as IO.Error.interrupted.elim.
                diagnostic = msg["data"].partition("\n\nHint:")[0].lower()
                if any(word in diagnostic for word in
                       ("maximum number of heartbeats", "(deterministic) timeout", "out of memory",
                        "stack overflow", "object file '")) or diagnostic.strip() == "interrupted":
                    raise RuntimeError(f"{name}: {msg['data']}")
            return errors

        errors = elaborate()
        if errors:
            return False
        output = subprocess.check_output(
            [lean, "--run", Path(__file__).with_name("CompareLocalDecls.lean"), original, alternate],
            cwd=cwd, env=environment, text=True)
        result = json.loads(output)
        if not result["equal"]:
            return False
        original_examples = example_uses(original.with_suffix(".ilean"), name)
        alternate_examples = example_uses(alternate.with_suffix(".ilean"), name)
        return (result["declared"] or bool(original_examples)) and original_examples == alternate_examples


def lake_environment(lake):
    script = "import json, os; print(json.dumps(dict(os.environ)))"
    return json.loads(subprocess.check_output([*lake, "env", sys.executable, "-c", script], cwd=ROOT))


def check_private_imports(lean, sources, graph, names):
    if not names:
        return
    rows = json.loads(subprocess.check_output(
        [lean, "--deps-json", "--stdin"], cwd=ROOT, text=True,
        input="".join(str(sources[n]) + "\n" for n in names)))["imports"]
    private = {}
    for name, row in zip(names, rows, strict=True):
        if row["errors"]:
            raise ValueError(f"{name}: {row['errors']}")
        imports = row["result"]["imports"]
        if not any(i["isExported"] and root(i["module"]) in LIBRARIES for i in imports):
            private[name] = imports
    if not private:
        return
    _, native = import_graph(lean, official_basis=True)
    official = {**graph, **native}
    for reg in (False, True):
        group = [name for name in private if (root(name) == "Reg") == reg]
        if not group:
            continue
        lake, _ = lake_layout(False, reg)
        environment = lake_environment(lake)
        artifacts = subprocess.check_output([*lake, "-q", "query", *["+" + n + ":ilean" for n in group]],
                                            cwd=ROOT, text=True).splitlines()
        for name, artifact in zip(group, artifacts, strict=True):
            path = sources[name]
            original = (ROOT / artifact).with_suffix(".olean")
            setup = json.loads(subprocess.check_output([*lake, "-q", "setup-file", path], cwd=ROOT))
            replacements = {dep: official_imports(official, dep) for dep in graph[name] if root(dep) in LIBRARIES}
            if probe(name, path, original, setup, private[name], environment, ROOT, replacements):
                raise ValueError(f"{name}: remove unnecessary Omega imports and use the native Mathlib dependencies")
