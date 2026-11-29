"""Build the run-local compiler and comparison DAG from the pinned Lean import graphs."""

from graphlib import TopologicalSorter
import hashlib
import json
import tomllib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))
from lean_module_dag import unit_key, unit_row


def reachable(graph, roots):
    result = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in result:
            result.add(name)
            pending.extend(dep for dep in graph[name] if dep in graph)
    return result


def build(scope, sources, graphs, *, mixed, certificates, toolchain, context, strict_needs=(), root=ROOT):
    selected = scope["consumers"]
    strict = graphs["strict"]
    members = reachable(strict, selected)
    bases = {"OmegaInit", "OmegaMathlib"}
    def family(n):
        return n.partition(".")[0]

    report_modules = sorted(n for n in members if family(n) not in bases | {"OmegaBuild"})
    units = {}
    parents = {}
    ids = {}
    hashes = {}
    def add(kind, backend, name, source, deps):
        rel = source.relative_to(root).as_posix()
        if rel not in hashes:
            hashes[rel] = hashlib.sha256(source.read_bytes()).hexdigest()
        identity = [kind, backend, name, context]
        key = unit_key(toolchain, {rel: hashes[rel]}, identity)
        units[key] = {**unit_row(key, [name]), "kind": kind, "backend": backend,
                      "module": name, "source": rel, "context": identity}
        ids[(kind, backend, name)] = key
        parents[key] = set(deps)

    # Model actual imports for each underlying Lake descriptor. The release's
    # product, strict and official facades retain names while changing sources.
    active = {backend: reachable(graphs[backend], members if backend != "reference" else members | set(certificates))
              for backend in ("product", "strict", "reference")}
    # A strict-only dependency and a reference certificate may have no product
    # target of their own. Only selectable modules in the strict check get a plan.
    if any(family(n) == "OmegaInit" for n in members):
        active["strict"].update(reachable(strict, [n for n, _ in strict_needs]))
    for backend in ("product", "strict", "reference"):
        for n in sorted(active[backend]):
            if backend == "strict" and n in mixed:
                continue
            deps = {("compile", backend, d) for d in graphs[backend][n] if d in active[backend]}
            if backend == "strict":
                deps = {d for d in deps if d[2] not in mixed}
            if backend != "product" and n in members:
                deps.add(("compile", "product", n))
            if backend == "strict" and family(n) == "OmegaInit":
                deps.update(("compile", backend, req) for req, facet in strict_needs)
            add("compile", backend, n, sources[backend][n], deps)
            if backend == "strict" and n in dict(strict_needs):
                units[ids[("compile", backend, n)]]["facet"] = dict(strict_needs)[n]

    projection = ("projection", "hosted", "OmegaChecks.InitPort.Hosted")
    if mixed:
        foundation = {n for n in members - mixed if family(n) in bases | {"OmegaMath"}}
        add(*projection, sources["strict"][projection[2]], {("compile", "strict", n) for n in foundation})
        # Mixed host code sees the official Init environment with certified
        # foundation artifacts first. Shared prerequisites can need both views.
        witnesses = {n for n in reachable(strict, mixed) if family(n) not in bases | {"OmegaMath"}}
        for n in sorted(witnesses):
            deps = {("compile", "hosted", d) for d in strict[n] if d in witnesses}
            deps.update({projection, ("compile", "product", n)})
            add("compile", "hosted", n, sources["strict"][n], deps)

    for n in report_modules:
        mode = "hosted" if n in mixed else "strict"
        deps = {("compile", "product", n), ("compile", "reference", n), ("compile", mode, n)}
        deps.update(("compile", "reference", c) for c in certificates)
        if mode == "hosted":
            deps.add(projection)
        add("audit", "both", n, sources["product"][n], deps)

    for key, deps in parents.items():
        units[key]["deps"] = sorted(ids[d] for d in deps)
        units[key]["rank"] = 1
    for key in reversed(list(TopologicalSorter({k: v["deps"] for k,v in units.items()}).static_order())):
        for dep in units[key]["deps"]:
            units[dep]["rank"] = max(units[dep]["rank"], 1 + units[key]["rank"])
    return {"selected": selected, "verify_release": scope["verify_release"],
            "report_modules": report_modules, "compiler_dag": {"units": units}, "lanes": [], "shards": {}}


def discover_plan(scope, adapter, discovered, lean, *, root=ROOT):
    if not scope["consumers"]:
        return {"selected": [], "report_modules": [], "verify_release": scope["verify_release"],
                "compiler_dag": {"units": {}}, "lanes": [], "shards": {}}
    strict_sources, strict = discovered
    upstream = adapter.upstream_portable()
    standard, native = adapter.import_graph(lean, official_basis=True)
    product_facades, product_edges = upstream.source_graph(lean, upstream.PRODUCT_FOUNDATION_SOURCES)
    product_sources = {**standard, **product_facades}
    product = {**native, **product_edges}
    reference_sources, reference = standard, native
    members = reachable(strict, scope["consumers"])
    mixed = set(upstream.host_modules(strict, members, require_omega=True))
    certificates = [upstream.CERTIFICATE] + ([upstream.HOSTED_CERTIFICATE] if mixed else [])
    graphs = {"strict": strict, "product": {**strict, **product}, "reference": {**strict, **reference}}
    paths = {"strict": strict_sources, "product": {**strict_sources, **product_sources},
             "reference": {**strict_sources, **reference_sources}}
    configs = ("lakefile.toml", "lake-manifest.json", "Reg/lake-manifest.json", "Meta/tools-release.json")
    context = {name: hashlib.sha256((root/name).read_bytes()).hexdigest() for name in configs}
    from host_lake import foundation
    descriptor = tomllib.loads(foundation().isolated_config().read_text())
    init, = (lib for lib in descriptor["lean_lib"] if lib["name"] == "OmegaInit")
    strict_needs = [target.lstrip("+").rsplit(":", 1) for target in init.get("needs", ())]
    return build(scope, paths, graphs, mixed=mixed, certificates=certificates, strict_needs=strict_needs,
                 toolchain=(root/"lean-toolchain").read_text().strip(), context=context, root=root)


def collect_reports(plan_path, parts, output):
    plan = json.loads(plan_path.read_bytes())
    units = plan["compiler_dag"]["units"]
    expected = {key: unit["module"] for key, unit in units.items() if unit["kind"] == "audit"}
    if set(expected.values()) != set(plan["report_modules"]) or not set(plan["selected"]) <= set(expected.values()):
        raise ValueError("audit units do not cover the planned consumer closure")
    receipts = {}
    modes = {}
    declarations = {}
    for result in sorted(parts.glob("*/result.json")):
        batch = json.loads(result.read_bytes())
        for key, row in batch.items():
            if key in receipts or key not in units:
                raise ValueError(f"duplicate or unknown Omega unit {key}")
            unit = units[key]
            if any(row.get(f) != unit[f] for f in ("key", "asset", "fingerprint", "members", "artifact_kind")):
                raise ValueError(f"receipt differs from planned Omega unit {key}")
            receipts[key] = row
            if key not in expected:
                continue
            data = (result.parent / "audits" / f"{key}.json").read_bytes()
            if len(data) != row["bytes"] or hashlib.sha256(data).hexdigest() != row["sha256"]:
                raise ValueError(f"audit report digest mismatch for {expected[key]}")
            report = json.loads(data)
            names = set(report["consumerModules"])
            excluded = report["mathlibOnly"]
            if (report["backend"] != "mathlib" or expected[key] not in names or
                    not names <= set(plan["report_modules"]) or not excluded.keys() <= names):
                raise ValueError(f"incomplete audit report for {expected[key]}")
            for name in names:
                reason = excluded.get(name)
                if modes.setdefault(name, reason) != reason:
                    raise ValueError(f"inconsistent backend selection for {name}")
            for decl in report["declarations"]:
                name = decl["name"]
                if declarations.setdefault(name, decl) != decl:
                    raise ValueError(f"inconsistent official axiom measurement for {name}")
    if receipts.keys() != units.keys() or modes.keys() != set(expected.values()):
        raise ValueError("missing Omega unit receipts or module audit reports")
    if expected:
        output.parent.mkdir(parents=True, exist_ok=True)
        merged = {"backend": "mathlib", "consumerModules": sorted(modes),
                  "declarations": [declarations[n] for n in sorted(declarations)],
                  "mathlibOnly": {n: modes[n] for n in sorted(modes) if modes[n] is not None}}
        output.write_text(json.dumps(merged, separators=(",", ":")) + "\n")
    print(f"Verified {len(receipts)} unit receipts and {len(expected)} module reports", flush=True)
