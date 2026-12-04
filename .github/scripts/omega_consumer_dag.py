"""Build the run-local compiler and comparison DAG from the pinned Lean import graphs."""

from graphlib import TopologicalSorter
import hashlib
import json
import os
import subprocess
import re
import tomllib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))

OMEGA_URL = "https://github.com/the-omega-institute/omegamath"


def host_pin_file(path, content):
    """Separate the immutable Omega revision from every other Lake input."""
    config = path.endswith(".toml")
    doc = tomllib.loads(content.decode()) if config else json.loads(content)
    entries = doc["require" if config else "packages"]
    omega, = (entry for entry in entries if entry["name"] == "omegamath")
    if omega["git" if config else "url"].removesuffix(".git") != OMEGA_URL:
        raise ValueError("unexpected OmegaMath dependency URL")
    rev = omega.pop("rev")
    if not re.fullmatch("[0-9a-f]{40}", rev) or not config and omega.pop("inputRev") != rev:
        raise ValueError("expected an immutable OmegaMath source pin")
    return rev, doc


def reachable(graph, roots):
    result = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in result:
            result.add(name)
            pending.extend(dep for dep in graph[name] if dep in graph)
    return result


def unit_row(key, members):
    from lean_module_dag import unit_row as compiler_unit_row
    return compiler_unit_row(key, members)


def unit_rows(root, toolchain, requests):
    profile = root / "Meta/omega-plan-units"
    if (profile / "mise.toml").is_file():
        payload = {"toolchain": toolchain, "units": requests}
        result = subprocess.check_output(
            ["mise", "-C", str(profile), "exec", "http:trureturing-omega-audit-profile", "--",
             "trureturing-omega-audit-profile", "plan-unit-rows"],
            cwd=root, input=json.dumps(payload).encode(), env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"},
        )
        return json.loads(result)

    from lean_module_dag import unit_key
    return [unit_row(unit_key(toolchain, {source: digest}, identity), [identity[2]])
            for source, digest, identity in requests]


def build(scope, sources, graphs, *, mixed, certificates, toolchain, context, strict_needs=(),
          audit_driver="OmegaChecks.Audit", root=ROOT):
    selected = scope["consumers"]
    strict = graphs["strict"]
    members = reachable(strict, selected)
    bases = {"OmegaInit", "OmegaMathlib"}
    def family(n):
        return n.partition(".")[0]

    report_modules = sorted(n for n in members if family(n) not in bases | {"OmegaBuild"})
    requests = []
    prerequisites = []
    hashes = {}
    def add(kind, backend, name, source, deps, **options):
        rel = source.relative_to(root).as_posix()
        if rel not in hashes:
            hashes[rel] = hashlib.sha256(source.read_bytes()).hexdigest()
        identity = [kind, backend, name, context.get(backend), options]
        requests.append((rel, hashes[rel], identity))
        prerequisites.append(deps)

    units = {}
    parents = {}
    ids = {}

    def finish_units():
        if not requests:
            return
        for (rel, _, identity), deps, row in zip(requests, prerequisites, unit_rows(root, toolchain, requests), strict=True):
            kind, backend, name, _, options = identity
            key = row["fingerprint"]
            units[key] = {**row, "kind": kind, "backend": backend, "module": name, "source": rel,
                          "context": identity, **options}
            ids[(kind, backend, name)] = key
            parents[key] = deps
        requests.clear()
        prerequisites.clear()

    # Model actual imports for each underlying Lake descriptor. The release's
    # product, strict and official facades retain names while changing sources.
    active = {backend: reachable(graphs[backend], members if backend != "reference" else members | set(certificates))
              for backend in ("product", "strict", "reference")}
    active["product"].update(reachable(graphs["product"], [audit_driver]))
    # A strict-only dependency and a reference certificate may have no product
    # target of their own. Only selectable modules in the strict check get a plan.
    if any(family(n) == "OmegaInit" for n in members):
        active["strict"].update(reachable(strict, [n for n, _ in strict_needs]))
    facets = dict(strict_needs)
    # Both overlays compile the release's audit helpers. Seed the reference
    # compiler only when the module and every tracked import use the same source.
    # Product modules carry different Lake options under the pinned descriptors.
    shared_helpers = set()
    shared_host = set()
    tracked = set().union(*active.values())
    strict_graph = {n: strict[n] & active["strict"] for n in active["strict"]}
    ordered = list(TopologicalSorter(strict_graph).static_order())
    for n in ordered:
        if (family(n) == "OmegaChecks" and n in active["reference"] and facets.get(n, "olean") == "olean"
                and sources["strict"][n] == sources["reference"][n] and strict[n] == graphs["reference"][n]
                and (strict[n] & (active["strict"] | active["reference"])) <= shared_helpers):
            shared_helpers.add(n)

    # The host uses the same Lake options across its three descriptors. Only reuse
    # a product seed if the entire tracked import closure uses the same host sources.
    for n in ordered:
        if (family(n) in {"D5", "Reg", "LeanInformationAuditInterface", "Trureturing"}
                and n in active["reference"] and n in active["product"]
                and sources["reference"][n] == sources["strict"][n] == sources["product"][n]
                and graphs["reference"][n] == strict[n] == graphs["product"][n]
                and (strict[n] & tracked) <= shared_host):
            shared_host.add(n)

    for backend in ("product", "strict", "reference"):
        finish_units()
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
            options = {"facet": facets[n]} if backend == "strict" and n in facets else {}
            if backend != "product":
                options["select_backend"] = n in members
                if n in shared_host or (backend == "reference" and n in shared_helpers):
                    seed = ("compile", "product" if n in shared_host else "strict", n)
                    deps.add(seed)
                    options["seed_from"] = ids[seed]
            add("compile", backend, n, sources[backend][n], deps, **options)

    audit_tool = ("tool", "product", audit_driver)
    add(*audit_tool, sources["product"][audit_driver], {("compile", "product", audit_driver)})
    projection = ("projection", "hosted", "OmegaChecks.InitPort.Hosted")
    hosted_closure = reachable(strict, mixed)
    if mixed:
        foundation = {n for n in hosted_closure if family(n) in bases | {"OmegaMath"}}
        add(*projection, sources["strict"][projection[2]], {("compile", "strict", n) for n in foundation})
        # Mixed host code sees the official Init environment with certified
        # foundation artifacts first. Shared prerequisites can need both views.
        witnesses = {n for n in hosted_closure if family(n) not in bases | {"OmegaMath"}}
        for n in sorted(witnesses):
            deps = {("compile", "hosted", d) for d in strict[n] if d in witnesses}
            deps.update({projection, ("compile", "product", n)})
            add("compile", "hosted", n, sources["strict"][n], deps, select_backend=True)

    basis = {n for n in members if family(n) in bases}
    project = set(report_modules)
    for n in sorted(project | basis):
        basis_only = n in basis
        imports = {n} if basis_only else reachable(strict, [n])
        ports = basis & imports
        comparisons = ["strict"] if n not in mixed else []
        if n in hosted_closure and not basis_only:
            comparisons.append("hosted")
        deps = {audit_tool, ("compile", "product", n), ("compile", "reference", n)}
        if "strict" in comparisons:
            deps.add(("compile", "strict", n))
        deps.update(("compile", "reference", port) for port in ports)
        deps.update(("compile", "reference", c) for c in certificates)
        if "hosted" in comparisons:
            deps.add(projection)
            if family(n) != "OmegaMath":
                deps.add(("compile", "hosted", n))
        add("audit", "both", n, sources["product"][n], deps, basis_only=basis_only,
            basis=sorted(ports), owners=sorted(project & imports), comparisons=comparisons)

    finish_units()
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
    context = compiler_context(root, adapter.UPSTREAM, strict_sources, strict)
    from host_lake import foundation
    descriptor = tomllib.loads(foundation().isolated_config().read_text())
    init, = (lib for lib in descriptor["lean_lib"] if lib["name"] == "OmegaInit")
    strict_needs = [target.lstrip("+").rsplit(":", 1) for target in init.get("needs", ())]
    return build(scope, paths, graphs, mixed=mixed, certificates=certificates, strict_needs=strict_needs,
                 toolchain=(root/"lean-toolchain").read_text().strip(), context=context, root=root)


def compiler_context(root, package, sources, graph):
    # The checkout and release verifier pin the Omega revision. A unit checkpoint
    # depends on the selected sources, compiler options and prerequisite outputs.
    def files(paths):
        return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}

    def implementation(names):
        return files(sources[n] for n in reachable(graph, names))

    host = [host_pin_file(p, (root / p).read_bytes())[1]
            for p in ("lakefile.toml", "lake-manifest.json", "Reg/lake-manifest.json")]
    product = tomllib.loads((package / "lakefile.toml").read_text())
    for metadata in ("version", "preferReleaseBuild", "releaseRepo"):
        product.pop(metadata, None)
    checks = package / "src/OmegaChecks"
    inputs = {
        "host": host,
        "product": product,
        "shared_files": files(root / p for p in (
            "Reg/lakefile.toml", "src/D5Checks/host_lake.py", "src/D5Checks/unit_worker.py")),
        "overlay_files": files([package / "checks/mathlib/lakefile.toml",
                                package / "checks/mathlib/lake-manifest.json",
                                checks / "strict_lake.py", checks / "portable.py",
                                root / "src/D5Checks/portable.py"]),
        "plan_sources": implementation(["OmegaBuild.Plan"]),
        "strict_files": files(checks / "InitPort" / name for name in
                              ("byte_seed.c", "strict_byte_array.h", "strict_nat.h")),
        "hosted_files": files([checks / "hosted.py"]),
        "hosted_sources": implementation(["OmegaChecks.InitPort.Hosted"]),
        "audit_sources": implementation(["OmegaChecks.Audit"]),
    }
    profile = root / "Meta/omega-compiler-context"
    if (profile / "mise.toml").is_file():
        result = subprocess.check_output(
            ["mise", "-C", str(profile), "exec", "http:trureturing-omega-audit-profile", "--",
             "trureturing-omega-audit-profile", "compiler-context", str(root)],
            cwd=root, input=json.dumps(inputs).encode(), env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"},
        )
        return json.loads(result)

    from lean_generation_plan import digest
    shared = digest([host, product, inputs["shared_files"] | files([root / "Meta/tools-release.json"])])
    overlays = digest([shared, inputs["overlay_files"], inputs["plan_sources"]])
    strict = digest([overlays, inputs["strict_files"]])
    hosted = digest([strict, inputs["hosted_files"], inputs["hosted_sources"]])
    audit = digest([overlays, inputs["audit_sources"]])
    return {"product": shared, "strict": strict, "reference": overlays, "hosted": hosted, "both": audit}


def collect_reports(plan_path, parts, output):
    from lean_module_dag import receipt_cache_id

    plan = json.loads(plan_path.read_bytes())
    units = plan["compiler_dag"]["units"]
    expected = {key: unit["module"] for key, unit in units.items() if unit["kind"] == "audit"}
    clients = {name for key, name in expected.items() if not units[key].get("basis_only")}
    if clients != set(plan["report_modules"]) or not set(plan["selected"]) <= clients:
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
            required = set() if unit.get("basis_only") else {expected[key]}
            if (report["backend"] != "mathlib" or names != required or not excluded.keys() <= names):
                raise ValueError(f"incomplete audit report for {expected[key]}")
            for name in names:
                reason = excluded.get(name)
                if modes.setdefault(name, reason) != reason:
                    raise ValueError(f"inconsistent backend selection for {name}")
            for decl in report["declarations"]:
                identity = decl["name"], decl["module"]
                if declarations.setdefault(identity, decl) != decl:
                    raise ValueError(f"inconsistent official axiom measurement for {identity}")
    if receipts.keys() != units.keys() or modes.keys() != clients:
        raise ValueError("missing Omega unit receipts or module audit reports")
    for key, unit in units.items():
        row = receipts[key]
        outcomes = {"compile", "skipped"} if unit["kind"] == "compile" else {unit["kind"]}
        if (row.get("outcome") not in outcomes or type(row.get("bytes")) is not int or row["bytes"] <= 0
                or not re.fullmatch("[0-9a-f]{64}", row.get("sha256", ""))
                or row.get("cache_id") != receipt_cache_id(key, unit, receipts)):
            raise ValueError(f"invalid outcome or prerequisite receipt for {key}")
    if expected:
        output.parent.mkdir(parents=True, exist_ok=True)
        merged = {"backend": "mathlib", "consumerModules": sorted(modes),
                  "declarations": [declarations[n] for n in sorted(declarations)],
                  "mathlibOnly": {n: modes[n] for n in sorted(modes) if modes[n] is not None}}
        output.write_text(json.dumps(merged, separators=(",", ":")) + "\n")
    print(f"Verified {len(receipts)} unit receipts and {len(expected)} module reports", flush=True)
