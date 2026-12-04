"""Select and check affected downstream Omega consumers using the frozen adapter."""

import argparse
from collections import defaultdict
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/scripts/workflow"))
from omega_consumer_dag import OMEGA_URL, host_pin_file, reachable

CONSUMER_ROOTS = {"D5", "Reg", "Trureturing"}
CURRENT_WORKFLOW = ".github/workflows/ci-current.yml"
SHARED = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", ".github/scripts/omega_consumer_dag.py",
          "Meta/ci-units.json", "Meta/tools-release.json", CURRENT_WORKFLOW,
          "Meta/omega-compiler-context/mise.toml",
          "Meta/analysis-toolchain/mise.toml", ".github/workflows/ci-omega-batch.yml",
          ".github/workflows/ci-omega-worker.yml", ".github/scripts/omega-ci-workers.py",
          ".github/scripts/compiler-release-coordinator.py",
          ".github/actions/lean-cache-shards/action.yml", ".github/actions/lean-cache-shards/run.mjs",
          ".github/scripts/omega-consumer.py",
          ".github/scripts/omega-audit-results.py"}
REG_INPUTS = {"Reg/lakefile.toml", "Reg/lake-manifest.json"}
RELEASE_INPUTS = {"lean-toolchain", "lakefile.toml", "lake-manifest.json",
                  "Meta/omegamath-release.json", "Meta/omegamath-verifier/mise.toml",
                  ".github/scripts/verify-omegamath-release.py"} | REG_INPUTS
REPORT = ".lake/build/omega-checks/selected-official-axioms.json"


def read_changed(path):
    return json.loads(subprocess.check_output(
        ["mise", "-C", str(ROOT / "Meta/omega-changed-paths"), "exec", "http:chrono-ci", "--",
         "chrono-ci", "read-changed-paths", path.absolute()],
        env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"},
    ))


def namespace(name):
    return name.partition(".")[0]


def downstream_module(path):
    if path == "Trureturing.lean" or path.startswith(("D5/", "Reg/")) and path.endswith(".lean"):
        return path.removesuffix(".lean").replace("/", ".")
    return None


def shared_change(paths):
    return bool(SHARED.intersection(paths)) or "src/D5Checks/CompareLocalDecls.lean" in paths or any(
        path.startswith("src/D5Checks/") and path.endswith(".py")
        and not Path(path).name.startswith("test_") for path in paths)


PIN_FILES = {"lakefile.toml", "lake-manifest.json", "Reg/lake-manifest.json"}


def git_blob(repo, commit, path):
    return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=repo)


def omega_workflow_inputs(content, yaml):
    def fields(node):
        if not isinstance(node, yaml.MappingNode):
            raise ValueError("expected a workflow mapping")
        return {key.value: value for key, value in node.value}

    # Serialize nodes without constructing Python values that coerce plain scalars.
    workflow = fields(yaml.compose(content, Loader=yaml.SafeLoader))
    jobs = fields(workflow.pop("jobs"))
    selected = {}
    pending = ["omega-consumer"]
    while pending:
        name = pending.pop()
        if name in selected:
            continue
        job = jobs[name]
        selected[name] = yaml.serialize(job)
        needs = fields(job).get("needs")
        if isinstance(needs, yaml.ScalarNode):
            pending.append(needs.value)
        elif isinstance(needs, yaml.SequenceNode):
            pending.extend(dep.value for dep in needs.value)
        elif needs is not None:
            raise ValueError("unreadable job needs")
    return {key: yaml.serialize(node) for key, node in workflow.items()}, selected


def effective_paths(paths, base):
    if CURRENT_WORKFLOW not in paths or not base or not re.fullmatch("[0-9a-f]{40}", base):
        return paths
    try:
        import yaml  # Provided by python3-yaml on hosted Ubuntu.
    except ImportError:
        return paths
    try:
        # Disable lazy fetch on partial clones, including Git versions that
        # lack GIT_NO_LAZY_FETCH.
        env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="")
        before, after = (omega_workflow_inputs(subprocess.check_output(
            ["git", "show", f"{rev}:{CURRENT_WORKFLOW}"], cwd=ROOT, env=env,
            stderr=subprocess.DEVNULL), yaml) for rev in (base, "HEAD"))
    except (OSError, subprocess.CalledProcessError, yaml.YAMLError, KeyError, TypeError, ValueError, RecursionError):
        return paths
    if before == after:
        return [path for path in paths if path != CURRENT_WORKFLOW]
    return paths


def upstream_delta(repo, old, new):
    changes = subprocess.check_output(["git", "diff", "--no-renames", "--name-only", "-z", old, new, "--"],
                                      cwd=repo).decode().split("\0")
    modules = set()
    for path in filter(None, changes):
        if path == "lakefile.toml":
            # Publishing a new tag or changing archive discovery does not change Lean inputs.
            configs = [tomllib.loads(git_blob(repo, sha, path).decode()) for sha in (old, new)]
            for config in configs:
                for field in ("version", "preferReleaseBuild", "releaseRepo"):
                    config.pop(field, None)
            if configs[0] == configs[1]:
                continue
        if path.startswith((".github/", "docs/", ".chrono-harness/", "skills/")) or path in {
                "README.md", "LICENSE", "AGENTS.md", "CLAUDE.md"}:
            continue
        prefix = next((p for p in ("src/", "strict/", "checks/mathlib/src/") if path.startswith(p)), None)
        if prefix and path.endswith(".lean"):
            name = path.removeprefix(prefix).removesuffix(".lean").replace("/", ".")
            if namespace(name) in {"OmegaInit", "OmegaMathlib", "OmegaMath"}:
                modules.add(name)
                continue
        # Compiler, comparison rules, facade generation, toolchain or other shared inputs.
        return None
    return modules


def pin_delta(paths, base):
    if not base or not PIN_FILES.intersection(paths) or shared_change(set(paths) - PIN_FILES):
        return None
    if not re.fullmatch("[0-9a-f]{40}", base):
        raise ValueError("expected the verified base commit for the host change")
    if not subprocess.check_output(["git", "ls-tree", base, "--", "Meta/omegamath-release.json"], cwd=ROOT):
        return None  # First adoption runs the complete consumer check.
    versions = set()
    for path in sorted(PIN_FILES):
        old, before = host_pin_file(path, git_blob(ROOT, base, path))
        new, after = host_pin_file(path, (ROOT / path).read_bytes())
        if before != after:
            return None
        versions.add((old, new))
    if len(versions) != 1:
        raise ValueError("inconsistent root and Reg OmegaMath pins")
    old, new = versions.pop()
    if old == new:
        return set()
    subprocess.run(["lake", "env", "true"], cwd=ROOT, check=True)
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    repo = ROOT / manifest["packagesDir"] / "omegamath"
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip() != new:
        raise ValueError("OmegaMath checkout differs from the candidate pin")
    if subprocess.run(["git", "cat-file", "-e", old + "^{commit}"], cwd=repo, capture_output=True).returncode:
        subprocess.run(["git", "fetch", "--no-tags", "--depth=1", OMEGA_URL, old], cwd=repo, check=True)
    return upstream_delta(repo, old, new)


def select(graph, consumers, paths, *, omega_modules=()):
    eligible = {name for name in consumers if namespace(name) in CONSUMER_ROOTS}
    if paths is None:
        return sorted(eligible)
    paths = set(paths)
    changed = {name for path in paths if (name := downstream_module(path))}
    changed.update(omega_modules)
    reverse = defaultdict(set)
    for name, imports in graph.items():
        for dependency in imports:
            reverse[dependency].add(name)
    missing = {name for name in changed - graph.keys() if reverse[name]}
    if missing:
        raise ValueError(f"removed consumer inputs still imported: {sorted(missing)}")
    if shared_change(paths):
        return sorted(eligible)
    if paths & REG_INPUTS:
        changed.update(name for name in graph if namespace(name) in {"Reg", "LeanInformationAuditInterface"})
    affected = set(changed)
    pending = list(affected)
    while pending:
        for importer in reverse[pending.pop()] - affected:
            affected.add(importer)
            pending.append(importer)
    return sorted(eligible & affected)


def activation(contract, paths):
    """Refine host-source hits through the header preflight."""
    from ci_contract import matches, parse
    units = parse("\n".join(contract["CI_UNITS"]))
    other_paths = [path for path in paths if not downstream_module(path)]
    if matches(units, other_paths)["omega-consumer"]:
        return "run"
    return "headers" if matches(units, paths)["omega-consumer"] else "skip"


def host_header_graph():
    profile = ROOT / "Meta/omega-host-headers"
    if (profile / "mise.toml").is_file():
        output = subprocess.check_output(
            ["mise", "-C", str(profile), "exec", "http:trureturing-interface-inventory", "--",
             "trureturing-interface-inventory", "--omega-host-headers", str(ROOT)],
            cwd=ROOT, env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"},
        )
        return {name: set(imports) for name, imports in json.loads(output).items()}

    from lean_artifact_inventory import project_imports, workspace_modules
    modules = {name: module for name, module in workspace_modules(ROOT).items()
               if namespace(name) in CONSUMER_ROOTS | {"LeanInformationAuditInterface"}}
    external = {}
    graph = project_imports(ROOT, modules, external=external)
    for name, imports in external.items():
        graph[name].update(imports)
    return graph


def host_source_impact(paths):
    """Resolve package headers only when host headers leave consumer eligibility undecided."""
    sys.path.insert(0, str(ROOT / "src/D5Checks"))
    from host_lake import OMEGA_ROOTS
    from pure_mathlib import LIBRARIES

    graph = host_header_graph()
    # A changed prerequisite may itself be pure Mathlib. Inspect the prerequisites
    # of its reverse importers as well, including the pinned Reg interface.
    affected = select(graph, graph, paths)
    imports = {dep for name in reachable(graph, affected) for dep in graph[name]
               if namespace(dep) in OMEGA_ROOTS}
    if not imports:
        return False
    if "OmegaBuild.Commands" in imports or any(namespace(dep) in LIBRARIES for dep in imports):
        return True

    # OmegaChecks and other OmegaBuild helpers can import just Lean, or lead
    # transitively to a consumer seed. Use the pinned selector on their real headers.
    adapter, lean = portable_adapter()
    _, upstream = adapter.upstream_portable().import_graph(lean)
    graph.update(upstream)
    missing = {dep for name in reachable(graph, affected) for dep in graph[name]
               if namespace(dep) in OMEGA_ROOTS and dep not in graph}
    if missing:
        raise ValueError(f"missing imported Omega modules: {sorted(missing)}")
    return not set(affected).isdisjoint(adapter.consumers(graph))


def portable_adapter():
    # Lake resolves the pinned dependency before the adapter reads package sources.
    lean = subprocess.check_output(["lake", "env", "printenv", "LEAN"], cwd=ROOT, text=True).strip()
    sys.path.insert(0, str(ROOT / "src/D5Checks"))
    import portable
    return portable, lean


def discover(changed, base=None, *, preflight=False):
    paths = read_changed(changed) if changed is not None else None
    if changed is not None and paths is None:
        raise ValueError(f"missing changed-path manifest: {changed}")
    if paths is not None:
        paths = effective_paths(paths, base)
    scope = {"consumers": [], "verify_release": paths is None or bool(RELEASE_INPUTS.intersection(paths))}
    modules = pin_delta(paths, base) if paths is not None else None
    if modules is not None:
        paths = set(paths) - PIN_FILES
        print(f"OmegaMath pin delta: {len(modules)} changed library modules", flush=True)
    if paths is not None and not (modules or shared_change(paths) or REG_INPUTS.intersection(paths)
                                  or any(downstream_module(path) for path in paths)):
        return scope, None, None
    if preflight and paths is not None and modules is None:
        from ci_contract import load
        contract, _ = load(ROOT)
        if activation(contract, paths) == "headers" and not host_source_impact(paths):
            return scope, None, None
    adapter, lean = portable_adapter()
    sources, graph = adapter.import_graph(lean, with_reg=True)
    from pure_mathlib import candidates, check_private_imports
    direct = candidates(graph, graph.keys())
    selection_graph = graph
    if modules:
        # The strict graph, product facades and Mathlib reference facades can have different imports.
        upstream = adapter.upstream_portable()
        _, reference = upstream.import_graph(lean, official_basis=True)
        _, product = upstream.source_graph(lean, upstream.PRODUCT_FOUNDATION_SOURCES)
        selection_graph = dict(graph)
        for variant in (reference, product):
            for name, imports in variant.items():
                selection_graph[name] = selection_graph.get(name, set()) | imports
    scope["consumers"] = select(selection_graph, adapter.consumers(graph), paths, omega_modules=modules or ())
    selected = set(scope["consumers"])
    check_private_imports(lean, sources, graph, [name for name in direct if name in selected])
    return scope, adapter, (sources, graph)


def load_scope(path):
    scope = json.loads(path.read_text())
    if (not isinstance(scope, dict) or set(scope) != {"consumers", "verify_release"}
            or type(scope["verify_release"]) is not bool):
        raise ValueError(f"invalid downstream consumer scope: {path}")
    names = scope["consumers"]
    if (not isinstance(names, list) or not all(isinstance(name, str) and namespace(name) in CONSUMER_ROOTS
                                               for name in names) or names != sorted(set(names))):
        raise ValueError(f"invalid downstream consumer scope: {path}")
    return scope


def check(names, adapter, discovered=None):
    if names:
        # Explicit scoped mode leaves the upstream qualification suite to the release producer.
        adapter.check(names, "both", basis_roots=[], common_roots=(), discovered=discovered)
    else:
        print("No affected downstream Omega consumers", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default=os.environ.get("CI_EXPECTED_BASE"))
    parser.add_argument("--changed", type=Path, default=os.environ.get("CI_CHANGED_PATHS_FILE"))
    parser.add_argument("--scope", type=Path, default=os.environ.get("OMEGA_SCOPE_FILE"))
    parser.add_argument("--write-scope", type=Path)
    parser.add_argument("--cache-targets", type=Path)
    parser.add_argument("--dag-plan", type=Path)
    parser.add_argument("--collect-dag", type=Path)
    parser.add_argument("--reports", type=Path)
    parser.add_argument("--output", type=Path)
    preflight = parser.add_mutually_exclusive_group()
    preflight.add_argument("--activation", action="store_true")
    preflight.add_argument("--host-impact", action="store_true")
    args = parser.parse_args()
    if args.activation:
        if args.changed is None:
            parser.error("activation requires a changed-path manifest")
        try:
            manifest = args.changed.read_bytes()
        except FileNotFoundError:
            parser.error("activation requires a changed-path manifest")
        flags = []
        if CURRENT_WORKFLOW.encode() in manifest.split(b"\0") and not effective_paths([CURRENT_WORKFLOW], args.base):
            flags.append("--unchanged-workflow")
        subprocess.run(
            ["mise", "-C", str(ROOT / "Meta/ci-path-selection"), "exec",
             "http:trureturing-ci-detect", "http:chrono-ci", "--", "/usr/bin/env", "-C", str(ROOT),
             "trureturing-ci-detect", "--omega-activation", *flags],
            input=manifest, check=True, env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"},
        )
        return
    if args.host_impact:
        from ci_contract import load
        paths = read_changed(args.changed) if args.changed else None
        if paths is None:
            parser.error("activation requires a changed-path manifest")
        contract, _ = load(ROOT)
        paths = effective_paths(paths, args.base)
        route = activation(contract, paths)
        if route == "headers":
            print(str(host_source_impact(paths)).lower())
        else:
            parser.error("--host-impact requires a host-source hit")
        return
    if args.collect_dag:
        from omega_consumer_dag import collect_reports
        if not args.reports or not args.output:
            parser.error("--collect-dag requires --reports and --output")
        return collect_reports(args.collect_dag, args.reports, args.output)
    if args.dag_plan and not args.write_scope:
        parser.error("--dag-plan requires --write-scope")
    if args.write_scope:
        if not args.changed or not args.cache_targets or args.scope:
            parser.error("--write-scope requires --changed and --cache-targets")
        scope, adapter, discovered = discover(args.changed, args.base)
        if args.dag_plan:
            from omega_consumer_dag import discover_plan
            lean = adapter.output("lake", "env", "printenv", "LEAN").strip() if scope["consumers"] else None
            plan = discover_plan(scope, adapter, discovered, lean)
            args.dag_plan.write_text(json.dumps(plan, separators=(",", ":")) + "\n")
        names = scope["consumers"]
        args.write_scope.write_text(json.dumps(scope) + "\n")
        args.cache_targets.write_text("".join(name + "\n" for name in names))
        if names and (output := os.environ.get("GITHUB_OUTPUT")):
            with open(output, "a") as stream:
                print(f"targets-file={args.cache_targets}", file=stream)
                print(f"report-file={REPORT}", file=stream)
        print(f"Downstream Omega scope: {len(names)} consumers", flush=True)
    else:
        if args.scope:
            scope = load_scope(args.scope)
            adapter = discovered = None
        else:
            scope, adapter, discovered = discover(args.changed, args.base, preflight=True)
        if scope["verify_release"]:
            subprocess.run(
                ["mise", "-C", str(ROOT / "Meta/omegamath-verifier"), "exec",
                 "http:trureturing-omega-release", "http:chrono-distribution", "--",
                 "/usr/bin/env", "-C", str(ROOT), "trureturing-omega-release"],
                cwd=ROOT, check=True, env=os.environ | {"MISE_ACTIVATE_AGGRESSIVE": "1"},
            )
        if scope["consumers"] and adapter is None:
            adapter, _ = portable_adapter()
        check(scope["consumers"], adapter, discovered)


if __name__ == "__main__":
    main()
