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
from ci_detect import read_changed
from omega_consumer_dag import OMEGA_URL, host_pin_file

CONSUMER_ROOTS = {"D5", "Reg", "Trureturing"}
PIN_FILES = {"lakefile.toml", "lake-manifest.json", "Reg/lake-manifest.json"}
RECEIPT = "Meta/omegamath-release.json"
REPORT = ".lake/build/omega-checks/selected-official-axioms.json"


def namespace(name):
    return name.partition(".")[0]


def downstream_module(path):
    if path == "Trureturing.lean" or path.startswith(("D5/", "Reg/")) and path.endswith(".lean"):
        return path.removesuffix(".lean").replace("/", ".")
    return None


def git_blob(repo, commit, path):
    return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=repo)


def upstream_delta(repo, old, new):
    changes = subprocess.check_output(["git", "diff", "--no-renames", "--name-only", "-z", old, new, "--"],
                                      cwd=repo).decode().split("\0")
    modules = set()
    for path in filter(None, changes):
        if path in {"lakefile.toml", "checks/mathlib/lakefile.toml"}:
            configs = [tomllib.loads(git_blob(repo, sha, path).decode()) for sha in (old, new)]
            for config in configs:
                for field in ("version", "preferReleaseBuild", "releaseRepo", "defaultTargets",
                              "testDriver", "lintDriver", "lean_exe"):
                    config.pop(field, None)
            if configs[0] != configs[1]:
                return None  # Shared library build settings can affect every consumer.
            continue
        if path in {"lean-toolchain", "lake-manifest.json", "checks/mathlib/lean-toolchain",
                    "checks/mathlib/lake-manifest.json"}:
            return None
        prefix = next((p for p in ("src/", "strict/", "checks/mathlib/src/") if path.startswith(p)), None)
        if prefix and path.endswith(".lean"):
            name = path.removeprefix(prefix).removesuffix(".lean").replace("/", ".")
            modules.add(name)
    return modules


def pin_delta(paths, base):
    """Return whether the Omega source pin changed and which modules it affects."""
    if not PIN_FILES.intersection(paths):
        return False, set()
    if not base:
        raise ValueError("a changed Lake pin file requires the host comparison base")
    if not re.fullmatch("[0-9a-f]{40}", base):
        raise ValueError("expected the verified base commit for the host change")
    if not subprocess.check_output(["git", "ls-tree", base, "--", RECEIPT], cwd=ROOT):
        return True, None  # First adoption runs the complete consumer check.
    versions = set()
    for path in sorted(PIN_FILES):
        old, _ = host_pin_file(path, git_blob(ROOT, base, path))
        new, _ = host_pin_file(path, (ROOT / path).read_bytes())
        versions.add((old, new))
    if len(versions) != 1:
        raise ValueError("inconsistent root and Reg OmegaMath pins")
    old, new = versions.pop()
    if old == new:
        return False, set()
    return True, resolved_upstream_delta(old, new)


def resolved_upstream_delta(old, new):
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
    affected = set(changed)
    pending = list(affected)
    while pending:
        for importer in reverse[pending.pop()] - affected:
            affected.add(importer)
            pending.append(importer)
    return sorted(eligible & affected)


def portable_adapter():
    # Lake resolves the pinned dependency before the adapter reads package sources.
    lean = subprocess.check_output(["lake", "env", "printenv", "LEAN"], cwd=ROOT, text=True).strip()
    sys.path.insert(0, str(ROOT / "src/D5Checks"))
    import portable
    return portable, lean


def discover(changed, base=None):
    paths = read_changed(changed) if changed is not None else None
    if changed is not None and paths is None:
        raise ValueError(f"missing changed-path manifest: {changed}")
    verify, modules = pin_delta(paths, base) if paths is not None else (True, None)
    scope = {"consumers": [], "verify_release": verify or RECEIPT in paths}
    if modules == set() and not any(downstream_module(path) for path in paths):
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
    scope["consumers"] = select(selection_graph, adapter.consumers(graph),
                                None if modules is None else paths, omega_modules=modules or ())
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
    args = parser.parse_args()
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
            scope, adapter, discovered = discover(args.changed, args.base)
        if scope["verify_release"]:
            subprocess.run(["make", "verify-omegamath-release"], cwd=ROOT, check=True)
        if scope["consumers"] and adapter is None:
            adapter, _ = portable_adapter()
        check(scope["consumers"], adapter, discovered)


if __name__ == "__main__":
    main()
