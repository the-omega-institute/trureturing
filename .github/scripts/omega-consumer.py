"""Select and check affected downstream Omega consumers using the frozen adapter."""

import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
import json
import os
import re
import shutil
from pathlib import Path
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/scripts/workflow"))
from ci_detect import read_changed

CONSUMER_ROOTS = {"D5", "Reg", "Trureturing"}
SHARED = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "Makefile",
          "Meta/ci-units.json", "Meta/tools-release.json", ".github/workflows/ci-current.yml",
          ".github/scripts/omega-consumer.py", ".github/scripts/test-omega-consumer.py",
          ".github/scripts/omega-audit-results.py", ".github/scripts/test-omega-audit-results.py"}
REG_INPUTS = {"Reg/lakefile.toml", "Reg/lake-manifest.json"}
RELEASE_INPUTS = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "Makefile",
                  "Meta/omegamath-release.json", ".github/scripts/verify-omegamath-release.py",
                  ".github/scripts/test-verify-omegamath-release.py"} | REG_INPUTS
REPORT = ".lake/build/omega-checks/selected-official-axioms.json"


def namespace(name):
    return name.partition(".")[0]


def downstream_module(path):
    if path == "Trureturing.lean" or path.startswith(("D5/", "Reg/")) and path.endswith(".lean"):
        return path.removesuffix(".lean").replace("/", ".")
    return None


def shared_change(paths):
    return bool(SHARED.intersection(paths)) or any(
        path.startswith("src/D5Checks/") and path.endswith(".py") for path in paths)


PIN_FILES = {"lakefile.toml", "lake-manifest.json", "Reg/lake-manifest.json"}
OMEGA_URL = "https://github.com/the-omega-institute/omegamath"


def git_blob(repo, commit, path):
    return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=repo)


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
    scope = {"consumers": [], "verify_release": paths is None or bool(RELEASE_INPUTS.intersection(paths))}
    modules = pin_delta(paths, base) if paths is not None else None
    if modules is not None:
        paths = set(paths) - PIN_FILES
        print(f"OmegaMath pin delta: {len(modules)} changed library modules", flush=True)
    if paths is not None and not (modules or shared_change(paths) or REG_INPUTS.intersection(paths)
                                  or any(downstream_module(path) for path in paths)):
        return scope, None, None
    adapter, lean = portable_adapter()
    sources, graph = adapter.import_graph(lean, with_reg=True)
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


# One runner handles small deltas. Large selections share a finite number of Linux runners.
TARGETS_PER_WORKER = 64
MAX_WORKERS = 4


def partition_consumers(names, graph):
    count = min(MAX_WORKERS, (len(names) + TARGETS_PER_WORKER - 1) // TARGETS_PER_WORKER)
    if count <= 1:
        return [names]
    dependencies = {}
    for name in TopologicalSorter(graph).static_order():
        dependencies[name] = {name}
        for imported in graph.get(name, ()):
            dependencies[name].update(dependencies[imported])
    batches = [[] for _ in range(count)]
    inputs = [set() for _ in batches]
    capacity = (len(names) + count - 1) // count
    for name in sorted(names, key=lambda n: (-len(dependencies[n]), n)):
        required = dependencies[name]
        available = (i for i, batch in enumerate(batches) if len(batch) < capacity)
        # Charge a runner for its current load and for importing more cold dependencies.
        worker = min(available, key=lambda i: (len(inputs[i]) + 2 * len(required - inputs[i]),
                                                len(batches[i]), i))
        batches[worker].append(name)
        inputs[worker].update(required)
    return [sorted(batch) for batch in batches]


def write_matrix(path, scope, graph):
    groups = partition_consumers(scope["consumers"], graph)
    matrix = {"include": [{"shard": i} for i in range(len(groups))]}
    for i, names in enumerate(groups):
        group = {**scope, "consumers": names}
        (path.parent / f"scope-{i}.json").write_text(json.dumps(group) + "\n")
        (path.parent / f"targets-{i}.txt").write_text("".join(n + "\n" for n in names))
    path.write_text(json.dumps(matrix) + "\n")
    print(f"Omega parallel groups: {[len(group) for group in groups]}", flush=True)


def collect_reports(plan, parts, output):
    full = load_scope(plan / "scope.json")
    matrix = json.loads((plan / "matrix.json").read_text())["include"]
    if not 1 <= len(matrix) <= MAX_WORKERS or matrix != [{"shard": i} for i in range(len(matrix))]:
        raise ValueError("invalid Omega worker matrix")
    if {p.name for p in parts.iterdir()} != {str(i) for i in range(len(matrix))}:
        raise ValueError("unexpected or missing Omega worker result")
    assigned = set()
    modes = {}
    declarations = {}
    for i in range(len(matrix)):
        part = parts / str(i)
        if (part / "unit").read_text().strip() != "omega-consumer":
            raise ValueError(f"worker {i} did not execute omega-consumer")
        group = load_scope(plan / f"scope-{i}.json")
        targets = set(group["consumers"])
        if assigned & targets or group["verify_release"] != full["verify_release"]:
            raise ValueError(f"inconsistent Omega scope for worker {i}")
        assigned.update(targets)
        if not targets:
            if len(matrix) != 1 or full["consumers"]:
                raise ValueError(f"empty Omega worker {i}")
            continue
        report = json.loads((part / "report.json").read_text())
        modules = set(report["consumerModules"])
        excluded = report["mathlibOnly"]
        if (report["backend"] != "mathlib" or not targets <= modules or not excluded.keys() <= modules
                or len(modules) != len(report["consumerModules"])):
            raise ValueError(f"incomplete Omega report from worker {i}")
        for name in modules:
            reason = excluded.get(name)
            if modes.setdefault(name, reason) != reason:
                raise ValueError(f"inconsistent backend selection for {name}")
        for row in report["declarations"]:
            name = row["name"]
            if declarations.setdefault(name, row) != row:
                raise ValueError(f"inconsistent official axiom measurement for {name}")
    if assigned != set(full["consumers"]):
        raise ValueError("Omega worker scopes do not cover the selected consumers")
    if assigned:
        output.parent.mkdir(parents=True, exist_ok=True)
        if len(matrix) == 1:
            shutil.copyfile(parts / "0" / "report.json", output)
        else:
            merged = {"backend": "mathlib", "consumerModules": sorted(modes),
                      "declarations": [declarations[n] for n in sorted(declarations)],
                      "mathlibOnly": {n: modes[n] for n in sorted(modes) if modes[n] is not None}}
            output.write_text(json.dumps(merged, separators=(",", ":")) + "\n")
    print(f"Omega reports cover {len(assigned)} selected consumers in {len(matrix)} groups", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default=os.environ.get("CI_EXPECTED_BASE"))
    parser.add_argument("--changed", type=Path, default=os.environ.get("CI_CHANGED_PATHS_FILE"))
    parser.add_argument("--scope", type=Path, default=os.environ.get("OMEGA_SCOPE_FILE"))
    parser.add_argument("--write-scope", type=Path)
    parser.add_argument("--cache-targets", type=Path)
    parser.add_argument("--matrix-file", type=Path)
    parser.add_argument("--collect", type=Path)
    parser.add_argument("--reports", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.collect:
        if not args.reports or not args.output:
            parser.error("--collect requires --reports and --output")
        return collect_reports(args.collect, args.reports, args.output)
    if args.matrix_file and not args.write_scope:
        parser.error("--matrix-file requires --write-scope")
    if args.write_scope:
        if not args.changed or not args.cache_targets or args.scope:
            parser.error("--write-scope requires --changed and --cache-targets")
        scope, _, discovered = discover(args.changed, args.base)
        names = scope["consumers"]
        if args.matrix_file:
            write_matrix(args.matrix_file, scope, discovered[1] if discovered else {})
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
