"""Compile downstream mathematical sources against the strict and pinned standard libraries."""
import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from host_lake import (COMMON_SRC, INSPECTOR, REFERENCE, ROOT, UPSTREAM, UPSTREAM_SRC,
                       lake_layout, upstream_portable)


AUDIT = UPSTREAM / ".lake/build/bin/omegaAudit"
BASIS = {"OmegaInit", "OmegaMathlib"}
STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def root(name):
    return name.split(".", 1)[0]


def output(*args, **kwargs):
    return subprocess.check_output(args, cwd=ROOT, text=True, **kwargs)


def import_graph(lean, pathspecs=None, *, with_reg=False, official_basis=False):
    upstream = upstream_portable()
    if official_basis:
        return upstream.import_graph(lean, official_basis=True)
    include_library = pathspecs is None or any(p.startswith(("src/", "strict/")) for p in pathspecs)
    sources, graph = upstream.import_graph(lean) if include_library else ({}, {})
    if pathspecs is None:
        pathspecs = ("D5/*.lean", "Trureturing.lean")
    else:
        pathspecs = tuple(p for p in pathspecs if not p.startswith(("src/", "strict/")))
    if with_reg:
        pathspecs = (*pathspecs, "Reg/*.lean")
    host_sources = {}
    if pathspecs:
        files = output("git", "ls-files", "-co", "--exclude-standard", "-z", "--",
                       *pathspecs).split("\0")
        for file in files:
            if file and (ROOT / file).is_file():
                name = file.removesuffix(".lean").replace("/", ".")
                host_sources[name] = ROOT / file
    if with_reg:
        if not (INSPECTOR / "lakefile.toml").is_file():
            raise RuntimeError("Reg requires the pinned inspector interface; run make install-tools")
        for path in [*INSPECTOR.glob("LeanInformationAuditInterface.lean"),
                     *(INSPECTOR / "LeanInformationAuditInterface").rglob("*.lean")]:
            host_sources[".".join(path.relative_to(INSPECTOR).with_suffix("").parts)] = path
    if sources.keys() & host_sources.keys():
        raise RuntimeError(f"host source shadows omegamath: {sorted(sources.keys() & host_sources.keys())}")
    graph.update(upstream.parse_import_graph(lean, host_sources, cwd=ROOT))
    return {**sources, **host_sources}, graph


def consumers(graph):
    return upstream_portable().consumers(graph)


def closure(graph, roots):
    return upstream_portable().closure(graph, roots)


@dataclass
class ComparisonGroup:
    owners: set[str]
    clients: list[str]
    ports: list[str]
    hosted: bool


def comparison_groups(graph, names, ports, mixed):
    # Raw OmegaInit and official Init define some of the same kernel names.
    # Each comparison needs compatible imports and all of its project prerequisites.
    official = upstream_portable().host_modules(graph, names) - mixed
    names_set = set(names)
    for owners, hosted, include_basis in (
        (names_set - official - mixed, False, True),
        (names_set & official, False, False),
        (names_set & mixed, True, False),
    ):
        required = set(closure(graph, owners))
        group_ports = [name for name in ports if include_basis or name in required]
        if owners or group_ports:
            yield ComparisonGroup(owners, [name for name in names if name in required], group_ports, hosted)


def build_audit(environment=None):
    subprocess.run(["lake", "build", "@omegamath/omegaAudit"], cwd=ROOT, env=environment, check=True)


def backend_plan(official_path, names, environment=None, *, prepared=False):
    return upstream_portable().backend_plan(official_path, names, environment,
                                            prepared=prepared, cwd=ROOT)


def derived_facades(lean, strict, basis, official_path):
    return upstream_portable().derived_facades(lean, strict, basis, official_path)


def dependency_paths():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    return {(ROOT / manifest["packagesDir"] / p["name"] / ".lake/build/lib/lean").resolve()
            for p in manifest["packages"] if p["name"] != "omegamath"}


def backend_artifacts(strict, with_reg, sources, stage, packages, lean, environment,
                      common_dir=None, *, reference=False, snapshots=None, hosted=None, quiet=False):
    profile = None
    compiler_inputs = {}
    if hosted is not None:
        view, key = hosted
        # Lake can write witness artifacts. Give it a copy of the verified projection.
        hosted_lib = stage.parent / "hosted-lake"
        if snapshots is not None and view not in snapshots:
            snapshots[view] = artifact_snapshot(view)
        shutil.copytree(view, hosted_lib)
        if snapshots is not None:
            compiler_inputs = artifact_snapshot(hosted_lib)
            expected = {path.relative_to(view): stamp[0] for path, stamp in snapshots[view].items()}
            actual = {path.relative_to(hosted_lib): stamp[0] for path, stamp in compiler_inputs.items()}
            if actual != expected:
                raise RuntimeError(f"Lake's copy differs from the staged hosted projection: {view}")
        profile = (hosted_lib, key)
    lake, libraries = lake_layout(strict, with_reg, common_dir, reference=reference, hosted=profile)
    if quiet:
        lake = [lake[0], "--log-level=error", *lake[1:]]
    cached = not quiet and common_dir is None and (strict or reference) and os.environ.get("OMEGA_OVERLAY_CACHE")
    if cached:
        from overlay_cache import use_cache
        label = "hosted" if hosted else "strict" if strict else "reference"
        use_cache("restore", label, libraries, sources)
    staged = upstream_portable().stage_artifacts(lake, libraries, sources, stage, packages, lean,
                                                 environment, cwd=ROOT, snapshots=snapshots)
    if any(not path.is_file() or source_fingerprint(path) != stamp for path, stamp in compiler_inputs.items()):
        raise RuntimeError(f"hosted projection changed during Lake compilation: {hosted_lib}")
    if cached:
        use_cache("publish", label, libraries, sources)
    return os.pathsep.join((str(view), staged)) if hosted is not None else staged


def compare_consumers(strict_path, reference_path, modules, basis, environment, *, report=None, hosted=None,
                      executable=AUDIT):
    env = {**environment, "OMEGA_CACHE_CONSUMER_MODE": "common-interface"}
    if report is not None:
        env.update(OMEGA_CACHE_CONSUMER_MODE="official-interface", OMEGA_OFFICIAL_AXIOM_REPORT=str(report))
    command = [executable, "--consumer"] if hosted is None else [executable, "--hosted-consumer", *hosted]
    subprocess.run([*command, strict_path, reference_path, *modules, "--basis", *basis],
                   cwd=ROOT, env=env, check=True)
    if report is not None and not report.is_file():
        raise RuntimeError(f"consumer audit did not produce its official axiom report: {report}")


def publish(tree, destination):
    return upstream_portable().publish(tree, destination)


def source_fingerprint(path):
    return upstream_portable().source_fingerprint(path)


def read_measurement(path, names):
    rows = json.loads(path.read_text())
    if not isinstance(rows, list) or [row["module"] for row in rows] != names:
        raise RuntimeError(f"unexpected module inventory in {path}")
    for module in rows:
        if module.keys() != {"module", "declarations"}:
            raise RuntimeError(f"unexpected canonical measurement fields for {module['module']}")
        keys = set()
        for row in module["declarations"]:
            key = row["nameKey"]
            if not isinstance(key, str) or not isinstance(row["kind"], str):
                raise RuntimeError(f"invalid declaration identity for {module['module']}")
            expected = {"nameKey", "kind", "statementTypeAddress", "includeInStatement", "axioms"}
            if row["includeInStatement"]:
                expected.add("libraries")
            if row.keys() != expected:
                raise RuntimeError(f"unexpected declaration measurement fields for {key}")
            if key in keys:
                raise RuntimeError(f"duplicate declaration in {module['module']}: {key}")
            keys.add(key)
            address = row["statementTypeAddress"]
            if not (isinstance(address, str) and address.startswith("sha256:") and
                    len(address) == 71 and all(c in "0123456789abcdef" for c in address[7:])):
                raise RuntimeError(f"invalid statement address for {key}")
            if type(row["includeInStatement"]) is not bool:
                raise RuntimeError(f"invalid inclusion status for {key}")
            fields = ["axioms", "libraries"] if row["includeInStatement"] else ["axioms"]
            for field in fields:
                values = row[field]
                if not isinstance(values, list) or any(not isinstance(v, str) for v in values):
                    raise RuntimeError(f"invalid {field} for {key}")
                if len(set(values)) != len(values):
                    raise RuntimeError(f"duplicate {field} for {key}")
    return rows


def declaration_rows(module):
    return {row["nameKey"]: row for row in module["declarations"]}


def normalize_row(row):
    return {key: sorted(value) if key in {"axioms", "libraries"} else value
            for key, value in row.items()}


def same_measurement(first, second):
    return ({key: normalize_row(row) for key, row in declaration_rows(first).items()}
            == {key: normalize_row(row) for key, row in declaration_rows(second).items()})


def verify_reference_statements(official, reference):
    def statements(module):
        return {row["nameKey"]: (row["kind"], row["includeInStatement"], row["statementTypeAddress"])
                for row in module["declarations"]}

    for first, second in zip(official, reference, strict=True):
        if first["module"] != second["module"] or statements(first) != statements(second):
            raise RuntimeError(f"product and Mathlib reference statements differ: {first['module']}")


def paired_inventory(official, staged_official, strict, eligible):
    official_by_module = {module["module"]: module for module in staged_official}
    strict_by_module = {module["module"]: module for module in strict}
    if set(official_by_module) != eligible or set(strict_by_module) != eligible:
        raise RuntimeError("paired measurement module inventory mismatch")
    inventory = []
    for module in official:
        name = module["module"]
        if name not in eligible:
            continue
        original = declaration_rows(module)
        if not same_measurement(module, official_by_module[name]):
            raise RuntimeError(f"staged official measurement differs from canonical measurement: {name}")
        counterpart = declaration_rows(strict_by_module[name])
        for key, row in counterpart.items():
            invalid_axioms = set(row["axioms"]) - STANDARD_AXIOMS
            if invalid_axioms:
                raise RuntimeError(f"inadmissible strict axioms for {name}:{key}: {sorted(invalid_axioms)}")
        shared = original.keys() & counterpart.keys()
        for key in sorted(shared):
            row, other = original[key], counterpart[key]
            if row["kind"] != other["kind"]:
                raise RuntimeError(f"strict declaration kind differs for {name}:{key}")
            if row["includeInStatement"] != other["includeInStatement"]:
                raise RuntimeError(f"strict declaration inclusion differs for {name}:{key}")
        inventory.append({
            "moduleName": name,
            "paired": sorted(key for key in shared if original[key]["includeInStatement"]),
            "officialOnly": sorted(original.keys() - counterpart.keys()),
            "strictOnly": sorted(counterpart.keys() - original.keys()),
        })
    return inventory


def verify_frozen_certificate(inventory, certified):
    expected = [[entry["moduleName"], key] for entry in inventory for key in entry["officialOnly"]]
    if certified != expected:
        raise RuntimeError("compiled comparison did not certify the official-only inventory")


def attach_strict_measurement(official, strict, inventory, certified):
    verify_frozen_certificate(inventory, certified)
    eligible = {entry["moduleName"]: entry for entry in inventory}
    strict_by_module = {module["module"]: declaration_rows(module) for module in strict}
    for module in official:
        name = module["module"]
        module["strictEligible"] = name in eligible
        if name not in eligible:
            continue
        rows = declaration_rows(module)
        for key in eligible[name]["officialOnly"]:
            if rows[key]["includeInStatement"]:
                rows[key]["officialDerivedOnly"] = True
        for key in eligible[name]["paired"]:
            row, other = rows[key], strict_by_module[name][key]
            row["strict_omega"] = {
                "declaration_name_key": key,
                "kind": other["kind"],
                "statement_type_address": other["statementTypeAddress"],
                "official_statement_type_address": row["statementTypeAddress"],
                "libraries": sorted(other["libraries"]),
                "axioms": sorted(other["axioms"]),
            }


def measure_staged(inspector, request, names, search_path, destination, environment):
    subprocess.run([inspector, "--frozen-dependencies-v1", request, destination],
                   cwd=ROOT, env={**environment, "LEAN_PATH": search_path}, check=True)
    return read_measurement(destination, names)


def artifact_snapshot(directory):
    return upstream_portable().artifact_snapshot(directory)


def atomic_json(path, value):
    return upstream_portable().atomic_json(path, value)


def frozen_measurement(request, official_path, inspector, destination):
    names = json.loads(request.read_text())
    if not isinstance(names, list) or not all(isinstance(name, str) for name in names):
        raise RuntimeError("expected a list of requested module names")
    if len(set(names)) != len(names):
        raise RuntimeError("duplicate requested module")
    original = read_measurement(official_path, names)
    lean = output("lake", "env", "printenv", "LEAN").strip()
    sources, graph = import_graph(lean, with_reg=any(root(n) == "Reg" for n in names))
    missing = {name for name in names if root(name) == "D5" and name not in sources}
    if missing:
        raise RuntimeError(f"frozen module outside source discovery: {sorted(missing)}")
    eligible = set(consumers(graph)) & set(names)
    if not eligible:
        attach_strict_measurement(original, [], [], [])
        atomic_json(destination, original)
        return
    check(sorted(eligible), "both", frozen=(original, inspector, destination),
          discovered=(sources, graph))


def check(only, backend="mathlib", destination=None, *, frozen=None, discovered=None,
          basis_roots=None, common_roots=()):
    upstream = upstream_portable()
    lean = output("lake", "env", "printenv", "LEAN").strip()
    scoped = basis_roots is not None
    with_reg = ((backend == "both" and frozen is None and not scoped)
                or any(root(name) == "Reg" for name in only))
    sources, graph = discovered if discovered is not None else import_graph(lean, with_reg=with_reg)
    selected = consumers(graph)
    portable_clients = [name for name in selected if name.startswith("OmegaChecks.Portable.")]
    if only or scoped:
        if set(only) - set(selected):
            raise ValueError(f"outside the strict downstream closure: {sorted(set(only) - set(selected))}")
        selected = sorted(set(only))
    if not selected and not basis_roots:
        raise RuntimeError("no downstream consumers selected")
    print(f"Portable consumer targets ({len(selected)}): {' '.join(selected)}", flush=True)
    all_basis = {name for name in graph if root(name) in BASIS}
    facades, _ = import_graph(lean, official_basis=True) if backend == "both" else ({}, {})
    if backend == "both" and all_basis != set(facades):
        raise RuntimeError(f"reference and strict module trees differ: {sorted(all_basis ^ set(facades))}")
    roots = [*selected, *basis_roots] if scoped else selected if only else [*selected, *all_basis]
    modules = closure(graph, roots)
    basis = [n for n in modules if root(n) in BASIS]
    downstream = [n for n in modules if root(n) not in BASIS | {"OmegaBuild"}]
    # The admission-only profile covers the designated portable clients and the entire basis.
    if not scoped and backend == "both" and frozen is None:
        common_roots = [*all_basis, *portable_clients]
    common_modules = closure(graph, common_roots)
    compiled = dict.fromkeys([*modules, *common_modules])
    with_reg = any(root(n) in {"Reg", "LeanInformationAuditInterface"} for n in compiled)
    strict_sources = {name: sources[name] for name in compiled}
    official_sources = {name: UPSTREAM_SRC.joinpath(*name.split(".")).with_suffix(".lean")
                        if root(name) in BASIS else sources[name]
                        for name in compiled}
    reference_sources = {}
    mixed_candidates = set()
    if backend == "both":
        mixed_candidates = upstream.host_modules(graph, compiled, require_omega=True)
        certificate_roots = [upstream.CERTIFICATE]
        if mixed_candidates:
            certificate_roots.append(upstream.HOSTED_CERTIFICATE)
        certificates = closure(graph, certificate_roots)
        reference_sources = {name: facades.get(name, source) for name, source in official_sources.items()}
        reference_sources.update((name, sources[name]) for name in certificates)

    tracked = set()
    if backend != "mathlib":
        tracked.update(strict_sources.values())
        tracked.update(sources[name] for name in closure(graph, ["OmegaChecks.InitCompiler"]))
    tracked.update(official_sources.values())
    tracked.update(reference_sources.values())
    if backend == "both":
        tracked.update(REFERENCE / file for file in ("lakefile.toml", "lake-manifest.json"))
    tracked.update(directory / file for directory in (ROOT, UPSTREAM)
                   for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"))
    if with_reg:
        tracked.update(directory / file for directory in (ROOT / "Reg", INSPECTOR)
                       for file in ("lakefile.toml", "lake-manifest.json"))
    tracked.update([Path(__file__), Path(__file__).with_name("host_lake.py"),
                    UPSTREAM_SRC / "OmegaChecks/portable.py", UPSTREAM_SRC / "OmegaChecks/strict_lake.py",
                    UPSTREAM_SRC / "OmegaChecks/Portable/ArtifactHashes.lean"])
    if backend != "mathlib":
        tracked.update((UPSTREAM_SRC / "OmegaBuild/Commands.lean", UPSTREAM_SRC / "OmegaBuild/Plan.lean",
                        UPSTREAM_SRC / "OmegaChecks/hosted.py"))
    if backend == "both":
        tracked.update(sources[name] for name in closure(graph, ["OmegaChecks.Portable.Exports"]))
        tracked.update(sources[name] for name in closure(graph, ["OmegaChecks.Audit"]))
        if mixed_candidates:
            tracked.update(sources[name] for name in closure(graph, ["OmegaChecks.InitPort.Hosted"]))
    if frozen is not None:
        tracked.add(frozen[1])
    source_hashes = {path: source_fingerprint(path) for path in tracked}
    packages = dependency_paths()
    environment = upstream.clean_environment()
    if destination:
        destination = Path(destination).absolute()
        destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="omega-portable-", dir=destination.parent if destination else None) as temp:
        temp = Path(temp).resolve()
        strict, official = temp / "strict", temp / "standard"
        snapshots = {}
        stage_options = {"snapshots": snapshots, "quiet": frozen is not None}
        official_path = backend_artifacts(False, with_reg, official_sources, official, packages,
                                          lean, environment, **stage_options)
        skipped = {}
        mixed = set()
        if backend != "mathlib":
            plan = backend_plan(official_path, list(compiled), environment)
            skipped = plan["mathlibOnly"]
            strict_sources = {n: path for n, path in strict_sources.items() if n not in skipped}
            downstream = [n for n in downstream if n not in skipped]
            common_modules = closure(graph, [n for n in common_roots if n not in skipped])
            strict.mkdir()
            if strict_sources:
                mixed = mixed_candidates & strict_sources.keys()
                isolated_sources = {n: path for n, path in strict_sources.items() if n not in mixed}
                strict_path = backend_artifacts(True, with_reg, isolated_sources, strict, packages, lean,
                                                environment, **stage_options)
                if mixed:
                    projection = temp / "projection"
                    files = upstream.foundation_files(strict)
                    key = upstream.fingerprint(strict, files)
                    upstream.make_view(strict, projection, files, snapshot=True)
                    snapshots[projection] = artifact_snapshot(projection)
                    required = set(closure(graph, mixed))
                    witnesses = {n: path for n, path in strict_sources.items()
                                 if n in required and root(n) not in BASIS | {"OmegaMath"}}
                    hosted_path = backend_artifacts(True, with_reg, witnesses, temp / "witnesses", packages,
                                                    lean, environment, hosted=(projection, key), **stage_options)

        def compare(group, reference, env, *, report=None):
            compare_consumers(hosted_path if group.hosted else strict_path, reference, group.clients,
                              group.ports, env, report=report, hosted=(strict, projection) if group.hosted else None)

        if backend == "both" and (downstream or basis or common_modules):
            reference_path = backend_artifacts(
                False, with_reg, {name: source for name, source in reference_sources.items() if name not in skipped},
                temp / "reference", packages, lean, environment, reference=True, **stage_options)
        if common_modules:
            common_basis = [name for name in common_modules if root(name) in BASIS]
            normal, common = derived_facades(lean, strict, common_basis, reference_path)
            common_downstream = [name for name in common_modules if root(name) not in BASIS | {"OmegaBuild"}]
            common_sources = {name: reference_sources[name] for name in [*common_modules, *certificates]}
            for name, expected in normal.items():
                if facades[name].read_bytes() != expected:
                    raise RuntimeError(f"{facades[name]} does not re-export the compiled strict interface")
                path = COMMON_SRC.joinpath(*name.split(".")).with_suffix(".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                if not path.exists() or path.read_bytes() != common[name]:
                    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
                        f.write(common[name])
                    os.replace(f.name, path)
                source_hashes[path] = source_fingerprint(path)
                if source_hashes[path][0] != hashlib.sha256(common[name]).digest():
                    raise RuntimeError(f"generated interface changed before compilation: {path}")
                common_sources[name] = path
            common_reg = any(root(name) in {"Reg", "LeanInformationAuditInterface"} for name in common_sources)
            common_path = backend_artifacts(False, common_reg, common_sources, temp / "common", packages,
                                            lean, environment, COMMON_SRC, **stage_options)
        if backend == "both" and frozen is None:
            build_audit(environment)
        upstream.verify_artifact_snapshots(snapshots)
        if common_modules:
            for group in comparison_groups(graph, common_downstream, common_basis, mixed):
                compare(group, common_path, environment)
            print(f"Common computational interface checked: {len(common_basis)} basis modules, "
                  f"{len(common_downstream)} downstream modules", flush=True)
        if backend == "both" and frozen is None:
            staged_report = temp / "official-axioms.json"
            measured = {}
            for index, group in enumerate(comparison_groups(graph, downstream, basis, mixed)):
                group_report = temp / f"official-axioms-{index}.json"
                compare(group, reference_path, environment, report=group_report)
                for row in json.loads(group_report.read_text())["declarations"]:
                    identity = row["name"], row["module"]
                    if measured.setdefault(identity, row) != row:
                        raise RuntimeError(f"inconsistent official axiom measurement for {identity}")
            excluded = {name: skipped[name] for name in modules if name in skipped}
            report = {"backend": "mathlib", "consumerModules": [*downstream, *excluded],
                      "declarations": [measured[name] for name in sorted(measured)], "mathlibOnly": excluded}
            report["declarations"].extend(row for row in plan["declarations"] if row["module"] in excluded)
            atomic_json(staged_report, report)
        if frozen is not None:
            canonical, inspector, response = frozen
            request = temp / "frozen-request.json"
            eligible = [name for name in selected if name not in skipped]
            request.write_text(json.dumps(selected))
            official_rows = measure_staged(inspector, request, selected, official_path,
                                           Path(temp) / "official-dependencies.json", environment)
            canonical_by_name = {module["module"]: module for module in canonical}
            for measured in official_rows:
                name = measured["module"]
                if name in skipped:
                    if not same_measurement(measured, canonical_by_name[name]):
                        raise RuntimeError(f"staged official measurement differs from canonical measurement: {name}")
                    canonical_by_name[name]["mathlibOnly"] = skipped[name]
            inventory, strict_rows, certified = [], [], []
            if eligible:
                request.write_text(json.dumps(eligible))
                paired_official = [row for row in official_rows if row["module"] not in skipped]
                reference_rows = measure_staged(inspector, request, eligible, reference_path,
                                                temp / "reference-dependencies.json", environment)
                verify_reference_statements(paired_official, reference_rows)
                build_audit(environment)
                positions = {row["module"]: index for index, row in enumerate(canonical)}
                for index, group in enumerate(comparison_groups(graph, downstream, basis, mixed)):
                    group_names = [name for name in eligible if name in group.owners]
                    group_modules = set(group_names)
                    group_rows = []
                    if group_names:
                        request.write_text(json.dumps(group_names))
                        group_rows = measure_staged(inspector, request, group_names,
                                                    hosted_path if group.hosted else strict_path,
                                                    temp / f"strict-dependencies-{index}.json", environment)
                    group_inventory = paired_inventory(
                        canonical, [row for row in paired_official if row["module"] in group_modules],
                        group_rows, group_modules)
                    inventory_path = temp / f"frozen-inventory-{index}.json"
                    certificate_path = temp / f"frozen-certificate-{index}.json"
                    inventory_path.write_text(json.dumps(group_inventory))
                    compare(group, reference_path, {**environment, "OMEGA_FROZEN_INVENTORY": str(inventory_path),
                                                    "OMEGA_FROZEN_CERTIFICATE": str(certificate_path)})
                    group_certificate = json.loads(certificate_path.read_text())
                    verify_frozen_certificate(group_inventory, group_certificate)
                    inventory.extend(group_inventory)
                    strict_rows.extend(group_rows)
                    certified.extend(group_certificate)
                if {entry["moduleName"] for entry in inventory} != set(eligible):
                    raise RuntimeError("paired measurement module inventory mismatch")
                inventory.sort(key=lambda entry: positions[entry["moduleName"]])
                certified.sort(key=lambda entry: positions[entry[0]])
            attach_strict_measurement(canonical, strict_rows, inventory, certified)
        upstream.verify_artifact_snapshots(snapshots)
        for path, original in source_hashes.items():
            if source_fingerprint(path) != original:
                raise RuntimeError(f"source changed during the backend check: {path}")
        if frozen is not None:
            atomic_json(response, canonical)
            print(f"Paired frozen measurements checked: {len(eligible)} modules", flush=True)
            return
        if destination:
            keep = set(official_sources)
            if only and backend == "both":
                keep = set(modules)
            elif with_reg and not only:
                # The root publication excludes the separate Reg package's research-tool artifacts.
                root_targets = [name for name in selected if root(name) not in {"Reg", "LeanInformationAuditInterface"}]
                keep = set(closure(graph, [*root_targets, *all_basis]))
            for name in official_sources.keys() - keep:
                base = official.joinpath(*name.split("."))
                for artifact in base.parent.glob(base.name + ".*"):
                    if artifact.is_file():
                        artifact.unlink()
            publish(strict if backend == "strict" else official, destination)
        if backend == "both":
            report_name = "selected-official-axioms.json" if only or scoped else "official-axioms.json"
            report = ROOT / ".lake/build/omega-checks" / report_name
            report.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=report.parent) as report_dir:
                local_report = Path(report_dir) / report.name
                shutil.copyfile(staged_report, local_report)
                local_report.replace(report)
            print(f"Official declaration axiom dependencies: {report}", flush=True)
            print(f"Dual compilation and exported declarations checked: {len(downstream)} modules")
        else:
            print(f"{backend} backend compiled {len(downstream)} downstream modules (single backend)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="restrict the local check to these consumers")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--backend", choices=("both", "strict", "mathlib"), default="mathlib",
                        help="compile one backend locally or verify both (the admission check)")
    parser.add_argument("--output", type=Path, help="publish importable Lean artifacts into this directory")
    modes.add_argument("--frozen-request", type=Path, help="measure eligible requested frozen modules")
    parser.add_argument("--official-measurement", type=Path, help="canonical Inspector response")
    parser.add_argument("--inspector", type=Path, help="prepared reportInspector executable")
    parser.add_argument("--frozen-output", type=Path, help="atomic paired Inspector response")
    args = parser.parse_args()
    if args.frozen_request:
        if args.modules or args.output or not all((args.official_measurement, args.inspector, args.frozen_output)):
            parser.error("--frozen-request requires --official-measurement, --inspector and --frozen-output")
        frozen_measurement(args.frozen_request.resolve(), args.official_measurement.resolve(),
                           args.inspector.resolve(), args.frozen_output.absolute())
    else:
        if any((args.official_measurement, args.inspector, args.frozen_output)):
            parser.error("measurement options require --frozen-request")
        check(args.modules, args.backend, args.output)
