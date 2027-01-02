"""Host-side Lake adapter for the published OmegaMath Lean tools.

Adapted from OmegaMath src/OmegaChecks/{strict_lake,hosted,portable}.py
at 82c5a17aed5af20c4daa57fb038b492e86f1ac66 (The Omega Institute, Apache-2.0).
Only host workspace operations are retained. All Lean tools, source files and
Lake descriptors come from the package selected by the host lock.
"""
from collections import defaultdict
import fcntl
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

from host_lake import UPSTREAM as ROOT

MATHLIB = ROOT / "checks/mathlib"
MATHLIB_LAKE = ("lake", "-d", MATHLIB)
MATHLIB_BUILD = MATHLIB / ".lake/build"
BUILD = ".lake/build/omega-strict"
SRC = ROOT / "src"
GENERATOR = SRC / "OmegaChecks/InitPort/Hosted.lean"
FOUNDATIONS = ("OmegaInit", "OmegaMathlib", "OmegaMath")
# Syntax modules that the projector copies beside the foundations. Hosted OmegaInit modules import them.
HOSTED_SYNTAX = "OmegaChecks/InitCompiler"
PARTS = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".ilean")
BASIS = {"OmegaInit", "OmegaMathlib"}
FOUNDATION_SOURCES = ("src/OmegaInit.lean", "src/OmegaInit/*.lean",
                      "checks/mathlib/src/OmegaMathlib.lean", "checks/mathlib/src/OmegaMathlib/*.lean")
PRODUCT_FOUNDATION_SOURCES = ("src/OmegaMathlib.lean", "src/OmegaMathlib/*.lean")
STRICT_SOURCES = ("strict/OmegaInit.lean", "strict/OmegaInit/*.lean",
                  "strict/OmegaMathlib.lean", "strict/OmegaMathlib/*.lean")
LIBRARY_SOURCES = ("src/OmegaMath.lean", "src/OmegaMath/*.lean", "src/OmegaChecks.lean",
                   "src/OmegaChecks/*.lean", "src/OmegaBuild.lean", "src/OmegaBuild/*.lean")
CERTIFICATE = "OmegaChecks.Interface.Equations"
HOSTED_CERTIFICATE = "OmegaChecks.InitPort.HostedBitwise"


def byte_seed_object():
    source = ROOT / "src/OmegaChecks/InitPort/byte_seed.c"
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    digest = hashlib.sha256(str(prefix).encode())
    for path in [source, source.with_name("strict_byte_array.h"), source.with_name("strict_nat.h"),
                 prefix / "include/lean/lean.h", ROOT / "lean-toolchain"]:
        digest.update(path.read_bytes())
    folder = ROOT / BUILD / "native"
    folder.mkdir(parents=True, exist_ok=True)
    target = folder / ("byte_seed-" + digest.hexdigest() + ".o")
    if not target.is_file():
        with tempfile.TemporaryDirectory(dir=folder) as tmp:
            obj = Path(tmp) / "byte_seed.o"
            subprocess.run(["leanc", "-fPIC", "-DLEAN_EXPORTING", "-c", source, "-o", obj], cwd=ROOT, check=True)
            os.replace(obj, target)
    return target


def foundation_config(source_dir, build_dir, label):
    comparison = ROOT / "checks/mathlib"
    source = (comparison / "lakefile.toml").read_text()
    # The overlays use the reference workspace's pinned packages and test targets.
    expected = tomllib.loads(source)
    package = tomllib.loads((ROOT / "lakefile.toml").read_text())["name"]
    source = source.replace(f'name = {json.dumps(expected["name"])}\n', f'name = {json.dumps(package)}\n', 1)
    expected["name"] = package
    expected["buildDir"] = str(ROOT / build_dir)
    expected["preferReleaseBuild"] = False
    roots = {"OmegaInit", "OmegaMathlib"}
    libraries = [lib for lib in expected["lean_lib"] if lib["name"] in roots]
    if {lib["name"] for lib in libraries} != roots:
        raise ValueError("missing strict foundation library")
    source = f'buildDir = {json.dumps(expected["buildDir"])}\n' + source
    release = "preferReleaseBuild = "
    official_release = [line for line in source.splitlines(keepends=True) if line.startswith(release)]
    if official_release:
        source = source.replace(official_release[0], release + "false\n", 1)
    else:
        source = release + "false\n" + source
    # Lake resolves relative srcDir values against the package using this
    # descriptor, including when another workspace selects it via --packages.
    for target in [*expected["lean_lib"], *expected["lean_exe"]]:
        original = target["srcDir"]
        base = ROOT / source_dir if source_dir is not None and target in libraries else comparison / original
        target["srcDir"] = str(base.resolve())
        name = re.escape(json.dumps(target["name"]))
        src_dir = re.escape(json.dumps(original))
        field = rf"^(name = {name}\n(?:[^\[\n][^\n]*\n)*?srcDir = ){src_dir}$"
        source = re.sub(field, lambda match: match[1] + json.dumps(target["srcDir"]), source, flags=re.MULTILINE)
    if source_dir == "strict":
        expected["moreLinkArgs"] = [*expected.get("moreLinkArgs", []), str(byte_seed_object())]
        source = "moreLinkArgs = " + json.dumps(expected["moreLinkArgs"]) + "\n" + source
        # The elaborator is a build input. The compiled prelude has no Lean imports.
        omega_init = next(lib for lib in libraries if lib["name"] == "OmegaInit")
        # The plugin loads alternative proof modules on demand during elaboration.
        omega_init["needs"] = ["OmegaChecks.InitCompiler:shared", "+OmegaChecks.InitPort.Alternatives:olean"]
        omega_init["plugins"] = ["OmegaChecks.InitCompiler:shared"]
        source = source.replace('name = "OmegaInit"\n', 'name = "OmegaInit"\n'
                                'needs = ' + json.dumps(omega_init["needs"]) + '\n' +
                                'plugins = ["OmegaChecks.InitCompiler:shared"]\n')
    if tomllib.loads(source) != expected:
        raise ValueError(f"unexpected {label} Lake configuration")
    return write_config(f"omega-{label}.toml", source)


def reference_config():
    """Return the pinned Mathlib comparison descriptor for use by any package."""
    return foundation_config(None, "checks/mathlib/.lake/build", "reference")


def isolated_config():
    return foundation_config("strict", BUILD, "isolated")


def write_config(name, source):
    config = ROOT / ".lake" / name
    config.parent.mkdir(exist_ok=True)
    if not config.exists() or config.read_text() != source:
        with tempfile.NamedTemporaryFile(mode="w", dir=config.parent, delete=False) as f:
            f.write(source)
        os.replace(f.name, config)
    return config


def hosted_overlay(hosted):
    hosted_lib, hosted_key = hosted
    label = "witness-" + hashlib.sha256(str(hosted_lib).encode()).hexdigest()
    build_dir = str(hosted_lib.parent / "witness-build")
    base = foundation_config("strict", build_dir, label).read_text()
    return hosted_config("leanLibDir = " + json.dumps(str(hosted_lib)) + "\n" + base, hosted_key)


def hosted_config(config, key):
    foundations = {"OmegaInit", "OmegaMathlib", "OmegaMath"}
    expected = tomllib.loads(config)
    expected["lean_lib"] = [lib for lib in expected["lean_lib"] if lib["name"] not in foundations]
    pattern = r'^\[\[lean_lib\]\]\nname = "(?:OmegaInit|OmegaMathlib|OmegaMath)"\n.*?(?=^\[\[|\Z)'
    config = re.sub(pattern, "", config, flags=re.MULTILINE | re.DOTALL)
    expected["moreLeanArgs"] = ["-Dweak.omegaHostedBasis=" + key]
    config = "moreLeanArgs = " + json.dumps(expected["moreLeanArgs"]) + "\n" + config
    if tomllib.loads(config) != expected:
        raise ValueError("unexpected hosted witness configuration")
    return write_config("omega-hosted-" + hashlib.sha256(config.encode()).hexdigest() + ".toml", config)


def foundation_files(source, module=None):
    modules = (module,) if module else FOUNDATIONS
    paths = [path for name in modules for path in [*source.glob(name + ".*"), *(source / name).rglob("*")]]
    return sorted(path for path in paths if path.is_file() and path.name.endswith(PARTS))


def syntax_files(view):
    return sorted(path for path in (view / HOSTED_SYNTAX).rglob("*") if path.is_file() and path.name.endswith(PARTS))


def syntax_members(foundation):
    """Archive members that the projector adds to a closure with OmegaInit.Tactics."""
    if "OmegaInit/Tactics.olean" not in foundation:
        return set()
    source = (SRC / HOSTED_SYNTAX / "AutoParam.lean").read_text()
    names = re.search(r"\bhostedModules := #\[([^\]]*)\]", source)[1].split(",")
    return {name.strip().lstrip("`").replace(".", "/") + part for name in names for part in PARTS if part != ".ilean"}


def link_other_roots(source, target):
    if source.is_dir():
        for path in source.iterdir():
            if path.name.split(".")[0] not in FOUNDATIONS:
                link_missing(path, target / path.name)


def link_missing(source, target):
    # The projector may already have written part of this root, so merge below a real directory.
    if source.is_dir() and target.is_dir() and not target.is_symlink():
        for path in source.iterdir():
            link_missing(path, target / path.name)
        return
    try:
        target.symlink_to(os.path.relpath(source, target.parent))
    except FileExistsError:
        pass


def make_view(source, target, files, *, snapshot=False):
    target.mkdir(parents=True, exist_ok=True)
    owners = [".".join(path.relative_to(source).with_suffix("").parts) for path in files if path.suffix == ".olean"]
    if owners:
        subprocess.run(["lake", "build", "+OmegaChecks.InitPort.HostedProjection"],
                       cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
        subprocess.run(["lake", "env", "lean", "--run", GENERATOR, source, target, *owners], cwd=ROOT, check=True)
    # Lean resolves a whole module prefix in one directory. The projector writes
    # the changed owners. Keep all other parts of that same foundation available.
    for path in files:
        dest = target / path.relative_to(source)
        if not dest.exists():
            dest.parent.mkdir(parents=True, exist_ok=True)
            if snapshot:
                shutil.copyfile(path, dest)
            else:
                dest.symlink_to(os.path.relpath(path, dest.parent))


def fingerprint(source, files):
    digest = hashlib.sha256(GENERATOR.read_bytes())
    digest.update((ROOT / "lean-toolchain").read_bytes())
    checks = GENERATOR.parents[1]
    for tool in (checks / "InitPort/HostedProjection.lean", checks / "InitPort/HostedBitwise.lean",
                 *sorted((checks / "InitCompiler").glob("*.lean")), checks / "Interface.lean",
                 checks / "Interface/Equations.lean"):
        digest.update(tool.read_bytes())
    for path in files:
        digest.update(os.fsencode(path.relative_to(source)) + b"\0")
        with path.open("rb") as stream:
            digest.update(hashlib.file_digest(stream, "sha256").digest())
    return digest.hexdigest()


def cached_view(source):
    cache = ROOT / ".lake/omega-hosted"
    cache.mkdir(parents=True, exist_ok=True)
    while True:
        files = foundation_files(source)
        key = fingerprint(source, files)
        target = cache / key
        if target.is_dir():
            break
        with tempfile.TemporaryDirectory(dir=cache) as temporary:
            view = Path(temporary)
            make_view(source, view, files, snapshot=True)
            if fingerprint(source, foundation_files(source)) != key:
                continue
            try:
                view.rename(target)
            except OSError:
                if not target.is_dir():
                    raise
            break
    link_other_roots(source, target)
    return target


def root(name):
    return name.split(".", 1)[0]


def output(*args, cwd=None, **kwargs):
    return subprocess.check_output(args, cwd=ROOT if cwd is None else cwd, text=True, **kwargs)


def import_graph(lean, pathspecs=None, *, official_basis=False, strict_only=False):
    if pathspecs is None:
        pathspecs = FOUNDATION_SOURCES if official_basis else STRICT_SOURCES
        if not (official_basis or strict_only):
            pathspecs += LIBRARY_SOURCES
    return source_graph(lean, pathspecs)


def source_graph(lean, pathspecs):
    files = output("git", "ls-files", "-co", "--exclude-standard", "-z", "--", *pathspecs).split("\0")
    sources = {}
    for file in files:
        if file and (ROOT / file).is_file():
            path = file.removeprefix("checks/mathlib/").removeprefix("src/").removeprefix("strict/")
            name = path.removesuffix(".lean").replace("/", ".")
            sources[name] = ROOT / file
    return sources, parse_import_graph(lean, sources, cwd=ROOT)


def parse_import_graph(lean, sources, *, cwd):
    """Read Lean imports for a caller-supplied mapping of module names to source files."""
    names = sorted(sources)
    if not names:
        return {}
    result = json.loads(output(lean, "--deps-json", "--stdin", cwd=cwd,
                               input="".join(str(sources[name]) + "\n" for name in names)))
    graph = {}
    for name, row in zip(names, result["imports"], strict=True):
        if row["errors"]:
            raise RuntimeError(f"{name}: {row['errors']}")
        entries = row["result"]["imports"]
        graph[name] = {entry["module"] for entry in entries}
    return graph


def consumers(graph):
    touched = {}
    for name in TopologicalSorter(graph).static_order():
        deps = graph.get(name, ())
        touched[name] = root(name) in {"OmegaInit", "OmegaMathlib", "OmegaMath"} or name == "OmegaBuild.Commands" or any(touched[dep] for dep in deps)
    # Correspondence proofs import both bases deliberately. The Portable modules are clients.
    return sorted(n for n in graph if touched[n] and root(n) not in BASIS | {"OmegaBuild"}
                  and (root(n) != "OmegaChecks" or n.startswith("OmegaChecks.Portable.")))


def closure(graph, roots):
    pending = list(roots)
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(dep for dep in graph[name] if dep in graph)
    return list(TopologicalSorter({n: sorted(graph[n] & seen) for n in sorted(seen)}).static_order())


def backend_plan(official_path, names, environment=None, *, prepared=False, lake=None, cwd=None):
    """Read backend restrictions from the exact official artifacts about to be consumed."""
    cwd = Path(cwd).resolve() if cwd is not None else ROOT
    if not names:
        return {"mathlibOnly": {}, "declarations": []}
    if prepared:
        # Run main from the selector module restored with these official artifacts.
        env = {**(os.environ if environment is None else environment), "LEAN_PATH": official_path}
        raw = output("lean", "--stdin", "--run", "OmegaBackendPlan.lean", official_path, *names,
                     input="import OmegaBuild.Plan\n", cwd=cwd, env=env)
    else:
        local = cwd in {ROOT, MATHLIB}
        target = "omegaBackendPlan" if local else "@omegamath/omegaBackendPlan"
        command = (["lake"] if cwd != MATHLIB else MATHLIB_LAKE) if lake is None else lake
        subprocess.run([*command, "build", target], cwd=cwd, env=environment, check=True)
        build = MATHLIB_BUILD if cwd == MATHLIB else ROOT / ".lake/build"
        raw = output(build / "bin/omegaBackendPlan", official_path, *names, cwd=cwd, env=environment)
    plan = json.loads(raw)
    for name, chain in plan["mathlibOnly"].items():
        if name not in names or not chain or chain[0] != name:
            raise RuntimeError(f"invalid backend restriction for {name}: {chain}")
        if root(name) in BASIS:
            raise RuntimeError(f"strict foundation cannot opt out of verification: {name}")
        print(f"Strict build skipped: {' -> '.join(chain)} (compile_only_with_mathlib)", flush=True)
    return plan


def namespace_exports(lean, strict, basis, official_path):
    helper = SRC / "OmegaChecks/Portable/Exports.lean"
    environment = clean_environment()
    subprocess.run([*MATHLIB_LAKE, "build", "+OmegaChecks.Portable.Exports"], cwd=ROOT, env=environment, check=True)
    surface = json.loads(output(*MATHLIB_LAKE, "env", lean, "--run", helper, strict, official_path, *basis, env=environment))
    exports = defaultdict(lambda: defaultdict(list))
    for module, namespace, official, leaf in surface["names"]:
        exports[module][namespace, official].append(leaf)
    seals = defaultdict(list)
    for module, official in surface["seals"]:
        seals[module].append(official)
    return dict(surface["imports"]), exports, seals


def official_module(name):
    if name == "OmegaMathlib":
        # The subset umbrella gathers its admitted ports through the strict import graph.
        return None
    return name.replace("OmegaMathlib", "Mathlib", 1) if root(name) == "OmegaMathlib" else name[5:]


def alias_sections(exports):
    lines = []
    for (namespace, original), leaves in sorted(exports.items()):
        lines.extend([f"namespace {namespace}", f"export {original} ({' '.join(sorted(leaves))})",
                      f"end {namespace}"])
    return lines


def official_basis_source(module, deps, exports, seals):
    upstream = official_module(module)
    imports = {(name, meta) for name, meta in deps}
    if upstream:
        imports.add((upstream, False))
    lines = ["module", *(f"public {'meta ' if meta else ''}import {n}" for n, meta in sorted(imports)), "",
             "/-! Namespace aliases to the pinned public interface. -/", "public section",
             *alias_sections(exports)]
    if seals:
        lines.extend(["", "set_option allowUnsafeReducibility true in",
                      "attribute [irreducible] " + " ".join("_root_." + name for name in sorted(seals))])
    return "\n".join(lines) + "\n"


def derived_facades(lean, strict, basis, official_path):
    imports, exports, seals = namespace_exports(lean, str(strict), basis, official_path)
    normal = {name: official_basis_source(name, imports[name], exports[name], []).encode() for name in basis}
    common = {name: official_basis_source(name, imports[name], exports[name], seals[name]).encode() for name in basis}
    return normal, common


def host_modules(graph, requested, *, require_omega=False):
    """Find consumers of official imports, optionally requiring an Omega foundation as well."""
    with_omega = set()
    with_host = set()
    for name in closure(graph, requested):
        deps = graph[name]
        if root(name) == "OmegaInit" or deps & with_omega:
            with_omega.add(name)
        if deps & with_host or any(dep not in graph for dep in deps):
            with_host.add(name)
    selected = with_host & with_omega if require_omega else with_host
    return {name for name in selected if root(name) not in {"OmegaInit", "OmegaMathlib", "OmegaMath"}}


def stage_artifacts(lake, libraries, sources, stage, packages, lean, environment, *, cwd, snapshots=None):
    """Stage the exact Lean import artifacts selected by the caller's Lake workspace."""
    cwd = Path(cwd).resolve()
    stage_path = cwd / stage
    libraries = {name: (cwd / path).resolve() for name, path in libraries.items()}
    packages = {(cwd / path).resolve() for path in packages}
    library_paths = set(libraries.values())
    paths = [(cwd / path).resolve() for path in
             output(*lake, "env", "printenv", "LEAN_PATH", cwd=cwd, env=environment).strip().split(os.pathsep)]
    syslib = (cwd / output(lean, "--print-libdir", cwd=cwd, env=environment).strip()).resolve()
    if len(set(paths)) != len(paths) or set(paths) != {*packages, *library_paths, syslib}:
        raise RuntimeError(f"unexpected Lake import path: {paths}")

    # Querying the facets builds the selected modules through the normal Lake graph.
    # Lake supplies both the actual source owner and the resulting olean in request order.
    targets = [f"+{name}:{facet}" for name in sources for facet in ("lean", "olean")]
    queried = output(*lake, "query", *targets, cwd=cwd, env=environment).splitlines() if targets else []
    resolved = [(cwd / path).resolve() for path in queried]
    expected_paths = []
    hashes = {}
    for name, source in sources.items():
        base = Path(*name.split("."))
        lib = libraries.get(root(name), libraries[""])
        source = cwd / source
        artifact = lib / base.with_suffix(".olean")
        if snapshots is not None and (source.resolve() != source or artifact.resolve() != artifact):
            raise RuntimeError(f"unexpected linked source or artifact for {name}")
        expected_paths.extend([source.resolve(), artifact.resolve()])
        if any((directory / base.with_suffix(".olean")).exists() for directory in paths if directory != lib):
            raise RuntimeError(f"dependency shadows project module {name}")
        trace = json.loads((lib / base.with_suffix(".trace")).read_text())["outputs"]
        parts = [*trace["o"], *(trace[key] for key in ("rs", "r") if key in trace)]
        for part in parts:
            digest, suffix = part.split(".", 1)
            if suffix not in {"olean", "olean.server", "olean.private", "ir", "ir.sig"}:
                raise ValueError(f"unexpected import artifact {part} for {name}")
            relative = base.with_suffix("." + suffix)
            staged = stage_path / relative
            staged.parent.mkdir(parents=True, exist_ok=True)
            compiled_part = lib / relative
            if snapshots is not None and compiled_part.resolve() != compiled_part:
                raise RuntimeError(f"unexpected linked compiler artifact: {compiled_part}")
            shutil.copyfile(compiled_part, staged)
            hashes[staged] = digest
        if stage_path / base.with_suffix(".olean") not in hashes:
            raise RuntimeError(f"no olean in Lake output trace for {name}")
    if resolved != expected_paths:
        raise RuntimeError("Lake selected an unexpected source file or artifact for the requested modules")
    # Audit and publish these exact immutable bytes, even if another Lake build follows.
    if snapshots is not None:
        snapshots[stage] = artifact_snapshot(stage_path)
    actual = output(lean, "--run", SRC / "OmegaChecks/Portable/ArtifactHashes.lean",
                    input="\n".join(map(str, hashes)), cwd=cwd, env=environment).splitlines()
    for (file, expected), observed in zip(hashes.items(), actual, strict=True):
        if expected != observed:
            raise RuntimeError(f"artifact differs from its Lake trace: {file}")
    if snapshots is not None and artifact_snapshot(stage_path) != snapshots[stage]:
        raise RuntimeError(f"staged compiler artifacts changed during trace verification: {stage}")
    return os.pathsep.join(map(str, [stage_path, *(path for path in paths if path not in library_paths)]))


def publish(tree, destination):
    # Switch complete artifact sets atomically. Existing Lean processes may retain
    # their resolved generation. Identical builds reuse the same generation.
    destination = destination.absolute()
    store = destination.with_name(f".{destination.name}.generations")
    store.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256()
    for file in sorted(tree.rglob("*")):
        if not file.is_file():
            continue
        if file.suffix == ".lean":
            file.unlink()
            continue
        digest.update(str(file.relative_to(tree)).encode() + b"\0")
        with file.open("rb") as artifact:
            digest.update(hashlib.file_digest(artifact, "sha256").digest())
    generation = store / digest.hexdigest()
    with (store / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if destination.is_symlink():
            if destination.readlink().parent != Path(store.name):
                raise ValueError(f"output belongs to another build: {destination}")
        elif destination.exists():
            destination.rmdir()  # Only a new, empty, or previously managed output is safe.
        if not generation.exists():
            tree.rename(generation)
        with tempfile.TemporaryDirectory(dir=store) as temp:
            link = Path(temp) / "current"
            link.symlink_to(generation.relative_to(destination.parent), target_is_directory=True)
            link.replace(destination)
    print(f"Lean artifacts: {destination}", flush=True)


def source_fingerprint(path):
    with path.open("rb") as file:
        digest = hashlib.file_digest(file, "sha256").digest()
        stat = os.fstat(file.fileno())
    return digest, stat.st_ino, stat.st_ctime_ns


def artifact_snapshot(directory):
    return {path: source_fingerprint(path) for path in directory.rglob("*") if path.is_file()}


def verify_artifact_snapshots(snapshots):
    for tree, expected in snapshots.items():
        if artifact_snapshot(tree) != expected:
            raise RuntimeError(f"staged artifacts changed during the backend check: {tree}")


def atomic_json(path, value):
    with tempfile.TemporaryDirectory(dir=path.parent) as temp:
        file = Path(temp) / path.name
        file.write_text(json.dumps(value, separators=(",", ":")) + "\n")
        file.replace(path)


def clean_environment():
    excluded = {"LEAN_PATH", "LEAN_SRC_PATH", "OMEGA_OFFICIAL_AXIOM_REPORT", "OMEGA_CACHE_CONSUMER_MODE"}
    return {key: value for key, value in os.environ.items()
            if key not in excluded and not key.startswith("OMEGA_FROZEN_")}
