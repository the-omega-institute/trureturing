"""Lake layouts for the trureturing consumer of the pinned omegamath package."""
from functools import cache
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
UPSTREAM = (ROOT / ".lake/packages/omegamath").resolve()
UPSTREAM_SRC = UPSTREAM / "src"
REFERENCE = UPSTREAM / "checks/mathlib"
BUILD = ".lake/build/omega-strict"
COMMON_SRC = ROOT / ".lake/omega-common-src"
OMEGA_ROOTS = {"OmegaInit", "OmegaMathlib", "OmegaMath", "OmegaChecks", "OmegaBuild"}


@cache
def bind_compiler_cache():
    """Import the compiler cache support from the registered Lean runtime."""
    profile = ROOT / "Meta/lean-cache-ensure/mise.toml"
    binary = "trureturing-compiled-judge-runtime"
    tool = f"http:{binary}"
    executable = subprocess.check_output(
        ["mise", "-q", "-C", profile.parent, "exec", tool, "--",
         "mise", "which", binary, "--tool", tool],
        env={**os.environ, "MISE_CONFIG_FILE": str(profile)}, text=True,
    ).strip()
    support = Path(executable).resolve(strict=True).parent
    sys.path.insert(0, str(support / "tools/scripts/worktree"))


@cache
def interface_layout():
    subprocess.run(["lake", "-d", "Reg", "env", "true"], cwd=ROOT, check=True)
    return json.loads(subprocess.check_output(
        [os.environ.get("TRURETURING_INTERFACE_INVENTORY") or "trureturing-interface-inventory",
         "--omega-layout", str(ROOT)], cwd=ROOT))


def unit_profile(unit):
    """Units sharing one backend and Lake workspace can execute in a single batch."""
    return unit["kind"], unit["backend"], unit["module"].split(".", 1)[0] in {"Reg", "LeanInformationAuditInterface"}


def load_helper(name, filename):
    path = UPSTREAM_SRC / "OmegaChecks" / filename
    if not path.is_file():
        raise RuntimeError(f"missing pinned omegamath helper: {path}; prepare Lake dependencies")
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@cache
def foundation():
    return load_helper("omegamath_strict_lake", "strict_lake.py")


def hosted_foundation():
    return load_helper("omegamath_hosted", "hosted.py")


@cache
def upstream_portable():
    # The package scripts use sibling imports when run as executables.
    siblings = ("strict_lake", "hosted")
    original_modules = {name: sys.modules[name] for name in siblings if name in sys.modules}
    original_path = sys.path
    sys.path = [str(UPSTREAM_SRC / "OmegaChecks"), *original_path]
    try:
        sys.modules["strict_lake"] = foundation()
        sys.modules["hosted"] = hosted_foundation()
        return load_helper("omegamath_portable", "portable.py")
    finally:
        sys.path = original_path
        for name in siblings:
            if name in original_modules:
                sys.modules[name] = original_modules[name]
            else:
                sys.modules.pop(name, None)


def write_config(name, source):
    config = ROOT / ".lake" / name
    config.parent.mkdir(exist_ok=True)
    if not config.exists() or config.read_text() != source:
        with tempfile.NamedTemporaryFile(mode="w", dir=config.parent, delete=False) as file:
            file.write(source)
        os.replace(file.name, config)
    return config


def isolate_config(directory, build_dir, label, basis_key=None, *, source=None):
    if source is None:
        source = (directory / "lakefile.toml").read_text()
    expected = tomllib.loads(source)
    if "buildDir" in expected:
        original = json.dumps(expected["buildDir"])
        source = source.replace(f"buildDir = {original}", f"buildDir = {json.dumps(str(build_dir))}")
    else:
        source = f"buildDir = {json.dumps(str(build_dir))}\n" + source
    expected["buildDir"] = str(build_dir)
    if basis_key is not None:
        # Lake's external foundation imports have no source targets in the host.
        # Include the verified basis in the trace of each host compilation.
        args = ["-Dweak.omegaHostedBasis=" + basis_key, *expected.get("moreLeanArgs", [])]
        if "moreLeanArgs" in expected:
            original = "moreLeanArgs = " + json.dumps(expected["moreLeanArgs"])
            source = source.replace(original, "moreLeanArgs = " + json.dumps(args), 1)
        else:
            source = "moreLeanArgs = " + json.dumps(args) + "\n" + source
        expected["moreLeanArgs"] = args
    if tomllib.loads(source) != expected:
        raise ValueError(f"unable to isolate the Lake build of {directory}")
    return write_config(f"omega-{label}.toml", source)


def package_overlay(build_dir, label, common_dir):
    donor = foundation()
    if label == "reference":
        return donor.reference_config()
    if common_dir is not None:
        return donor.foundation_config(str(common_dir), build_dir, label)
    return donor.isolated_config()


@cache
def hosted_package_config(hosted):
    command, _ = foundation().lake_layout(True, hosted=hosted)
    return Path(command[command.index("-f") + 1])


def lake_layout(strict, with_reg, common_dir=None, *, reference=False, hosted=None, hosted_build=None):
    if common_dir is not None:
        label, build_dir = "common", ".lake/build/omega-common"
    elif strict:
        label, build_dir = "strict", BUILD
    elif reference:
        label, build_dir = "reference", ".lake/build/omega-reference"
    else:
        label, build_dir = None, ".lake/build"
    root_build = hosted_build if hosted_build is not None else ROOT / build_dir
    package_lib = UPSTREAM / ".lake/build/lib/lean"
    configs = {}
    basis_key = None
    if hosted:
        witness_lib, basis_key = hosted
        label = "hosted-" + hashlib.sha256(os.fsencode(witness_lib)).hexdigest()
        configs["omegamath"] = hosted_package_config(hosted)
    if label:
        configs["trureturing"] = isolate_config(ROOT, root_build, label, basis_key)
        if not hosted:
            configs["omegamath"] = package_overlay(build_dir, label, common_dir)
        descriptor = tomllib.loads(configs["omegamath"].read_text())
        package_lib = UPSTREAM / descriptor["buildDir"] / descriptor.get("leanLibDir", "lib/lean")
    libraries = {"": root_build / "lib/lean",
                 **dict.fromkeys(OMEGA_ROOTS, package_lib)}
    workspace = ROOT
    command = ["lake"]
    if with_reg:
        workspace = ROOT / "Reg"
        command.extend(["-d", workspace])
        layout = interface_layout()
        libraries["Reg"] = (workspace / tomllib.loads((workspace / "lakefile.toml").read_text())["buildDir"]
                            / "lib/lean").resolve()
        libraries["LeanInformationAuditInterface"] = (ROOT / layout["library"]).resolve()
        if label:
            for name, namespace, source in (("reg", "Reg", None),
                                            ("leanInspectorInterface", "LeanInformationAuditInterface", layout["lakefile"])):
                build = root_build / name
                configs[name] = isolate_config(workspace, build, f"{label}-{name}", basis_key, source=source)
                libraries[namespace] = build / "lib/lean"
    if label:
        name = "reg" if with_reg else "trureturing"
        command.extend(["-f", configs[name], "--no-cache"])
        manifest = json.loads((workspace / "lake-manifest.json").read_text())
        entries = [{**entry, "configFile": str(configs[entry["name"]])}
                   for entry in manifest["packages"] if entry["name"] in configs]
        if "omegamath" not in {entry["name"] for entry in entries}:
            raise RuntimeError(f"missing pinned omegamath package in {workspace / 'lake-manifest.json'}")
        overrides = write_config(f"omega-{label}-{'reg' if with_reg else 'root'}-packages.json",
                                 json.dumps({"version": manifest["version"], "packages": entries}))
        command.extend(["--packages", overrides])
    return command, libraries


def strict_build(args):
    """Use the official backend plan before compiling selected host targets strictly."""
    import portable

    lake, _ = lake_layout(True, False)
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    package = config["name"]
    libraries = {lib["name"] for lib in config["lean_lib"]}
    executables = {exe["name"]: exe["root"] for exe in config.get("lean_exe", [])}
    selections = {}
    options = []
    remaining = iter(args)
    for arg in remaining:
        if arg.startswith("-"):
            options.append(arg)
            if arg in {"-o", "--package", "-K"}:
                value = next(remaining, None)
                if value is None:
                    return subprocess.call([*lake, "build", *args], cwd=ROOT)
                options.append(value)
        else:
            selections[arg] = set()
    if not selections:
        selections.update((target, set()) for target in config["defaultTargets"])
    for target in list(selections):
        if target in {"@", "@/", package, f"@{package}", f"@{package}/"}:
            del selections[target]
            selections.update((name, set()) for name in config["defaultTargets"])
    sources, graph = portable.import_graph("lean")
    by_path = {source.resolve(): name for name, source in sources.items()}
    for target in selections:
        base = target.partition(":")[0]
        name = base.rsplit("/", 1)[-1]
        if name in libraries:
            result = subprocess.check_output([*lake, "--json", "query", base + ":modules"], cwd=ROOT, text=True)
            selections[target].update(json.loads(result))
        elif name in executables:
            selections[target].add(executables[name])
        else:
            query = subprocess.run([*lake, "query", base + ":lean"], cwd=ROOT, text=True, capture_output=True)
            if query.returncode == 0 and (name := by_path.get((ROOT / query.stdout.strip()).resolve())):
                selections[target].add(name)
    roots = set().union(*selections.values()) & graph.keys()
    reachable = {"OmegaBuild.Commands"}
    candidates = []
    for name in portable.closure(graph, roots):
        if graph[name] & reachable:
            reachable.add(name)
            if portable.root(name) != "OmegaBuild":
                candidates.append(name)
    skipped = {}
    if candidates:
        subprocess.run(["lake", "build", *("+" + name for name in terminal_modules(graph, candidates))],
                       cwd=ROOT, check=True)
        path = portable.output("lake", "env", "printenv", "LEAN_PATH").strip()
        skipped = portable.backend_plan(path, candidates)["mathlibOnly"]
    if not skipped:
        return build_profiles(graph, selections, options, args)
    targets = []
    eligible = set()
    skipped_facets = []
    for target, names in selections.items():
        if names.isdisjoint(skipped):
            targets.append(target)
        else:
            if ":" in target:
                skipped_facets.append(target)
            eligible.update(name for name in portable.closure(graph, names & graph.keys())
                            if name not in skipped and portable.root(name) != "OmegaBuild")
    if skipped_facets:
        result = subprocess.run(["lake", "--no-build", "build", *skipped_facets],
                                cwd=ROOT, capture_output=True, text=True)
        if result.returncode not in (0, 3):
            sys.stderr.write(result.stdout + result.stderr)
            return result.returncode
    targets.extend("+" + name for name in terminal_modules(graph, eligible))
    chosen = {target: selections.get(target, {target.removeprefix("+")}) for target in targets}
    return build_profiles(graph, chosen, options) if chosen else 0


def build_profiles(graph, selections, options, original=None):
    import portable

    requested = set().union(*selections.values()) & graph.keys()
    mixed = foundation().host_modules(graph, requested, require_omega=True) & requested
    lake, libraries = lake_layout(True, False)
    if not mixed:
        args = original if original is not None else [*options, *selections]
        return subprocess.call([*lake, "build", *args], cwd=ROOT)
    ordinary = [target for target, names in selections.items() if names & mixed]
    isolated = [target for target in selections if target not in ordinary]
    foundations = {name for name in portable.closure(graph, mixed)
                   if portable.root(name) in {"OmegaInit", "OmegaMathlib", "OmegaMath"}}
    isolated.extend("+" + name for name in terminal_modules(graph, foundations))
    if isolated:
        result = subprocess.call([*lake, "build", *options, *isolated], cwd=ROOT)
        if result:
            return result
    witness_lake = ordinary_import_layout(libraries, foundations)
    return subprocess.call([*witness_lake, "build", *options, *ordinary], cwd=ROOT)


def stage_foundations(source, destination, modules):
    # The shared Lake build can contain compiled foundations from other targets.
    # Give the projector exactly the strict module closure selected for this witness.
    parts = hosted_foundation().PARTS
    for name in modules:
        stem = Path(*name.split("."))
        if not (source / stem.with_suffix(".olean")).is_file():
            raise FileNotFoundError(f"missing strict artifact for hosted projection: {name}")
        (destination / stem).parent.mkdir(parents=True, exist_ok=True)
        for suffix in parts:
            part = stem.with_suffix(suffix)
            if (source / part).is_file():
                shutil.copyfile(source / part, destination / part)


def ordinary_import_layout(libraries, foundations=None):
    source = libraries["OmegaInit"]
    helper = hosted_foundation()
    if foundations is None:
        view = helper.cached_view(source)
    else:
        with tempfile.TemporaryDirectory() as staged:
            stage_foundations(source, Path(staged), foundations)
            view = helper.cached_view(Path(staged))
        helper.link_other_roots(source, view)
    command, _ = lake_layout(True, False, hosted=(view, view.name))
    return command


def terminal_modules(graph, names):
    imported = {dep for name in names for dep in graph[name]}
    return sorted(set(names) - imported)


if __name__ == "__main__":
    args = sys.argv[1:]
    if "build" in args and not {"-h", "--help"}.intersection(args):
        index = args.index("build")
        if all(option.startswith("-") for option in args[:index]):
            sys.exit(strict_build([*args[:index], *args[index + 1:]]))
    lake, libraries = lake_layout(True, False)
    if "env" in args:
        lake = ordinary_import_layout(libraries)
    sys.exit(subprocess.call([*lake, *args], cwd=ROOT))
