"""Materialize one verified compiler unit for the downstream Omega DAG."""
from collections import defaultdict
from itertools import groupby
from functools import cache
import hashlib
import json
import os
import re
import tarfile
import tomllib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from host_lake import (ROOT, UPSTREAM, bind_compiler_cache, hosted_package_config, lake_layout,
                       stage_foundations, unit_profile, upstream_portable)
import portable

bind_compiler_cache()
from lean_artifact_inventory import Module, PROJECT_BUILD, lean_artifact_paths
from lean_module_shards import ARTIFACT_HASH_READER, checked_shard_files, pack_shard, restore_shard
from lean_module_dag import receipt_cache_id, unit_key


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def put_json(path, document):
    path.write_text(json.dumps(document, sort_keys=True, separators=(",", ":")) + "\n")


def cache_transfer(operation, digest, file):
    env = os.environ
    address = f"omega-run-{env['GITHUB_RUN_ID']}-{env['GITHUB_SHA']}-{digest}"
    subprocess.run(["node", ROOT / ".github/actions/lean-cache-shards/run.mjs", "module-" + operation,
                    address, digest, file.resolve()], cwd=ROOT, check=True)


class Store:
    """Use a shared local spool when supplied, or the native Actions cache between runners."""

    def __init__(self, directory, remote):
        self.directory = Path(directory)
        self.directory.mkdir(parents=True, exist_ok=True)
        self.remote = remote
        self.loaded = {}

    def publish(self, file):
        digest = sha256(file)
        cached = self.directory / digest
        if not cached.exists():
            # Atomic rename also works if a worker's temp and spool use different volumes.
            with tempfile.NamedTemporaryFile(dir=self.directory, delete=False) as out, file.open("rb") as source:
                shutil.copyfileobj(source, out)
            os.replace(out.name, cached)
        return digest, file.stat().st_size

    def publish_batch(self, results):
        if not self.remote or not results:
            return
        # One SDK request per assignment. Every unit still carries its own immutable checksum.
        with tempfile.TemporaryDirectory(dir=self.directory) as temp:
            bundle = Path(temp) / "units"
            offsets = {}
            with bundle.open("wb") as output:
                for row in results.values():
                    digest = row["sha256"]
                    if digest not in offsets:
                        offsets[digest] = output.tell()
                        with self.get(row).open("rb") as source:
                            shutil.copyfileobj(source, output)
            digest, size = sha256(bundle), bundle.stat().st_size
            cache_transfer("put", digest, bundle)
            for row in results.values():
                row["bundle"] = {"sha256": digest, "bytes": size, "offset": offsets[row["sha256"]]}

    def get(self, receipt):
        digest, size = receipt["sha256"], receipt["bytes"]
        if (not isinstance(digest, str) or len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest)
                or type(size) is not int or size <= 0):
            raise ValueError("invalid Omega compiler output address")
        file = self.directory / digest
        if not file.exists() and "bundle" in receipt:
            container = receipt["bundle"]
            offset = container["offset"]
            if type(offset) is not int or offset < 0 or offset + size > container["bytes"] or "bundle" in container:
                raise ValueError("invalid Omega unit bundle extent")
            bundle = self.get(container)
            with tempfile.NamedTemporaryFile(dir=self.directory, delete=False) as output, bundle.open("rb") as source:
                source.seek(offset)
                remaining = size
                while remaining:
                    block = source.read(min(remaining, 1024 * 1024))
                    if not block:
                        raise ValueError("truncated Omega unit bundle")
                    output.write(block)
                    remaining -= len(block)
            extracted = Path(output.name)
            if sha256(extracted) != digest:
                extracted.unlink()
                raise ValueError("Omega unit bundle member differs from its receipt")
            extracted.replace(file)
        if not file.exists() and self.remote:
            with tempfile.TemporaryDirectory(dir=self.directory) as temp:
                candidate = Path(temp) / "download"
                cache_transfer("get", digest, candidate)
                if candidate.stat().st_size != size or sha256(candidate) != digest:
                    raise ValueError("Omega compiler download differs from its receipt")
                candidate.replace(file)
        info = file.stat() if file.is_file() else None
        stamp = (info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns) if info else None
        if (not info or info.st_size != size or
                (self.loaded.get(digest) != stamp and sha256(file) != digest)):
            raise ValueError("missing or damaged Omega compiler output: " + digest)
        self.loaded[digest] = stamp
        return file


@cache
def unit_layout(backend, with_reg, hosted):
    return lake_layout(backend in {"strict", "hosted"}, with_reg, reference=backend == "reference", hosted=hosted,
                       hosted_build=ROOT / PROJECT_BUILD / "omega-hosted" if hosted else None)


class Compiler:
    """Normalize the actual Lake library and IR paths to the pinned shard codec's layout."""

    def __init__(self, unit, hosted=None):
        self.name, self.backend = unit["module"], unit["backend"]
        namespace = self.name.split(".", 1)[0]
        with_reg = namespace in {"Reg", "LeanInformationAuditInterface"}
        self.lake, self.libraries = unit_layout(self.backend, with_reg, hosted)
        self.library = self.libraries.get(namespace, self.libraries[""])
        if hosted and self.library == hosted[0]:
            # The package writes oleans into the projection, and C into its own build directory.
            descriptor = tomllib.loads(hosted_package_config(hosted).read_text())
            self.ir = UPSTREAM / descriptor["buildDir"] / descriptor.get("irDir", "ir")
        else:
            self.ir = self.library.parent.parent / "ir"
        self.module = Module("trureturing", Path(*self.name.split(".")).with_suffix(".lean"), Path("."))
        self.facet = unit.get("facet", "olean")
        self.source = ROOT / unit["source"]
        self.modules = {self.name: self.module}

    def facets(self):
        for relative in lean_artifact_paths(self.name, self.module):
            if relative.parts[:2] == ("lib", "lean"):
                yield relative, self.library.joinpath(*relative.parts[2:])
            else:
                yield relative, self.ir.joinpath(*relative.parts[1:])

    @staticmethod
    def build(compilers, temp, environment, budget=()):
        lake = [*budget, *compilers[0].lake]
        for compiler in compilers:
            if compiler.facet == "shared":
                value = subprocess.check_output([*lake, "query", compiler.name + ":shared"], cwd=ROOT, env=environment,
                                                text=True).strip()
                compiler.native = (ROOT / value).resolve()
            elif compiler.facet != "olean":
                raise ValueError("unknown compiled Omega unit facet: " + compiler.facet)
        targets = ["+" + c.name + ":" + facet for c in compilers for facet in ("lean", "olean")]
        threads = environment.get("OMEGA_PRODUCT_LAKE_THREADS")
        if len(compilers) > 1 and compilers[0].backend == "product" and threads in {"2", "4"}:
            environment = {**environment, "LEAN_NUM_THREADS": threads}
        queried = subprocess.check_output([*lake, "query", *targets], cwd=ROOT, text=True, env=environment).splitlines()
        expected = []
        for compiler in compilers:
            olean = compiler.library / Path(*compiler.name.split(".")).with_suffix(".olean")
            expected.extend((compiler.source.resolve(), olean.resolve()))
        if [(ROOT / p).resolve() for p in queried] != expected:
            raise ValueError("Lake selected a different source or artifact for the requested Omega compiler units")
        build = temp / PROJECT_BUILD
        for compiler in compilers:
            for relative, path in compiler.facets():
                if path.is_file():
                    target = build / relative
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(path, target)
        shutil.copyfile(ROOT / "lean-toolchain", temp / "lean-toolchain")
        checked_shard_files(temp, {c.name: c.module for c in compilers}, "compiler", verify_compilers=True)

    def stage_imports(self, build, tree):
        for relative, _ in self.facets():
            if (relative.parts[:2] == ("lib", "lean")
                    and relative.name.endswith((".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"))
                    and (build / relative).is_file()):
                staged = tree.joinpath(*relative.parts[2:])
                staged.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(build / relative, staged)

    def native_paths(self, build, library):
        # The native library's own Lake trace is the authority on which object files were linked.
        trace = json.loads((build / (library + ".trace")).read_bytes())
        objects = dict(trace["inputs"])["linkObjs"]
        if not isinstance(objects, list) or not objects:
            raise ValueError("missing recorded native link inputs")
        files = [library]
        for raw, recorded in objects:
            parts = Path(raw).parts
            if "ir" not in parts:
                raise ValueError("native link input outside the compiled IR tree")
            index = len(parts) - 1 - parts[::-1].index("ir")
            path = Path(*parts[index:]).as_posix()
            if not re.fullmatch(r"ir/(?:[\w']+/)*[\w']+\.c\.o(?:\.export)?", path):
                raise ValueError("invalid native compiler input: " + path)
            if (build / (path + ".hash")).read_text() != recorded:
                raise ValueError("linked native object differs from its shared-library input: " + path)
            files.append(path)
        if len(files) != len(set(files)):
            raise ValueError("duplicate native compiler input")
        return files

    def verify_native(self, build, files):
        traces, paths, expected = [], [], []
        for name in files:
            file = build / name
            trace = Path(str(file) + ".trace")
            descriptor = json.loads(trace.read_bytes())["outputs"]
            sidecar = Path(str(file) + ".hash").read_text()
            suffix = "o" if name.endswith((".o.export", ".o")) else file.suffix[1:]
            if not re.fullmatch(r"[0-9a-f]{16}", sidecar) or descriptor != sidecar + "." + suffix:
                raise ValueError("native Omega output differs from Lake trace: " + name)
            paths.append(str(file))
            traces.append(str(trace))
            expected.append(sidecar)
        request = {"files": paths, "traces": traces, "localTraces": []}
        actual = subprocess.check_output(["lean", "--run", ARTIFACT_HASH_READER], cwd=ROOT, text=True,
                                         input=json.dumps(request)).splitlines()
        if actual != expected:
            raise ValueError("native compiler bytes differ from Lake traces")

    def pack(self, directory, file, cache_id):
        shard = directory / "compiler.tar.gz" if self.facet == "shared" else file
        pack_shard(directory, self.modules, [self.name], shard, cache_id, kind="compiler")
        if self.facet != "shared":
            return
        build = self.ir.parent
        library = self.native.relative_to(build).as_posix()
        files = self.native_paths(build, library)
        self.verify_native(build, files)
        with tarfile.open(file, "w") as bundle:
            sources = {"compiler.tar.gz": shard}
            for path in files:
                for suffix in ("", ".hash", ".trace"):
                    sources[path + suffix] = build / (path + suffix)
            for name, path in sources.items():
                member = tarfile.TarInfo(name)
                member.size = path.stat().st_size
                with path.open("rb") as contents:
                    bundle.addfile(member, contents)

    def unpack_native(self, archive, temp):
        stage = temp / "native"
        stage.mkdir()
        with tarfile.open(archive, "r|") as bundle:
            names = set()
            for part in bundle:
                name = part.name
                if (name in names or not part.isfile() or
                        not re.fullmatch(r"compiler\.tar\.gz|(?:lib/[\w.-]+\.(?:dylib|dll|so)|"
                                         r"ir/(?:[\w']+/)*[\w']+\.c\.o(?:\.export)?)(?:\.hash|\.trace)?", name)):
                    raise ValueError("unexpected native Omega compiler archive member: " + name)
                names.add(name)
                target = stage / name
                target.parent.mkdir(parents=True, exist_ok=True)
                with bundle.extractfile(part) as stream, target.open("xb") as out:
                    shutil.copyfileobj(stream, out)
        libraries = [name for name in names if name.startswith("lib/") and name.endswith((".dylib",".dll",".so"))]
        package = tomllib.loads((UPSTREAM / "lakefile.toml").read_text())["name"]
        stem = package + "_" + self.name.replace(".", "_")
        library = ("lib/" + stem + ".dll" if sys.platform == "win32" else
                   "lib/lib" + stem + (".dylib" if sys.platform == "darwin" else ".so"))
        if libraries != [library]:
            raise ValueError("expected the unique Omega shared library")
        files = self.native_paths(stage, libraries[0])
        expected = {name + suffix for name in files for suffix in ("", ".hash", ".trace")}
        if names != expected | {"compiler.tar.gz"}:
            raise ValueError("native Omega archive differs from recorded link inputs")
        self.verify_native(stage, files)
        for name in sorted(expected):
            live = self.ir.parent / name
            live.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(stage / name, live)
        return stage / "compiler.tar.gz"

    def install(self, receipt, archive, tree, temp):
        # Restore into an empty codec directory so warm local output never overrides a received receipt.
        build = temp / PROJECT_BUILD
        if self.facet == "shared":
            archive = self.unpack_native(archive, temp)
            receipt = {**receipt, "sha256": sha256(archive), "bytes": archive.stat().st_size}
        with archive.open("rb") as stream:
            header = stream.read(75)
        if header[:4] != b"\x1f\x8b\x08\x08" or header[10:] != receipt["cache_id"].encode() + b"\0":
            raise ValueError("compiler archive differs from its direct prerequisite receipts")
        hits = restore_shard(archive, {**receipt, "artifact_kind": "compiler"}, [self.name], self.modules,
                             build, root=ROOT, kind="compiler")
        if hits != {self.name}:
            raise ValueError("unable to restore the pinned compiler unit " + self.name)
        for relative, live in self.facets():
            source = build / relative
            if source.is_file():
                live.parent.mkdir(parents=True, exist_ok=True)
                if not live.is_file() or sha256(live) != sha256(source):
                    with tempfile.NamedTemporaryFile(dir=live.parent, delete=False) as out, source.open("rb") as stream:
                        shutil.copyfileobj(stream, out)
                    os.replace(out.name, live)
            elif live.exists():
                # Replace the complete owned facet if a prior warm build used a different output layout.
                live.unlink()
        if tree is not None:
            self.stage_imports(build, tree)

def projection_files(tree):
    return upstream_portable().foundation_files(tree)


def pack_projection(view, archive):
    with tarfile.open(archive, "w") as bundle:
        for path in projection_files(view):
            part = tarfile.TarInfo(path.relative_to(view).as_posix())
            part.size = path.stat().st_size
            with path.open("rb") as stream:
                bundle.addfile(part, stream)


def install_projection(tree, view, archive):
    import tarfile
    files = projection_files(tree)
    expected = {path.relative_to(tree).as_posix() for path in files}
    with tarfile.open(archive, "r|") as bundle:
        for part in bundle:
            if part.name not in expected or not part.isfile():
                raise ValueError("unexpected hosted projection member: " + part.name)
            expected.remove(part.name)
            destination = view / part.name
            destination.parent.mkdir(parents=True, exist_ok=True)
            with bundle.extractfile(part) as source, destination.open("xb") as output:
                shutil.copyfileobj(source, output)
    if expected:
        raise ValueError("incomplete hosted foundation projection")
    return upstream_portable().fingerprint(tree, files)


def reuse_local_audit_records(cache_directory):
    produced = cache_directory / "produced"
    if not produced.is_dir():
        return
    restored = cache_directory / "restored"
    restored.mkdir(exist_ok=True)
    for record in produced.iterdir():
        if not re.fullmatch(r"[0-9a-f]{64}\.json", record.name) or record.is_symlink() or not record.is_file():
            continue
        try:
            os.link(record, restored / record.name)
        except FileExistsError:
            pass


def write_audits(units, selections, paths, directory, executable, hosted, environment):
    reports = {}
    comparisons = defaultdict(list)
    for key, unit in units:
        name = unit["module"]
        basis_only = unit.get("basis_only", False)
        clients = [] if basis_only else [name]
        selected = {} if basis_only else selections[name]
        excluded = selected.get("mathlibOnly", {})
        reports[key] = {"backend": "mathlib", "consumerModules": clients,
                        "mathlibOnly": excluded, "declarations": {}}
        if excluded:
            for row in selected["declarations"]:
                if row["module"] == name:
                    reports[key]["declarations"][row["name"], name] = row
        else:
            # Basis-only units have no consumer declarations. Their official
            # report is a union of the declarations from the imported ports.
            basis = None if basis_only else tuple(unit["basis"])
            for backend in unit["comparisons"]:
                comparisons[backend, basis].append((key, unit))
    cache_directory = environment.get("OMEGA_AUDIT_CACHE")
    for (backend, basis), group in comparisons.items():
        clients = {n: key for key, _ in group for n in reports[key]["consumerModules"]}
        owners = {name for _, unit in group for name in unit["owners"]}
        ports = sorted({unit["module"] for _, unit in group}) if basis is None else list(basis)
        basis_receipts = {unit["module"].removeprefix("Omega"): key for key, unit in group} if basis is None else {}
        file = directory / "comparison.json"
        portable.compare_consumers(paths[backend], paths["reference"], sorted(owners), ports,
                                   environment, report=file, executable=executable,
                                   hosted=hosted if backend == "hosted" else None)
        if cache_directory:
            reuse_local_audit_records(Path(cache_directory))
        # The original Lean report contains declarations of explicitly named clients
        # and the shared strict foundation. All clients in this call have that same basis.
        for row in json.loads(file.read_bytes())["declarations"]:
            module = row["module"]
            # Supporting project modules have their own audit receipts. Other rows
            # come from the shared standard basis and belong in each client report.
            if module in owners and module not in clients:
                continue
            if basis is None:
                # Keep the union of the measured rows without writing the same
                # imported declaration into multiple foundation receipts.
                keys = [basis_receipts.get(module, group[0][0])]
            else:
                keys = [clients[module]] if module in clients else [key for key, _ in group]
            for key in keys:
                rows = reports[key]["declarations"]
                if rows.setdefault((row["name"], module), row) != row:
                    raise ValueError("inconsistent official axiom measurement: " + row["name"])
    for key, report in reports.items():
        report["declarations"] = [report["declarations"][k] for k in sorted(report["declarations"])]
        put_json(directory / key, report)


def produce(operation, directory, inputs, environment):
    if operation == "audit":
        write_audits(inputs["units"], inputs["selections"], inputs["paths"], directory,
                     Path(inputs["executable"]), tuple(map(Path, inputs["hosted"])), environment)
    elif operation == "select":
        names = inputs["names"]
        plan = portable.backend_plan(inputs["search"], names, environment)
        excluded = plan["mathlibOnly"]
        selections = {name: {"mathlibOnly": {name: excluded[name]} if name in excluded else {},
                             "declarations": []} for name in names}
        for row in plan["declarations"]:
            name = row["module"]
            if name in selections and name in excluded:
                selections[name]["declarations"].append(row)
        put_json(directory / "selection.json", selections)
    elif operation == "projection":
        tree = Path(inputs["source"])
        upstream_portable().make_view(tree, directory / "projection", projection_files(tree), snapshot=True)
    elif operation == "tool":
        portable.build_audit(environment)
    else:
        raise ValueError("unknown Omega computation: " + operation)


class Worker:
    def __init__(self, plan, receipts, directory, store, *, budgeted=False):
        self.plan, self.receipts = plan, dict(receipts)
        self.units = plan["compiler_dag"]["units"]
        self.directory, self.store = directory, store
        self.installed = set()
        self.views = {name: directory / name for name in ("product", "strict", "reference", "hosted")}
        for tree in self.views.values():
            tree.mkdir()
        self.projection = directory / "projection"
        self.hosted = None
        self.environment = upstream_portable().clean_environment()
        self.budget = []
        if budgeted:
            self.budget = [
                "chrono-ci", "run-budget", self.environment.get("STRATALINT_CI_COMPUTE_BUDGET", ""),
                "21600", "STRATALINT_CI_COMPUTE_ACTIVE", "--",
            ]
        self.external = None
        self.selections = {}
        self.audit_executable = directory / "omegaAudit"

    def search(self, backend):
        if self.external is None:
            paths = portable.output("lake", "env", "printenv", "LEAN_PATH", env=self.environment).strip().split(os.pathsep)
            allowed = portable.dependency_paths() | {Path(portable.output("lean", "--print-libdir").strip()).resolve()}
            self.external = [p for p in paths if (ROOT / p).resolve() in allowed]
        staged = [self.views[backend]]
        if backend == "hosted":
            staged.insert(0, self.projection)
        return os.pathsep.join(map(str, [*staged, *self.external]))

    def validate(self, key):
        unit, row = self.units[key], self.receipts[key]
        if (any(row.get(k) != unit[k] for k in ("key", "asset", "fingerprint", "members", "artifact_kind"))
                or row.get("cache_id") != receipt_cache_id(key, unit, self.receipts)
                or row.get("version") != "omega-consumer-unit-v1"):
            raise ValueError("receipt does not match Omega compilation inputs: " + key)
        if row.get("outcome") not in ({"compile", "skipped"} if unit["kind"] == "compile" else {unit["kind"]}):
            raise ValueError("unexpected Omega unit outcome")
        return row

    def projection_inputs(self, unit, directory):
        modules = [self.units[d]["module"] for d in unit["deps"] if self.receipts[d]["outcome"] == "compile"]
        stage_foundations(self.views["strict"], directory, modules)
        return directory

    def install(self, key):
        if key in self.installed:
            return
        unit = self.units[key]
        # A linked executable already contains its compiled Lean dependencies.
        if unit["kind"] != "tool":
            for dep in unit["deps"]:
                if self.needs_material(unit, dep):
                    self.install(dep)
        row = self.validate(key)
        file = self.store.get(row)
        if row["outcome"] == "compile":
            backend = unit["backend"]
            compiler = Compiler(unit, self.hosted if backend == "hosted" else None)
            with tempfile.TemporaryDirectory(dir=self.directory) as temp:
                compiler.install(row, file, self.views[backend], Path(temp))
        elif row["outcome"] == "skipped":
            # The producer stored the official planner's full measurement for this module.
            name = unit["module"]
            selection = json.loads(file.read_bytes())
            reasons = selection["mathlibOnly"]
            if (set(reasons) != {name} or reasons[name][:1] != [name]
                    or any(decl["module"] != name for decl in selection["declarations"])):
                raise ValueError("invalid backend selection for " + name)
            if self.selections.setdefault(name, selection) != selection:
                raise ValueError("conflicting backend selections for " + name)
        elif row["outcome"] == "tool":
            shutil.copyfile(file, self.audit_executable)
            self.audit_executable.chmod(0o500)
        elif row["outcome"] == "projection":
            with tempfile.TemporaryDirectory(dir=self.directory) as temp:
                basis = install_projection(self.projection_inputs(unit, Path(temp)), self.projection, file)
            # Lake can write sibling witnesses here, while the audit compares the immutable projection.
            live = self.directory / "hosted-lake"
            shutil.copytree(self.projection, live)
            self.hosted = (live, basis)
        self.installed.add(key)

    def select_many(self, names):
        missing = sorted(set(names) - self.selections.keys())
        if missing:
            with tempfile.TemporaryDirectory(dir=self.directory) as temp:
                directory = Path(temp)
                self.compute("select", directory, names=missing, search=self.search("product"))
                self.selections.update(json.loads((directory / "selection.json").read_bytes()))

    def overlay(self, operation, assignment):
        if not os.environ.get("OMEGA_OVERLAY_CACHE"):
            return
        from overlay_cache import use_cache
        groups = {}
        for key in assignment:
            unit = self.units[key]
            if unit["kind"] != "compile" or unit["backend"] not in {"strict", "reference"}:
                continue
            if operation == "publish" and self.receipts[key]["outcome"] != "compile":
                continue
            n = unit["module"]
            profile = unit["backend"], portable.root(n) in {"Reg", "LeanInformationAuditInterface"}
            groups.setdefault(profile, {})[n] = ROOT / unit["source"]
        for (backend, with_reg), sources in groups.items():
            _, libraries = lake_layout(backend == "strict", with_reg, reference=backend == "reference")
            use_cache(operation, backend, libraries, sources)

    def compute(self, operation, directory, **inputs):
        # The allowance owns the producer process and its children. Cache I/O stays with this worker.
        if not self.budget:
            return produce(operation, directory, inputs, self.environment)
        request = directory / "compute-input.json"
        put_json(request, inputs)
        subprocess.run([*self.budget, sys.executable, "-B", __file__, "--produce", operation, request],
                       cwd=ROOT, env=self.environment, check=True)

    def audits(self, keys, directory):
        units = [(key, self.units[key]) for key in keys]
        names = {unit["module"] for _, unit in units}
        selections = {name: self.selections[name] for name in names if name in self.selections}
        backends = {backend for _, unit in units for backend in unit["comparisons"]
                    if not selections.get(unit["module"], {}).get("mathlibOnly") or unit.get("basis_only")}
        paths = {name: self.search(name) for name in backends | {"reference"}} if backends else {}
        self.compute("audit", directory, units=units, selections=selections, paths=paths,
                     executable=str(self.audit_executable), hosted=[str(self.views["strict"]), str(self.projection)])

    def complete(self, key, file, outcome):
        unit = self.units[key]
        digest, size = self.store.publish(file)
        row = {field: unit[field] for field in ("key", "asset", "fingerprint", "members", "artifact_kind")}
        row.update(cache_id=receipt_cache_id(key, unit, self.receipts), version="omega-consumer-unit-v1",
                   sha256=digest, bytes=size, outcome=outcome)
        self.receipts[key] = row
        if outcome not in {"projection", "tool"}:
            self.installed.add(key)
        return row

    def group(self, key):
        return unit_profile(self.units[key])

    def needs_material(self, unit, dep):
        # The selector imports the product tree, including when this same edge also supplies a seed.
        return (dep != unit.get("seed_from")
                or self.units[dep]["backend"] == "product" and unit.get("select_backend", True))

    def seed_compiler(self, unit, compiler):
        donor = unit.get("seed_from")
        if donor is None:
            return False
        source = self.units.get(donor)
        if (donor not in unit["deps"] or not source or source["kind"] != "compile" or unit["kind"] != "compile"
                or source["source"] != unit["source"] or source["module"] != unit["module"]
                or source.get("facet", "olean") != "olean" or unit.get("facet", "olean") != "olean"):
            raise ValueError("invalid Omega compiler seed dependency")
        namespace = unit["module"].partition(".")[0]
        helper = namespace == "OmegaChecks" and (source["backend"], unit["backend"]) == ("strict", "reference")
        host = (namespace in {"D5", "Reg", "LeanInformationAuditInterface"}
                and source["backend"] == "product" and unit["backend"] in {"strict", "reference"})
        if not (helper or host):
            raise ValueError("invalid Omega compiler seed dependency")
        target = compiler.library / Path(*unit["module"].split(".")).with_suffix(".olean")
        if target.is_file():
            return False
        row = self.validate(donor)
        if row["outcome"] != "compile":
            return False
        with tempfile.TemporaryDirectory(dir=self.directory) as temp:
            compiler.install(row, self.store.get(row), None, Path(temp))
        return True

    def execute(self, keys):
        units = [self.units[key] for key in keys]
        assigned = set(keys)
        for key, unit in zip(keys, units):
            if key in self.receipts:
                self.install(key)
            for dep in unit["deps"]:
                if dep not in assigned and self.needs_material(unit, dep):
                    self.install(dep)
        keys = [key for key in keys if key not in self.receipts]
        if not keys:
            return
        kind, backend, _ = self.group(keys[0])
        if kind in {"compile", "audit"}:
            selectable = set()
            for key in keys:
                unit = self.units[key]
                name = unit["module"]
                select = unit.get("select_backend")
                if select is None:
                    select = any(self.units[d]["backend"] == "product" and self.units[d]["module"] == name
                                 for d in unit["deps"])
                if kind == "audit" and not unit.get("basis_only") or select:
                    selectable.add(name)
            self.select_many(selectable)
        with tempfile.TemporaryDirectory(dir=self.directory) as temp:
            directory = Path(temp)
            file = directory / "output"
            compilers = {}
            if kind == "audit":
                self.audits(keys, directory)
            if kind == "compile":
                for key in keys:
                    unit = self.units[key]
                    name = unit["module"]
                    if name not in self.selections.get(name, {}).get("mathlibOnly", {}) or backend == "product":
                        compilers[key] = Compiler(unit, self.hosted if backend == "hosted" else None)
                seeded = sum(self.seed_compiler(self.units[key], compiler) for key, compiler in compilers.items())
                if seeded:
                    print(f"Seeded {seeded} cold {backend} modules from verified receipts for Lake to check",
                          flush=True)
                if compilers:
                    Compiler.build(list(compilers.values()), directory, self.environment, self.budget)
            for key in keys:
                unit = self.units[key]
                outcome = kind
                if kind == "tool":
                    self.compute("tool", directory)
                    file = portable.AUDIT
                elif kind == "projection":
                    raw = self.projection_inputs(unit, directory / "raw")
                    self.compute("projection", directory, source=str(raw))
                    pack_projection(directory / "projection", file)
                elif kind == "audit":
                    file = directory / key
                elif key in compilers:
                    compiler = compilers[key]
                    cache_id = receipt_cache_id(key, unit, self.receipts)
                    # The immutable temporary files were verified against Lake traces as one batch.
                    compiler.pack(directory, file, cache_id)
                    compiler.stage_imports(directory / PROJECT_BUILD, self.views[backend])
                elif kind == "compile":
                    put_json(file, self.selections[unit["module"]])
                    outcome = "skipped"
                else:
                    raise ValueError("unknown Omega unit kind: " + kind)
                self.complete(key, file, outcome)


def assigned(plan_file, assignment_file, receipts_file, result_file, *, budgeted=False):
    plan, assignment, receipts = [json.loads(p.read_bytes()) for p in (plan_file, assignment_file, receipts_file)]
    if (not isinstance(assignment, list) or len(assignment) != len(set(assignment))
            or not set(assignment) <= plan["compiler_dag"]["units"].keys()):
        raise ValueError("invalid Omega DAG assignment")
    result_file.parent.mkdir(parents=True, exist_ok=True)
    if not assignment:
        put_json(result_file, {})
        return
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    hashes = {}
    for key in assignment:
        unit = plan["compiler_dag"]["units"][key]
        path = unit["source"]
        if path not in hashes:
            hashes[path] = sha256(ROOT / path)
        if unit_key(toolchain, {path: hashes[path]}, unit["context"]) != key:
            raise ValueError(f"Omega unit source differs from the plan: {path}")
    base = Path(os.environ.get("RUNNER_TEMP", tempfile.gettempdir()))
    shared = os.environ.get("OMEGA_UNIT_STORE")
    store = Store(shared or base / "omega-unit-blobs", remote=not shared)
    # omegaAudit resolves the pinned checkout by walking up from its executable.
    with tempfile.TemporaryDirectory(prefix="omega-unit-", dir=UPSTREAM / ".lake") as stage:
        worker = Worker(plan, receipts, Path(stage), store, budgeted=budgeted)
        results = {}
        worker.overlay("restore", assignment)
        for _, group in groupby(assignment, worker.group):
            worker.execute(list(group))
        for key in assignment:
            results[key] = worker.receipts[key]
            if worker.units[key]["kind"] == "audit":
                audits = result_file.parent / "audits"
                audits.mkdir(exist_ok=True)
                shutil.copyfile(store.get(results[key]), audits / (key + ".json"))
        if store.remote:
            exports = json.loads(assignment_file.with_name("export-keys.json").read_bytes())
            if len(exports) != len(set(exports)) or not set(exports) <= results.keys():
                raise ValueError("invalid cross-runner Omega unit exports")
            store.publish_batch({key: results[key] for key in exports})
        worker.overlay("publish", assignment)
        put_json(result_file, results)


def main(args):
    if len(args) == 3 and args[0] == "--produce":
        request = Path(args[2])
        produce(args[1], request.parent, json.loads(request.read_bytes()), upstream_portable().clean_environment())
        return
    budgeted = args[:1] == ["--ci"]
    paths = args[1:] if budgeted else args
    if len(paths) != 4:
        sys.exit("usage: unit_worker.py [--ci] PLAN ASSIGNMENT RECEIPTS RESULT")
    assigned(*map(Path, paths), budgeted=budgeted)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except subprocess.CalledProcessError as error:
        print(error, file=sys.stderr)
        sys.exit(error.returncode if error.returncode >= 0 else 128 - error.returncode)
