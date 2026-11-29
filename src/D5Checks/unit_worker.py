"""Materialize one verified compiler unit for the downstream Omega DAG."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from host_lake import ROOT, UPSTREAM, lake_layout, upstream_portable
import portable

sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))
from lean_artifact_inventory import Module, PROJECT_BUILD, lean_artifact_paths
from lean_module_shards import pack_shard, restore_shard
from lean_module_dag import receipt_cache_id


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

    def publish(self, file):
        digest = sha256(file)
        if self.remote:
            cache_transfer("put", digest, file)
        cached = self.directory / digest
        if not cached.exists():
            # Atomic rename also works if a worker's temp and spool use different volumes.
            with tempfile.NamedTemporaryFile(dir=self.directory, delete=False) as out, file.open("rb") as source:
                shutil.copyfileobj(source, out)
            os.replace(out.name, cached)
        return digest, file.stat().st_size

    def get(self, receipt):
        digest, size = receipt["sha256"], receipt["bytes"]
        if (not isinstance(digest, str) or len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest)
                or type(size) is not int or size <= 0):
            raise ValueError("invalid Omega compiler output address")
        file = self.directory / digest
        if not file.exists() and self.remote:
            with tempfile.TemporaryDirectory(dir=self.directory) as temp:
                candidate = Path(temp) / "download"
                cache_transfer("get", digest, candidate)
                if candidate.stat().st_size != size or sha256(candidate) != digest:
                    raise ValueError("Omega compiler download differs from its receipt")
                candidate.replace(file)
        if not file.is_file() or file.stat().st_size != size or sha256(file) != digest:
            raise ValueError("missing or damaged Omega compiler output: " + digest)
        return file


class Compiler:
    """Normalize the actual Lake library and IR paths to the pinned shard codec's layout."""

    def __init__(self, unit, hosted=None):
        self.name, self.backend = unit["module"], unit["backend"]
        namespace = self.name.split(".", 1)[0]
        with_reg = namespace in {"Reg", "LeanInformationAuditInterface"}
        self.lake, self.libraries = lake_layout(self.backend in {"strict", "hosted"}, with_reg,
                                                reference=self.backend == "reference", hosted=hosted,
                                                hosted_build=ROOT / PROJECT_BUILD / "omega-hosted" if hosted else None)
        self.library = self.libraries.get(namespace, self.libraries[""])
        # Hosted Omega witnesses emit oleans into a copy of the projection and IR under the strict build.
        self.ir = (UPSTREAM / ".lake/build/omega-strict/ir"
                   if hosted and self.library == hosted[0] else self.library.parent.parent / "ir")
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

    def build(self, fingerprint, archive, temp):
        if self.facet != "olean":
            subprocess.run([*self.lake, "build", "+" + self.name + ":" + self.facet], cwd=ROOT, check=True)
        queried = subprocess.check_output([*self.lake, "query", "+" + self.name + ":lean", "+" + self.name + ":olean"],
                                          cwd=ROOT, text=True, env=upstream_portable().clean_environment()).splitlines()
        olean = self.library / Path(*self.name.split(".")).with_suffix(".olean")
        if [(ROOT / p).resolve() for p in queried] != [self.source.resolve(), olean.resolve()]:
            raise ValueError(f"Lake selected a different source or artifact for {self.backend}/{self.name}")
        build = temp / PROJECT_BUILD
        for relative, path in self.facets():
            if path.is_file():
                target = build / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, target)
        # The codec invokes the Lean hash verifier from its package root.
        shutil.copyfile(ROOT / "lean-toolchain", temp / "lean-toolchain")
        return pack_shard(temp, self.modules, [self.name], archive, fingerprint,
                          kind="compiler", verify_compilers=True)

    def stage_imports(self, build, tree):
        for relative, _ in self.facets():
            if (relative.parts[:2] == ("lib", "lean")
                    and relative.name.endswith((".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"))
                    and (build / relative).is_file()):
                staged = tree.joinpath(*relative.parts[2:])
                staged.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(build / relative, staged)

    def install(self, receipt, archive, tree, temp):
        # Restore into an empty codec directory so warm local output never overrides a received receipt.
        build = temp / PROJECT_BUILD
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
        self.stage_imports(build, tree)

def projection_files(tree):
    return upstream_portable().foundation_files(tree)


def write_projection(tree, view, archive):
    import tarfile
    files = projection_files(tree)
    upstream_portable().make_view(tree, view, files, snapshot=True)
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


class Worker:
    def __init__(self, plan, receipts, directory, store):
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
        self.external = None
        self.selections = {}
        self.audit_ready = False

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

    def install(self, key):
        if key in self.installed:
            return
        unit = self.units[key]
        for dep in unit["deps"]:
            self.install(dep)
        row = self.validate(key)
        file = self.store.get(row)
        if row["outcome"] == "compile":
            backend = unit["backend"]
            compiler = Compiler(unit, self.hosted if backend == "hosted" else None)
            with tempfile.TemporaryDirectory(dir=self.directory) as temp:
                compiler.install(row, file, self.views[backend], Path(temp))
        elif row["outcome"] == "projection":
            basis = install_projection(self.views["strict"], self.projection, file)
            # Lake can write sibling witnesses here, while the audit compares the immutable projection.
            live = self.directory / "hosted-lake"
            shutil.copytree(self.projection, live)
            self.hosted = (live, basis)
        self.installed.add(key)

    def selector(self, module):
        # Use the original compiled selector and the exact product imports restored for this module.
        if module not in self.selections:
            self.selections[module] = portable.backend_plan(self.search("product"), [module], self.environment)
        return self.selections[module]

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

    def audit(self, unit, file):
        name = unit["module"]
        selection = self.selector(name)
        excluded = selection["mathlibOnly"]
        report = {"backend": "mathlib", "consumerModules": [name], "declarations": [],
                  "mathlibOnly": excluded}
        if excluded:
            report["declarations"] = [r for r in selection["declarations"] if r["module"] == name]
        else:
            if not self.audit_ready:
                portable.build_audit(self.environment)
                self.audit_ready = True
            direct = [self.units[d] for d in unit["deps"]]
            hosted = any(x["backend"] == "hosted" and x["module"] == name for x in direct)
            needed = set()
            pending = list(unit["deps"])
            while pending:
                key = pending.pop()
                if key not in needed and self.units[key]["kind"] != "projection":
                    needed.add(key)
                    pending.extend(self.units[key]["deps"])
            basis = sorted({self.units[d]["module"] for d in needed
                            if self.units[d]["backend"] == "reference"
                            and portable.root(self.units[d]["module"]) in portable.BASIS})
            portable.compare_consumers(self.search("hosted" if hosted else "strict"), self.search("reference"),
                                       [name], basis, self.environment, report=file,
                                       hosted=(self.views["strict"], self.projection) if hosted else None)
            rows = json.loads(file.read_bytes())["declarations"]
            report["declarations"] = [r for r in rows if r["module"] == name]
        put_json(file, report)

    def execute(self, key):
        if key in self.receipts:
            self.install(key)
            return self.receipts[key]
        unit = self.units[key]
        for dep in unit["deps"]:
            self.install(dep)
        cache_id = receipt_cache_id(key, unit, self.receipts)
        kind, backend, name = unit["kind"], unit["backend"], unit["module"]
        outcome = kind
        with tempfile.TemporaryDirectory(dir=self.directory) as temp:
            directory = Path(temp)
            file = directory / "output"
            if kind == "projection":
                write_projection(self.views["strict"], directory / "view", file)
            elif kind == "audit":
                self.audit(unit, file)
            elif kind == "compile":
                selectable = any(self.units[d]["backend"] == "product" and self.units[d]["module"] == name
                                 for d in unit["deps"])
                restrictions = self.selector(name) if selectable else {}
                if name in restrictions.get("mathlibOnly", {}):
                    put_json(file, restrictions)
                    outcome = "skipped"
                else:
                    compiler = Compiler(unit, self.hosted if backend == "hosted" else None)
                    compiler.build(cache_id, file, directory)
                    compiler.stage_imports(directory / PROJECT_BUILD, self.views[backend])
            else:
                raise ValueError("unknown Omega unit kind: " + kind)
            digest, size = self.store.publish(file)
        row = {field: unit[field] for field in ("key", "asset", "fingerprint", "members", "artifact_kind")}
        row.update(cache_id=cache_id, version="omega-consumer-unit-v1", sha256=digest, bytes=size, outcome=outcome)
        self.receipts[key] = row
        if kind != "projection":
            self.installed.add(key)
        return row


def assigned(plan_file, assignment_file, receipts_file, result_file):
    plan, assignment, receipts = [json.loads(p.read_bytes()) for p in (plan_file, assignment_file, receipts_file)]
    if (not isinstance(assignment, list) or not assignment or len(assignment) != len(set(assignment))
            or not set(assignment) <= plan["compiler_dag"]["units"].keys()):
        raise ValueError("invalid Omega DAG assignment")
    base = Path(os.environ.get("RUNNER_TEMP", tempfile.gettempdir()))
    shared = os.environ.get("OMEGA_UNIT_STORE")
    store = Store(shared or base / "omega-unit-blobs", remote=not shared)
    result_file.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="omega-unit-", dir=base) as stage:
        worker = Worker(plan, receipts, Path(stage), store)
        results = {}
        worker.overlay("restore", assignment)
        for key in assignment:
            results[key] = worker.execute(key)
            if worker.units[key]["kind"] == "audit":
                audits = result_file.parent / "audits"
                audits.mkdir(exist_ok=True)
                shutil.copyfile(store.get(results[key]), audits / (key + ".json"))
        worker.overlay("publish", assignment)
        put_json(result_file, results)


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit("usage: unit_worker.py PLAN ASSIGNMENT RECEIPTS RESULT")
    assigned(*map(Path, sys.argv[1:]))
