"""Share Lake-validated compiler shards from the strict and reference consumer builds."""
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

from host_lake import ROOT, UPSTREAM

sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))
from lean_artifact_inventory import Module, PROJECT_BUILD, compiler_path, lean_artifact_paths
from lean_cache import partition_path
from lean_module_cache import compiler_environment
from lean_module_shards import pack_shard, plan_shards, restore_shard


CACHE_ERRORS = (OSError, EOFError, KeyError, ValueError, TypeError, RuntimeError, subprocess.SubprocessError,
                tarfile.TarError)


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def package_workspace(label):
    return UPSTREAM / "checks/mathlib" if label == "reference" else UPSTREAM


def inventory(label, libraries, sources):
    # Bind the same current source owners and destinations as the actual Lake query.
    owners = defaultdict(dict)
    for name, source in sources.items():
        # Lake owns the plugin's dynamically loaded native outputs.
        if name == "OmegaChecks.InitCompiler":
            continue
        lib = libraries.get(name.partition(".")[0], libraries[""])
        owner = ROOT
        if source.is_relative_to(UPSTREAM):
            if label == "hosted":
                # Hosted foundations are certified temporary copies.
                continue
            owner = package_workspace(label)
        build = lib.relative_to(owner / PROJECT_BUILD).parent.parent
        if owner != ROOT and label == "reference":
            if lib != owner / PROJECT_BUILD / "lib/lean":
                raise ValueError(f"unexpected reference compiler destination for {name}: {lib}")
        else:
            overlay = "omega-strict" if label == "hosted" else "omega-" + label
            if not build.parts or build.parts[0] != overlay:
                raise ValueError(f"unexpected {label} compiler destination for {name}: {lib}")
        # Shared Lean sources may be outside the nested reference Lake workspace.
        relative = source.relative_to(owner, walk_up=True)
        owners[owner][name] = Module("trureturing", relative, build)
    return owners


def transfer(operation, digest, path):
    args = ["node", ROOT / ".github/actions/lean-cache-shards/run.mjs",
            "module-" + operation, "omega-overlay-" + digest, digest, path]
    result = subprocess.run(args, cwd=ROOT, check=False)
    return result.returncode == 0


class OverlayCache:
    def __init__(self, directory):
        self.directory = Path(directory)
        self.environment = [compiler_environment(ROOT), partition_path(ROOT)]

    def restore(self, label, owners):
        needed = {owner: set(modules) for owner, modules in owners.items()}
        restored = 0
        # The trusted discovery step numbers indexes in newest-run order.
        for path in sorted((self.directory / "overlay-indexes").glob("*-compiler-*.json")):
            document = json.loads(path.read_bytes())
            if document["environment"] != self.environment:
                continue
            for record in document["shards"]:
                if record["backend"] != label:
                    continue
                owner = {"host": ROOT, "omegamath": package_workspace(label)}[record["owner"]]
                descriptor = record["descriptor"]
                selected = needed.get(owner, set()).intersection(descriptor["members"])
                if not selected:
                    continue
                with tempfile.TemporaryDirectory(dir=self.directory) as stage:
                    archive = Path(stage) / "compiler.tar.gz"
                    if not transfer("get", descriptor["sha256"], archive):
                        continue
                    try:
                        hits = restore_shard(archive, descriptor, selected, owners[owner], owner / PROJECT_BUILD,
                                             root=ROOT, kind="compiler", lake_seeds=selected)
                    except CACHE_ERRORS as error:
                        print(f"Skipping {label} shard {descriptor['sha256']}: {error}", file=sys.stderr)
                    else:
                        needed[owner] -= hits
                        restored += len(hits)
        print(f"Omega {label} compiler restore: {restored} modules", flush=True)

    def publish(self, label, owners):
        shards = []
        for owner, modules in owners.items():
            build = owner / PROJECT_BUILD
            sizes = {}
            for name, module in modules.items():
                # Lake owns the complete native facet when it emits bitcode.
                if (build / compiler_path(name, module, "ir", "bc")).exists():
                    continue
                sizes[name] = sum(p.stat().st_size for item in lean_artifact_paths(name, module)
                                  if (p := build / item).is_file())
            for members in plan_shards(sizes).values():
                with tempfile.TemporaryDirectory(dir=self.directory) as stage:
                    archive = Path(stage) / "compiler.tar.gz"
                    fingerprint = hashlib.sha256(encoded([label, self.environment, members])).hexdigest()
                    row = pack_shard(owner, modules, members, archive, fingerprint, kind="compiler",
                                     verify_compilers=True)
                    if transfer("put", row["sha256"], archive):
                        del row["module_sizes"]
                        shards.append({"backend": label, "owner": "host" if owner == ROOT else "omegamath",
                                       "descriptor": row})
        if shards:
            doc = {"environment": self.environment, "shards": shards}
            data = encoded(doc)
            target = self.directory / ("compiler-" + hashlib.sha256(data).hexdigest() + ".json")
            target.write_bytes(data)


def use_cache(operation, label, libraries, sources):
    directory = os.environ.get("OMEGA_OVERLAY_CACHE")
    if not directory:
        return
    if operation == "publish" and (os.environ.get("GITHUB_REF") != "refs/heads/dev"
                                   or os.environ.get("GITHUB_EVENT_NAME") != "push"
                                   or os.environ.get("GITHUB_REF_PROTECTED") != "true"):
        return
    try:
        cache = OverlayCache(directory)
        owners = inventory(label, libraries, sources)
        if operation == "restore":
            cache.restore(label, owners)
        else:
            cache.publish(label, owners)
    except CACHE_ERRORS as error:
        print(f"Omega {label} compiler cache {operation} unavailable: {error}", file=sys.stderr)
