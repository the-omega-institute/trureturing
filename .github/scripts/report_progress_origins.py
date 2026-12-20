"""Follow protected physical compiler seeds for explicit Report demand."""

import json
import os
from pathlib import Path
import subprocess
import tempfile

from lean_module_remote import COMPILER_PLAN, TAG, physical_row, read_origin
from restore_report_progress import check_tag


def content_roots(root, plan):
    """Use the normal Scribe selection for the content delta since the compiler baseline."""
    base = TAG.fullmatch(plan.get("base_version") or "")
    if not base or base[2] or base[3] or base[1] == plan["source"]:
        return set()
    revision = base[1]
    if subprocess.run(["git", "cat-file", "-e", revision + "^{tree}"], cwd=root,
                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin", revision],
                       cwd=root, check=True)
    paths = subprocess.check_output(["git", "diff", "--no-renames", "--name-only", "-z", revision, plan["source"],
                                     "--", "Blueprint", "D5", "Reg", "Golden"], cwd=root)
    if not paths:
        return set()
    if (root / "Meta/tools-release.json").is_file():
        project = root / "tools/StrataLint.Scribe/StrataLint.Scribe.csproj"
        dll = project.parent / "bin/Release/net10.0/StrataLint.Scribe.dll"
        if not dll.is_file():
            subprocess.run(["dotnet", "build", str(project), "-c", "Release", "--nologo"], cwd=root, check=True)
        command = ["dotnet", str(dll)]
    else:
        scribe = os.environ.get("TRURETURING_REPORT_SCRIBE", "")
        if not Path(scribe).is_absolute():
            raise ValueError("report backfill requires the pinned Scribe executable")
        command = [scribe]
    with tempfile.TemporaryDirectory() as stage:
        manifest = Path(stage) / "paths"
        manifest.write_bytes(paths)
        scope = subprocess.check_output([*command, "lean-inputs", "--affected", "--paths-from", str(manifest)],
                                        cwd=root)
    return set(json.loads(scope)["targets"])


def seed_origins(compiler, owner, seed):
    version, name = seed["version"], seed["asset"]
    release = compiler.catalog(version)
    asset = release[1].get(name) if release else None
    if (not asset or asset["state"] != "uploaded" or asset["size"] != seed["bytes"]
            or asset.get("digest") != "sha256:" + seed["sha256"]):
        raise ValueError("inherited compiler asset differs from its published receipt: " + name)
    origin = read_origin(compiler.http, asset, version)
    physical = physical_row(owner, origin, version, name, seed["sha256"], seed["bytes"])
    if physical["assembly"] != seed["assembly"] or physical["members"] != seed["members"]:
        raise ValueError("inherited compiler assembly differs from its selected seed: " + name)
    return physical["origins"]


class OriginReader:
    def __init__(self, compiler, current):
        self.compiler = compiler
        self.current = current
        self.native = {n for row in current["compiler_dag"]["units"].values() for n in row["members"]}
        self.plans = {}
        self.headers = {}
        self.resolved = {}

    def plan(self, origin):
        if origin not in self.plans:
            primary = self.compiler.version(origin)
            check_tag(self.compiler, primary, origin)
            plan = self.compiler.publication_layout(primary, COMPILER_PLAN)
            if plan is not None:
                if (plan.get("source") != origin or plan.get("version") != primary or plan.get("kind") != "compiler"
                        or plan.get("mathlib") != self.current["mathlib"]):
                    raise ValueError("inherited compiler plan differs from its protected source")
                if plan.get("compiler_dag", {}).get("coherent"):
                    # Physical validation needs the unit membership and seeds, but not
                    # the serialized compile environment or the full target import DAG.
                    dag = plan["compiler_dag"]
                    plan = dict(source=origin, version=primary, mathlib=plan["mathlib"],
                                mathlib_version=plan["mathlib_version"],
                                compiler_dag=dict(units={k: {"members": u["members"]} for k, u in dag["units"].items()},
                                                  seeds=dag["seeds"]), targets=plan["targets"])
                else:
                    plan = None
            self.plans[origin] = plan
        return self.plans[origin]

    def origins(self, owner, seed):
        address = (seed["version"], seed["asset"], seed["sha256"], seed["bytes"])
        if address not in self.headers:
            self.headers[address] = seed_origins(self.compiler, owner, seed)
        return self.headers[address]

    def locate(self, name):
        if name not in self.resolved:
            self.resolved[name] = None if name in self.native else self.follow(name)
        return self.resolved[name]

    def follow(self, name):
        current = self.current
        wanted = current["targets"].get(name, {}).get("key")
        seen = {current["source"]}
        while wanted:
            seeds = current["compiler_dag"]["seeds"]
            address = seeds["owners"].get(name)
            seed = seeds["rows"].get(address)
            if not seed or not seed.get("assembly") or name not in seed["members"]:
                return None
            tag = TAG.fullmatch(seed["version"])
            if not tag or tag[2] or tag[1] in seen:
                return None
            owner = self.plan(tag[1])
            if not owner or owner["targets"].get(name, {}).get("key") != wanted:
                return None
            seen.add(tag[1])
            headers = self.origins(owner, seed)
            matches = [k for k in headers if name in owner["compiler_dag"]["units"][k]["members"]]
            if len(matches) > 1:
                raise ValueError("ambiguous original compiler unit: " + name)
            if matches:
                key = matches[0]
                return tag[1], key, headers[key]
            current = owner
        return None


def demanded_units(reader, roots, targets, fact_keys, covered):
    from report_progress_units import unit_row
    groups = {}
    checked = set()
    for name in sorted((roots & fact_keys.keys()) - covered):
        location = reader.locate(name)
        if not location:
            continue
        origin, key, receipt = location
        if (origin, key) in checked:
            continue
        checked.add((origin, key))
        members = reader.plan(origin)["compiler_dag"]["units"][key]["members"]
        if not all(reader.locate(n) == location for n in members):
            continue
        names = [n for n in members if "report_inputs" in targets[n]]
        facts = {n: fact_keys[n] for n in names if n in fact_keys}
        if name in facts:
            group = groups.setdefault(origin, {})
            group[key] = unit_row(key, receipt, reader.current["mathlib"], targets, names, facts=facts)
    return groups
