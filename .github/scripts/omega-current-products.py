"""Transfer same-run compiler seeds to the Omega assignments that can use them."""

import argparse
import hashlib
import importlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))
from lean_artifact_inventory import Module, PROJECT_BUILD, compiler_path, required_compiler_paths
from lean_cache import binary_platform
from lean_module_shards import checked_shard_files, pack_shard, restore_shard


workers = importlib.import_module("omega-ci-workers")
PREFIX = "current-omega-product-"
SHARDS_PREFIX = "current-omega-shards-"
ARCHIVE = "compiler.tar.gz"


def modules(units, keys):
    selected = {}
    for key in keys:
        unit = units[key]
        name = unit["module"]
        namespace = name.split(".", 1)[0]
        if (unit["kind"] != "compile" or unit["backend"] != "product"
                or unit.get("facet", "olean") != "olean" or namespace not in {"D5", "Reg"}):
            continue
        source = Path(*name.split(".")).with_suffix(".lean")
        if not re.fullmatch(r"(?:D5|Reg)(?:\.[A-Za-z_][A-Za-z_0-9']*)*", name) or unit["source"] != source.as_posix():
            raise ValueError(f"invalid product compiler source for {name}")
        package, build = ("reg", Path("reg")) if namespace == "Reg" else ("trureturing", Path("."))
        selected[name] = Module(package, source, build)
    return selected


def wave_zero(units, batches):
    independent, products, tail = [], [], ""
    for batch, item in sorted(batches.items()):
        if item["wave"] == 0:
            if item.get("deferred"):
                tail = batch
            else:
                peers = products if modules(units, item["keys"]) else independent
                peers.append({"batch": batch})
    return {
        "wave0-independent": {"peers": {"include": independent}, "tail": ""},
        "wave0-products": {"peers": {"include": products}, "tail": ""},
        "wave0-tail": {"peers": {"include": []}, "tail": tail},
    }


def pack(directory, assigned, identity):
    build = ROOT / PROJECT_BUILD
    available = {}
    for name, module in assigned.items():
        if not all((build / path).is_file() for path in required_compiler_paths(name, module)):
            continue
        try:
            files, _ = checked_shard_files(ROOT, {name: module}, "compiler", verify_compilers=False)
        except (OSError, ValueError) as error:
            print(f"CURRENT_OMEGA_PRODUCT skipped {name}: {error}", file=sys.stderr)
            continue
        # The ordinary Lake seed installer leaves the whole bitcode facet to Lake.
        if compiler_path(name, module, "ir", "bc") not in files[name]:
            available[name] = module
    if not available:
        return False
    fingerprint = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()
    descriptor = pack_shard(ROOT, available, available, directory / ARCHIVE, fingerprint, kind="compiler")
    workers.dump(directory / "manifest.json", {"identity": identity, "shard": descriptor})
    print(f"CURRENT_OMEGA_PRODUCT packed={len(available)} bytes={descriptor['bytes']}", flush=True)
    return True


def restore(directory, assigned, identity, installed=()):
    manifest = directory / "manifest.json"
    if not manifest.is_file():
        return set()
    document = workers.compiler.read(manifest)
    descriptor = document["shard"]
    names = descriptor["members"]
    if (document["identity"] != identity or descriptor["artifact_kind"] != "compiler"
            or not names or len(names) != len(set(names)) or not set(names) <= assigned.keys()):
        raise ValueError("current compiler artifact differs from the candidate or Omega assignment")
    names = [name for name in names if name not in installed]
    if not names:
        return set()
    restored = restore_shard(directory / ARCHIVE, descriptor, names, assigned, ROOT / PROJECT_BUILD,
                             root=ROOT, kind="compiler", lake_seeds=names)
    print(f"CURRENT_OMEGA_PRODUCT restored={len(restored)} selected={len(names)} bytes={descriptor['bytes']}")
    return restored


def producer_prefix(attempt):
    plan_id = os.environ.get("CURRENT_PLAN_ID", "")
    shard = os.environ.get("CURRENT_SHARD", "")
    if not plan_id and not shard:
        return PREFIX + str(attempt), {}
    if not re.fullmatch(r"[1-9][0-9]*", plan_id) or not re.fullmatch(r"0|[1-9][0-9]*", shard):
        raise ValueError("invalid current plan artifact ID or worker index")
    return f"{SHARDS_PREFIX}{plan_id}-s{shard}-a{attempt}", {"current_plan": plan_id, "current_shard": int(shard)}


def restore_shards(directory, assigned, identity, prefix, current_attempt):
    plan = re.fullmatch(SHARDS_PREFIX + r"([1-9][0-9]*)", prefix)
    if not plan:
        raise ValueError("invalid current plan artifact prefix")
    pattern = re.compile(re.escape(prefix) + r"-s(0|[1-9][0-9]*)-a([1-9][0-9]*)-" + re.escape(identity["batch"]))
    available = []
    for path in directory.glob("*"):
        match = pattern.fullmatch(path.name)
        if match and identity["plan_attempt"] <= int(match[2]) <= current_attempt:
            available.append((int(match[2]), int(match[1]), path))
    installed = set()
    # A retry may have compiled only part of a shard. Older attempts can fill gaps.
    for attempt, shard, path in sorted(available, reverse=True):
        expected = dict(identity, producer_attempt=attempt, current_plan=plan[1], current_shard=shard)
        try:
            installed.update(restore(path, assigned, expected, installed))
        except (OSError, EOFError, ValueError, KeyError, TypeError, tarfile.TarError, subprocess.CalledProcessError) as error:
            print(f"CURRENT_OMEGA_PRODUCT skipped {path.name}: {error}", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("split", "pack", "restore"))
    parser.add_argument("plan", type=Path)
    parser.add_argument("directory", type=Path, nargs="?")
    parser.add_argument("--batch")
    parser.add_argument("--prefix")
    args = parser.parse_args()
    checkout = subprocess.check_output(["git", "rev-parse", "--verify", "HEAD"], cwd=ROOT, text=True).strip()
    origin = workers.plan_identity(args.plan)
    if checkout != origin["sha"]:
        raise ValueError("current compiler artifact checkout differs from Omega plan")
    units = workers.compiler.read(args.plan)["compiler_dag"]["units"]
    batches = workers.compiler.read(args.plan.parent / "workers.json")
    if args.operation == "split":
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            for key, matrix in wave_zero(units, batches).items():
                value = json.dumps(matrix, separators=(",", ":")) if matrix["peers"]["include"] or matrix["tail"] else ""
                print(f"{key}={value}", file=output)
        return
    platform = list(binary_platform())
    current_attempt = int(os.environ["GITHUB_RUN_ATTEMPT"])
    if args.operation == "pack":
        prefix, producer = producer_prefix(current_attempt)
        for batch, item in sorted(batches.items()):
            if not re.fullmatch(r"[0-9]+-[0-9]+", batch):
                raise ValueError("invalid Omega batch identifier")
            identity = dict(origin, producer_attempt=current_attempt, platform=platform, batch=batch, **producer)
            pack(args.directory / (prefix + "-" + batch), modules(units, item["keys"]), identity)
    else:
        assigned = modules(units, batches[args.batch]["keys"])
        identity = dict(origin, platform=platform, batch=args.batch)
        if args.prefix.startswith(SHARDS_PREFIX):
            restore_shards(args.directory, assigned, identity, args.prefix, current_attempt)
            return
        match = re.fullmatch(PREFIX + r"([1-9][0-9]*)", args.prefix)
        if not match or not origin["plan_attempt"] <= int(match[1]) <= current_attempt:
            raise ValueError("invalid current compiler artifact attempt")
        restore(args.directory, assigned, dict(identity, producer_attempt=int(match[1])))


if __name__ == "__main__":
    main()
