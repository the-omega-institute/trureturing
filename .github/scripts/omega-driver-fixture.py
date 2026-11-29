"""Disposable Linux fixture for the six source files from host 17ea0eb6."""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time
import tomllib

BASE = "17ea0eb6e5c4e2b68d7aa1274afc898d01fc443d"
SOURCES = ["GuardedWall", "KernelComponentPayload", "LayerShiftNaturality",
           "PresburgerPatternGrowth", "PresburgerSyntax", "PropertyObject"]
owner = Path("D5/S0/Computability")
root = Path.cwd()
tmp = Path(os.environ["RUNNER_TEMP"]) / "omega-driver-fixture"
project = tmp / "workspace"
result = tmp / "result"
project.mkdir(parents=True)
result.mkdir()
sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
lean = sysroot / "bin/lean"
lake = sysroot / "bin/lake"
config = (root / "lakefile.toml").read_text()
assert tomllib.loads(config)["weakLeanArgs"] == ["-j1"]
(project / "lakefile.toml").write_text(config[:config.index("[[require]]")] + config[config.index("[[lean_lib]]"):])
shutil.copyfile(root / "lean-toolchain", project / "lean-toolchain")
assert platform.machine() == "aarch64" and sys.platform == "linux"
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

paths = [owner / (stem + ".lean") for stem in SOURCES]
src_hashes = {}
for rel in paths:
    assert (root / rel).read_bytes() == subprocess.check_output(["git", "show", f"{BASE}:{rel}"])
    (project / rel).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(root / rel, project / rel)
    src_hashes[str(rel)] = digest(project / rel)
imports = json.loads(subprocess.check_output([lean, "--deps-json", "--stdin"],
    input="".join(str(root / rel) + "\n" for rel in paths), text=True))["imports"]
deps = {}
for rel, row in zip(paths, imports, strict=True):
    assert not row["errors"]
    names = [item["module"] for item in row["result"]["imports"]]
    assert not any(name.partition(".")[0] in {"D5", "Reg", "Trureturing"} for name in names)
    deps[str(rel)] = names

local_lib = project / ".lake/build/lib/lean"
local_lib.mkdir(parents=True)
package_paths = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"],text=True).strip().split(os.pathsep)
names = sorted({n for ns in deps.values() for n in ns})
mathlib = root / ".lake/packages/mathlib"
missing = [n for n in names if n.startswith("Mathlib.") and not
           (mathlib / ".lake/build/lib/lean" / Path(*n.split(".")).with_suffix(".olean")).is_file()]
if missing:
    print("Fetch pinned Mathlib artifacts for", missing, flush=True)
    subprocess.run([lake, "exe", "cache", "get", *missing], cwd=mathlib, check=True)
package_dirs = [(root / s).resolve() for s in package_paths if s and "/.lake/packages/" in str((root / s).resolve())]
for lib in package_dirs:
    if lib.is_dir():
        for child in lib.iterdir():
            link = local_lib / child.name
            if not link.exists():
                link.symlink_to(child)
def prerequisite_hashes():
    return {n: digest(next(directory / rel for directory in [local_lib, sysroot / "lib/lean"]
                           if (directory / rel).is_file()))
            for n in names for rel in [Path(*n.split(".")).with_suffix(".olean")]}
pinned = prerequisite_hashes()
proxy = tmp / "sysroot"
(proxy / "bin").mkdir(parents=True)
for child in sysroot.iterdir():
    if child.name != "bin":
        (proxy / child.name).symlink_to(child)
for child in (sysroot / "bin").iterdir():
    if child.name != "lean":
        (proxy / "bin" / child.name).symlink_to(child)
wrapper = proxy / "bin/lean"
wrapper.write_text("#!" + sys.executable + "\n" + """
import json, os, sys, time
from pathlib import Path
real = os.environ['FIXTURE_LEAN']
args = [real, *sys.argv[1:]]
start = time.monotonic_ns()
pid = os.posix_spawn(real, args, os.environ)
_, status, usage = os.wait4(pid, 0)
end = time.monotonic_ns()
if '-o' in args:
    row = dict(pid=pid, args=args, start=start, end=end, rss_bytes=usage.ru_maxrss*1024,
               cpu_seconds=usage.ru_utime+usage.ru_stime, exit=os.waitstatus_to_exitcode(status))
    (Path(os.environ['FIXTURE_EVENTS']) / f'{pid}.json').write_text(json.dumps(row))
sys.exit(os.waitstatus_to_exitcode(status))
""")
wrapper.chmod(0o755)
results = []
targets = [".".join(rel.with_suffix("").parts) for rel in paths]
dataset = {"host": BASE, "diagnostic": os.environ.get("GITHUB_SHA"), "machine": platform.uname()._asdict(),
           "cpu_affinity": sorted(os.sched_getaffinity(0)), "mem_total_kib": Path("/proc/meminfo").read_text().splitlines()[0],
           "pin": json.loads((root/"Meta/omegamath-release.json").read_text()), "source": src_hashes,
           "direct_imports": deps,"artifact_hashes": pinned,"runs": results}
for label, threads in [("one", 1), ("two", 2), ("two-repeat", 2), ("one-repeat", 1)]:
    group = result / label
    group.mkdir()
    assert not (local_lib / owner).exists() and prerequisite_hashes() == pinned
    env = os.environ | {"LAKE_OVERRIDE_LEAN":"1","LEAN_SYSROOT":str(proxy),"FIXTURE_LEAN":str(lean),
                        "FIXTURE_EVENTS":str(group),"LEAN_NUM_THREADS":str(threads)}
    cmd = [lake, "--no-cache", "query", *("+" + name + ":" + facet for name in targets for facet in ["lean","olean"])]
    t0 = time.monotonic()
    proc = subprocess.run(cmd, cwd=project, env=env, text=True, capture_output=True, timeout=120)
    wall = time.monotonic()-t0
    for stream in ["stdout", "stderr"]:
        (group / (stream + ".txt")).write_text(getattr(proc, stream))
    if proc.returncode:
        raise RuntimeError(proc.stderr)
    assert [(project / p).resolve() for p in proc.stdout.splitlines()] == [
        p for f in paths for p in [project / f, local_lib / f.with_suffix(".olean")]]
    records = [json.loads(f.read_text()) for f in group.glob("*.json")]
    assert len(records) == len(paths) and all("-j1" in r["args"] and r["exit"] == 0 for r in records)
    edges = [(r[key], sign, r["pid"], r["rss_bytes"]) for r in records for key, sign in [("start", 1),("end", -1)]]
    active, maximum, upper = {}, 0, 0
    for _, sign, pid, rss in sorted(edges):
        if sign > 0:
            active[pid] = rss
            maximum = max(maximum, len(active))
            upper = max(upper, sum(active.values()))
        else:
            del active[pid]
    digests = {str(rel):digest(local_lib / rel.with_suffix(".olean")) for rel in paths}
    if results:
        assert digests == results[0]["digests"]
    item = {"label":label,"threads":threads,"max_concurrent_lean":maximum,"wall_s":round(wall,3),
            "peak_rss_bytes":max(r["rss_bytes"] for r in records),"concurrent_rss_upper_bytes":upper,
            "child_cpu_s":round(sum(r["cpu_seconds"] for r in records),3),"digests":digests}
    results.append(item)
    (result / "results.json").write_text(json.dumps(dataset,indent=2)+"\n")
    print("MEASUREMENT", json.dumps(item), flush=True)
    for d in [local_lib / owner, project / ".lake/build/ir" / owner]:
        assert d.is_relative_to(project) and d.resolve() == d
        if d.exists():
            shutil.rmtree(d)
assert [r["max_concurrent_lean"] for r in results] == [1, 2, 2, 1]
