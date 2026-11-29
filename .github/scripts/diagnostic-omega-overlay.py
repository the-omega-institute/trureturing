"""Opt-in Linux runner diagnostic for two released pins of the real GuardedWall consumer."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path.cwd()
sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))
sys.path.insert(0, str(ROOT / "src/D5Checks"))
from host_lake import lake_layout
from lean_artifact_inventory import Module, PROJECT_BUILD, compiler_path
from lean_module_shards import pack_shard, restore_shard

GUARD = "D5.S0.Computability.GuardedWall"
CORE = "OmegaInit.Core"
PACKAGE = ROOT / ".lake/packages/omegamath"
DIRECTORY = Path(os.environ["RUNNER_TEMP"]) / "compiler-shard-diagnostic"
DIRECTORY.mkdir(exist_ok=True)
ENV = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1")


def run(cmd, capture=False, check=True):
    return subprocess.run(cmd, cwd=ROOT, env=ENV, text=True, capture_output=capture, check=check)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def transfer(action, sha, path, expectation=True):
    key = "diagnostic-omega-overlay-" + os.environ["GITHUB_RUN_ID"] + "-" + sha
    proc = run(["node", ".github/actions/lean-cache-shards/run.mjs", "module-" + action, key, sha, path],
               capture=True, check=False)
    if expectation and proc.returncode:
        # Only report SDK failure classes, never runtime URLs, request headers or environment values.
        print("Cache client diagnostics:", {message:message.lower() in (proc.stderr+proc.stdout).lower()
              for message in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "ACTIONS_CACHE_URL",
                              "module cache entry unavailable", "module cache upload checksum mismatch",
                              "cache service", "forbidden", "unauthorized")}, flush=True)
        raise RuntimeError(f"module-{action} exited {proc.returncode}")
    return proc.returncode


def profile(label):
    lake,libs=lake_layout(label=="strict",False,reference=label=="reference")
    return lake, {
        "guard": (ROOT,GUARD,Module("trureturing", Path("D5/S0/Computability/GuardedWall.lean"),libs[""].relative_to(ROOT/PROJECT_BUILD).parent.parent)),
        "core": (PACKAGE,CORE,Module("trureturing", Path("strict" if label=="strict" else "src")/"OmegaInit/Core.lean",
                                     libs["OmegaInit"].relative_to(PACKAGE/PROJECT_BUILD).parent.parent))
    }


def build(lake, no_build=False):
    args=[*lake,"-v",*(["--no-build"] if no_build else []),"build","+"+GUARD+":olean"]
    result=run(args,capture=True,check=False)
    if result.returncode:
        print((result.stdout+result.stderr)[-3200:])
        raise RuntimeError(f"Lake build returned {result.returncode}")
    return re.findall(r"\bBuilt\s+([\w.]+)",result.stdout+result.stderr)


def acquire(phase):
    receipt = json.loads((ROOT/"Meta/omegamath-release.json").read_text())
    expected="v0.2.0" if phase=="publish" else "v0.2.1"
    assert receipt["tag"]==expected
    assert run(["git","-C",PACKAGE,"rev-parse","HEAD"],capture=True).stdout.strip()==receipt["source"]
    result={"phase":phase,"tag":expected,"sha":receipt["source"],"backends":{}}
    meta={} if phase=="publish" else json.loads(os.environ["PRODUCER_INDEX"])
    for label in ("strict","reference"):
        lake, entries=profile(label)
        row={}
        guard_owner,_,gm=entries["guard"]
        olean=guard_owner/PROJECT_BUILD/compiler_path(GUARD,gm,"lib/lean","olean")
        if phase=="publish":
            if olean.exists(): raise RuntimeError(f"producer {label} host target already exists")
            row["built"]=build(lake)
            assert GUARD in row["built"],row
            records={}
            for owner_name,(root,name,module) in entries.items():
                archive=DIRECTORY/f"{label}-{owner_name}.tar.gz"
                desc=pack_shard(root,{name:module},[name],archive,hashlib.sha256(name.encode()).hexdigest(),
                                kind="compiler",verify_compilers=True)
                transfer("put",desc["sha256"],archive)
                records[owner_name]=desc
            meta[label]={"records":records,"guard_sha":digest(olean)}
            row["published_modules"]=len(records)
        else:
            if olean.exists(): raise RuntimeError(f"consumer {label} host target is not cold")
            row["get_success"]=0
            row["compiler_hits"]=0
            for owner_name,(root,name,module) in entries.items():
                archive=DIRECTORY/f"{label}-{owner_name}.tar.gz"
                desc=meta[label]["records"][owner_name]
                transfer("get",desc["sha256"],archive)
                row["get_success"]+=1
                assert digest(archive)==desc["sha256"]
                hits=restore_shard(archive,desc,[name],{name:module},root/PROJECT_BUILD,root=ROOT,
                                   kind="compiler",lake_seeds={name})
                assert hits=={name},(label,name,hits)
                row["compiler_hits"]+=len(hits)
            assert digest(olean)==meta[label]["guard_sha"]
            stamp=olean.stat().st_mtime_ns
            # Other transitive Omega prerequisites may still be cold on a completely new runner.
            # Lake's ordinary build retraces them and must not rebuild this seeded consumer.
            row["built"]=build(lake)
            assert GUARD not in row["built"] and olean.stat().st_mtime_ns==stamp and digest(olean)==meta[label]["guard_sha"],row
            build(lake,no_build=True)
            row.update(guarded_wall_rebuilds=0,unchanged_guard_mtime_ns=True)
        result["backends"][label]=row
    print("RUNNER_COMPILER_DIAGNOSTIC "+json.dumps(result),flush=True)
    if phase=="publish":
        with open(os.environ["GITHUB_OUTPUT"],"a") as out:
            print("index="+json.dumps(meta,separators=(",",":")),file=out)


if __name__=="__main__":
    phase=sys.argv[1]
    print("CACHE_RUNTIME_FIELDS_PRESENT "+json.dumps({n:bool(os.environ.get(n)) for n in (
          "ACTIONS_RUNTIME_TOKEN","ACTIONS_CACHE_URL","ACTIONS_RESULTS_URL","ACTIONS_CACHE_SERVICE_V2")}),flush=True)
    assert os.uname().machine=="aarch64"
    if phase=="shell-probe":
        probe=DIRECTORY/"probe"
        probe.write_text("cache runtime probe "+os.environ["GITHUB_RUN_ID"])
        exitcode=transfer("put",digest(probe),probe,expectation=False)
        print("SHELL_MODULE_PUT_EXIT="+str(exitcode),flush=True)
    else:
        acquire(phase)
