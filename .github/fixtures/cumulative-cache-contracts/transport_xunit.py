"""Run the public Release and ensure-cache managed entry points through the installed tools Make target."""
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree
import hashlib,json,os,subprocess,sys

RELEASE="StrataLint.Cache.Release.Tests.LeanCachePublishTests.ReleaseSeedsUsePartitionAndAtomicPublication"
CLEANUP="StrataLint.Tests.LeanCacheEnsureCommandTests.ProductionCleanupWarningPreservesInstalledArchiveThroughEnsure"
BACKUP="StrataLint.Tests.LeanCacheEnsureCommandTests.ProductionBackupCleanupWarningPreservesInstalledArchiveThroughEnsure"

def with_pinned_lake(host, out, env):
    paths = out / "toolchain-path"
    profile = host / "Meta/analysis-toolchain"
    subprocess.run(["mise", "-C", profile, "exec", "http:trureturing-lean-toolchain", "http:elan-init",
                    "--", "/usr/bin/env", "-C", host, "trureturing-lean-toolchain", "lean-toolchain",
                    "--github-path", paths], cwd=host, env=env, check=True)
    path = paths.read_text().splitlines()[-1] + os.pathsep + env["PATH"]
    installed = env | {"PATH":path}
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=host, env=installed, text=True).strip()
    lake = Path(prefix) / "bin/lake"
    version = subprocess.check_output([lake, "--version"], cwd=host, env=installed, text=True).strip()
    (out / "lake.json").write_text(json.dumps({"path":str(lake), "version":version,
        "selection":(host/"lean-toolchain").read_text().strip()},indent=2)+"\n")
    return installed | {"LAKE_BIN":str(lake), "PATH":str(lake.parent)+os.pathsep+path}

def identity(name):
    if name.startswith(RELEASE+"("):
        return RELEASE
    for candidate in (BACKUP,CLEANUP):
        if name.startswith(candidate+"("):
            return candidate
    return name

def run(host,out,label,project,selection,env):
    target=out/label;target.mkdir(parents=True,exist_ok=True)
    args=["make","-C","tools","test","TEST_PROJECT=tools/tests/"+project+"/"+project+".csproj","TEST_FILTER="+selection]
    trial=subprocess.run(args,cwd=host,env=env|{"TEST_RESULTS_DIRECTORY":str(target)},capture_output=True)
    for channel in ("stdout","stderr"):
        (target/channel).write_bytes(getattr(trial,channel))
    (target/"command.json").write_text(json.dumps(dict(args=args,exit=trial.returncode),indent=2)+"\n")
    trx,=target.rglob("*.trx")
    results=ElementTree.parse(trx).findall(".//{*}UnitTestResult")
    assert results and len({r.get("testName") for r in results})==len(results)
    names={r.get("testName"):r.get("outcome") for r in results}
    return dict(exit=trial.returncode,trx=str(trx.relative_to(out)),sha256=hashlib.sha256(trx.read_bytes()).hexdigest(),tests=names)

def both(host,out,label,env,good):
    build=["dotnet","build",str(host/"tools/StrataLint.Cli/StrataLint.Cli.csproj"),"--configuration","Release","--verbosity","quiet"]
    run_build=subprocess.run(build,cwd=host,env=env,capture_output=True)
    (out/(label+"-build.log")).write_bytes(run_build.stdout+run_build.stderr)
    assert run_build.returncode==0 and (host/"tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll").is_file()
    if (host/"tools/tests/StrataLint.ScriptTests/Fixtures/lean_seed_contract.py").is_file():
        # The archived case runner predates the host Makefile's separate default cache reader.
        selections=out/(label+"-release-fixture.mk")
        selections.write_text("ifneq ($(filter lean-cache-to-github-without-mathlib lean-cache-from-github-without-mathlib,$(MAKECMDGOALS)),)\n"
                              "LEAN_CACHE_PUBLISHER := bundle\nLEAN_COMPILER_CACHE := bundle\n"
                              "TRURETURING_REG_CONFIG_DIR := $(RELEASE_FIXTURE_REG)\nendif\n"
                              "MAKEFILE_LIST := $(filter-out $(lastword $(MAKEFILE_LIST)),$(MAKEFILE_LIST))\n")
        env = env | {"MAKEFILES":str(selections), "RELEASE_FIXTURE_REG":str(host/".config/mise/conf.d")}
    release=run(host,out,label+"-release","StrataLint.Cache.Release.Tests","FullyQualifiedName="+RELEASE,env)
    cleanup=run(host,out,label+"-cleanup","StrataLint.Tests","FullyQualifiedName="+CLEANUP+"|FullyQualifiedName="+BACKUP,env)
    expected={f"{method}(warm: {value})" for method in (CLEANUP,BACKUP) for value in ("True","False")}
    assert set(cleanup["tests"])==expected,cleanup["tests"]
    if good:
        assert release["exit"]==cleanup["exit"]==0 and len(release["tests"])==135
        assert all(n.startswith(RELEASE+"(") and v=="Passed" for n,v in release["tests"].items())
        assert set(cleanup["tests"].values())=={"Passed"}
    else:
        assert release["exit"] and cleanup["exit"] and set(cleanup['tests'].values())=={'Failed'}
        assert len(release["tests"])>=1 and set(release["tests"].values())=={"Failed"}
    return dict(release=release,cleanup=cleanup)
