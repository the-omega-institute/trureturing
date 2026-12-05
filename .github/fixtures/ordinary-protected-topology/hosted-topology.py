"""Run each ordinary topology fixture independently on Linux ARM."""
from pathlib import Path
import json
import os
import platform
import shutil
import subprocess

from topology_results import git, run, validate, write

host = Path.cwd()
result = Path(os.environ["RUNNER_TEMP"])/"topology-replay"
result.mkdir()
record = json.loads(os.environ["TOPOLOGY_RECORD"])
assert platform.system() == "Linux" and platform.machine() == "aarch64"
assert git(host,"rev-parse","--is-shallow-repository") == "false"
env = {name:value for name,value in os.environ.items() if not name.startswith(("TRURETURING_","STRATALINT_","MAKEFLAGS","MFLAGS"))}
env.update(SCRIBE_DOTNET=str(Path(shutil.which("dotnet")).resolve()),
           MISE_ACTIVATE_AGGRESSIVE="1", MISE_CEILING_PATHS=str(host.parent),
           MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_YES="1",
           STRATALINT_CACHE_WRITES="false", PYTHONDONTWRITEBYTECODE="1",
           MISE_DATA_DIR=str(result.with_name("topology-mise-data")),
           MSBUILDDISABLENODEREUSE="1", DOTNET_CLI_USE_MSBUILD_SERVER="0",
           DOTNET_EnableDiagnostics="0",
           TOPOLOGY_ARCHIVE_CACHE=str(result.with_name("verified-topology-archives")))
rows = {}
failures = {}
for case, refs in record["fixtures"].items():
    assert git(host,"rev-parse",refs["base"]+"^") == refs["parent"] == record["refs"][case]
    assert git(host,"rev-parse",refs["head"]+"^") == refs["base"]
    assert git(host,"diff","--name-only",refs["base"],refs["head"]) == ".gitignore"
    subprocess.run(["git","switch","--quiet","--detach",refs["head"]],cwd=host,check=True)
    actual = result/case
    try:
        run(host,env,actual,refs,case,record["engineering_inventory_sha256"])
        caller = record["previous_caller"] if case == "previous-caller" else record["caller"]
        version = caller["tag"].partition("-v")[2]
        rows[case] = validate(actual,refs,git(host,"rev-parse","HEAD^{tree}"),version,case)
        print(case, rows[case]["exit"], [(r["check"],r["raw_exit"]) for r in rows[case]["checks"]],flush=True)
    except (AssertionError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        failures[case] = repr(exc)
        print(case, failures[case], flush=True)
    finally:
        for relative in ("tools","build/tools-releases"):
            path = host/relative
            if os.path.lexists(path):
                path.rename(result.parent/(case+"-"+relative.replace("/","-")))
write(result/"results.json",rows)
if failures:
    write(result/"failures.json",failures)
    raise SystemExit(1)
