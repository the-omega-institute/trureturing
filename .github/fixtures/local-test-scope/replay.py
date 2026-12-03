"""Exercise the actual host Make entry on a historical Blueprint input."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

source = Path("Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs")
directory = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
directory.mkdir(exist_ok=True)
base = os.environ["TEST_HOST_BASE"]
candidate = os.environ["TEST_HOST_CANDIDATE"]
def git(*args):
    return subprocess.check_output(["git", *args]).strip()
def digest(data):
    return hashlib.sha256(data).hexdigest()
def write(name, raw):
    (directory / name).write_bytes(raw)
def select():
    assert git("rev-parse", "HEAD").decode() == candidate
    assert git("rev-parse", "HEAD^").decode() == base
    assert git("diff", "--name-only", base, candidate) == b"Makefile"
    subprocess.run(["make","install-tools"], check=True)
    subprocess.run(["make","-C","tools","dotnet","DOTNET_PROJECT=tools/StrataLint.Cli/StrataLint.Cli.csproj"], check=True)
    paths = directory / "paths"
    paths.write_bytes(os.fsencode(source) + b"\0")
    scope = directory / "scope.json"
    subprocess.run(["python3","tools/scripts/workflow/ci_pr_lean.py",paths,"--base",base,"--write-plan",scope], check=True)
    planned = json.loads(scope.read_bytes())
    assert planned["targets"] and str(source) in planned["paths"], planned

def select_compilers():
    paths=directory / "paths"
    scope=directory / "scope.json"
    with (directory / "cache-targets.txt").open("wb") as stream:
        subprocess.run(["python3","tools/scripts/workflow/ci_pr_lean.py",paths,"--cache-targets","--read-plan",scope], check=True,stdout=stream)

def exercise():
    records = []
    for mode,revision in [("original",base),("candidate",candidate),("rollback",base)]:
        subprocess.run(["git","switch","--detach",revision],check=True)
        assert not git("status","--porcelain")
        prior = source.read_bytes()
        try:
            source.write_bytes(prior + b"\n")
            changed = git("diff","--name-only")
            assert changed.decode() == str(source)
            print("Exercising",mode,flush=True)
            with (directory / f"{mode}.stdout").open("wb") as out, (directory / f"{mode}.stderr").open("wb") as err:
                result = subprocess.run(["make","test","BASE=HEAD"],stdout=out,stderr=err)
            output=(directory/f"{mode}.stdout").read_bytes().splitlines()
            checks=[]
            stages=[]
            plans=[]
            for line in output:
                if line.startswith(b"CI_PR_LEAN "): plans.append(line.decode())
                if line.startswith(b"LEAN_INSPECTOR_STAGE "):
                    stage=json.loads(line.removeprefix(b"LEAN_INSPECTOR_STAGE "))
                    stages.append([stage["phase"],stage["status"]])
                if line.startswith(b"{"):
                    row=json.loads(line)
                    if "executed" in row:
                        checks.append(digest(json.dumps(row,sort_keys=True,separators=(",",":")).encode()))
            records.append(dict(mode=mode,revision=revision,exit=result.returncode,input=digest(source.read_bytes()),plans=plans,stages=stages,admission=checks))
            write("results.json",json.dumps(records,indent=2).encode())
            print(json.dumps(records[-1]),flush=True)
            if result.returncode:
                print((directory/f"{mode}.stderr").read_text(errors="replace")[-3500:],flush=True)
        finally: source.write_bytes(prior)
    first=records[0]
    assert first["exit"]==0 and first["admission"] and first["plans"] and "report_targets=0 " not in first["plans"][0], first
    assert first["stages"]==[["prepare","passed"],["report","passed"]],first
    assert all({k:v for k,v in row.items() if k not in ("mode","revision")}=={k:v for k,v in first.items() if k not in ("mode","revision")} for row in records),records
if sys.argv[1]=="select": select()
elif sys.argv[1]=="compilers": select_compilers()
elif sys.argv[1]=="exercise": exercise()
else: raise SystemExit(2)
