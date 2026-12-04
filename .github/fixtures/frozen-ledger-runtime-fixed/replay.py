"""Run the normal frozen-refresh recipe on three fixed host revisions."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

if len(sys.argv)==1:
    host=Path.cwd()
    out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
    revisions=[os.environ[k] for k in ("TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK")]
else:
    host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();revisions=sys.argv[3:6]
out.mkdir(exist_ok=True,parents=True)
module="D5/S3/ConceptDynamics/InformationEscapeHierarchy/StructuralArena.lean"
state_dir=host/"Golden/Frozen/state";record=state_dir/(module+".json")
backup=host/"build/frozen-ledger-source-comparison/original-state"
backup.parent.mkdir(exist_ok=True,parents=True)
def git(*args):return subprocess.check_output(["git",*args],cwd=host)
def oid(*args):return git(*args).decode().strip()
def sha(data):return hashlib.sha256(data).hexdigest()
def encode(value):return (json.dumps(value,ensure_ascii=False,separators=(",",":"))+"\n").encode()
def save(path,payload):
    tmp=path.with_suffix(".part");tmp.write_text(json.dumps(payload,indent=2)+"\n");tmp.replace(path)
assert oid("rev-parse",revisions[1]+"^")==revisions[0] and oid("diff","--name-only",*revisions[1:])=="Meta/frozen-refresh/mise.toml"
if backup.exists():
    assert backup.is_dir() and (backup/(module+".json")).read_bytes()==git("show", "HEAD:Golden/Frozen/state/"+module+".json")
    if state_dir.exists():state_dir.rename(backup.parent/("interrupted-"+str(os.getpid())))
    backup.rename(state_dir)
assert not oid("status","--porcelain")
shim=out/"observe";shim.mkdir(exist_ok=True)
dotnet=shim/"dotnet"
dotnet.write_text("""#!/usr/bin/env python3
import os
from pathlib import Path
import shutil
import sys
with (Path(os.environ['FROZEN_RESULT'])/'dotnet.jsonl').open('a') as stream:
    import json
    print(json.dumps(sys.argv[1:]), file=stream)
if 'ledger-align' in sys.argv:
    path=Path(sys.argv[sys.argv.index('--candidate-lean-report')+1])
    capture=Path(os.environ['FROZEN_RESULT'])
    for suffix in ('','.sha256','.input.attestation','.materials.zip','.provenance.json'):
        shutil.copyfile(str(path)+suffix,capture/('report.json'+suffix))
os.execv(os.environ['FROZEN_REAL_DOTNET'],[os.environ['FROZEN_REAL_DOTNET'],*sys.argv[1:]])
""")
dotnet.chmod(0o755)
env=os.environ|dict(PATH=str(shim)+os.pathsep+os.environ["PATH"],FROZEN_REAL_DOTNET=str(Path(shutil.which("dotnet")).resolve()),
    MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),
    MSBUILDDISABLENODEREUSE="1",DOTNET_CLI_USE_MSBUILD_SERVER="0",UseSharedCompilation="false",
    STRATALINT_ACCEPT_COLD_BUILD="1",STRATALINT_CACHE_WRITES="false",DOTNET_EnableDiagnostics="0")
for obsolete in ("STRATALINT_FROZEN_REFRESH_MEASURER","TRURETURING_FROZEN_INTERFACE_INVENTORY","STRATALINT_REPORT_FACT_SELECTION","STRATALINT_SCOPED_REPORT_DRIVER"):env.pop(obsolete,None)
if sys.platform=="darwin":
    for key,name in [("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")]:
        env[key]=str(out.parent.parent.parent/"frozen-retirement"/name)
should_trace=False
rows=[]
for mode,revision in zip(("original","candidate","rollback"),revisions,strict=True):
    git("switch","--quiet","--detach",revision)
    original=json.loads(record.read_bytes())
    fields=("libraries","axioms","strict_omega")
    seed={"statement_id":original["statement_id"],"declarations":[{k:v for k,v in d.items() if k not in fields} for d in original["declarations"]]}
    assert len(seed["declarations"])==76
    source=encode(seed);want=encode(seed|{"statement_id":"sha256:"+"0"*64})
    state_dir.rename(backup)
    try:
        record.parent.mkdir(parents=True)
        for name,expected_exit,signature in [("refresh",0,"FROZEN_REFRESH_OK selectors=1"),("repeat",0,"FROZEN_REFRESH_OK selectors=1"),
                ("wrong-pin",2,"pin or declaration inventory does not match"),("invalid-member",2,"FROZEN_REFRESH_INVALID state path"),
                ("empty",0,"FROZEN_REFRESH_OK selectors=0")]:
            dest=out/(mode+"-"+name);dest.mkdir(exist_ok=True)
            if name=="refresh":record.write_bytes(source)
            elif name=="wrong-pin":record.write_bytes(want)
            elif name=="invalid-member":(state_dir/"Bad.lean.json").symlink_to(record)
            elif name=="empty":
                (state_dir/"Bad.lean.json").unlink();record.unlink()
            (dest/"dotnet.jsonl").unlink(missing_ok=True)
            before=record.stat().st_mtime_ns if record.exists() else None
            args=["make","frozen-refresh"]
            trace=dest/"execve.log"
            if should_trace and name=="refresh":args=["strace","-f","-qq","-e","trace=execve","-s","360","-o",str(trace),*args]
            with (dest/"make.log").open("wb") as log:
                proc=subprocess.run(args,cwd=host,env=env|{"FROZEN_RESULT":str(dest)},stdout=log,stderr=subprocess.STDOUT)
            logs=(dest/"make.log").read_text(errors="replace")
            assert proc.returncode==expected_exit and signature in logs,(mode,name,proc.returncode,logs[-1500:])
            calls_file=dest/"dotnet.jsonl"
            calls=[json.loads(line) for line in calls_file.read_text().splitlines()] if calls_file.is_file() else []
            builds=[a for a in calls if a[:2]==["build","tools/StrataLint.Cli/StrataLint.Cli.csproj"]]
            align=[a for a in calls if "ledger-align" in a]
            heavy=name in ("refresh","repeat","wrong-pin")
            assert len(builds)==int(heavy and mode!="candidate") and len(align)==int(heavy), (mode,name,calls)
            if align:
                dll=Path(align[0][0])
                if mode=="candidate":
                    assert dll.is_absolute() and tuple(dll.parts[-2:])==("managed","StrataLint.dll") and not dll.is_relative_to(host),dll
                else:assert str(dll)=="tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll",dll
            state=record.read_bytes() if record.exists() else None
            if name=="refresh":
                valid=state
                current=json.loads(valid)
                assert current["statement_id"]==seed["statement_id"] and [{k:v for k,v in d.items() if k not in fields} for d in current["declarations"]]==seed["declarations"]
                assert sha(valid)=="546f265cd128706b75ab3f508439e8ccb6e5640b09a8a9d4d157a1446cc61670"
                (dest/"state.json").write_bytes(valid)
            elif name=="repeat":assert state==valid and record.stat().st_mtime_ns==before
            elif name=="wrong-pin":assert state==want and record.stat().st_mtime_ns==before
            report=dest/"report.json"
            if name in ("refresh","repeat","wrong-pin"):
                digest=sha(report.read_bytes())
                assert report.with_suffix(".json.sha256").read_text().split()[0]==digest
            else:assert not report.exists()
            row=dict(mode=mode,revision=revision,case=name,exit=proc.returncode,state=sha(state) if state is not None else None,
                     report=sha(report.read_bytes()) if report.exists() else None,
                     declarations=len(seed["declarations"]),source=sha(source))
            rows.append(row);save(dest/"receipt.json",row);print(mode,name,row["exit"],row["state"],flush=True)
    finally:
        state_dir.rename(backup.parent/("fixture-"+mode+"-"+str(os.getpid())))
        backup.rename(state_dir)
    assert not oid("status","--porcelain")
git("switch","--quiet","--detach",revisions[0])
for case in ["refresh","repeat","wrong-pin","invalid-member","empty"]:
    comparable=[{k:v for k,v in row.items() if k not in ("revision","mode")} for row in rows if row["case"]==case]
    assert comparable[0]==comparable[1]==comparable[2],comparable
save(out/"results.json",rows)
