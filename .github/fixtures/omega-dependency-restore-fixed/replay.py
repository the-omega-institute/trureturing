"""Run both Omega cache handoffs including the actual Reg Lake probe."""
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path

import yaml

work=Path.cwd()
if len(sys.argv)>1:
    d=Path(sys.argv[1]).resolve();out=d/"mac";inputs=json.loads((d/"candidate.json").read_bytes())
else:
    out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
    inputs={k:os.environ["TEST_HOST_"+v] for k,v in (("base","BASE"),("head","CANDIDATE"),("rollback","ROLLBACK"))}
out.mkdir(parents=True,exist_ok=True)
def git(*args):
    return subprocess.check_output(["git",*args],text=True).strip()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None
def read(p):
    return json.loads(p.read_bytes()) if p.is_file() else None
env=os.environ|dict(GITHUB_WORKSPACE=str(work),MISE_CEILING_PATHS=str(work.parent),MISE_TRUSTED_CONFIG_PATHS=str(work),
    PYTHONDONTWRITEBYTECODE="1",STRATALINT_CACHE_CHECKED_OUT_SHA=inputs["head"])
if len(sys.argv)>1:
    env.update(GITHUB_RUN_ID="117",GITHUB_RUN_ATTEMPT="2",GITHUB_REF="refs/heads/integration-omega-dependency-restore")
    for vn,folder in (("MISE_DATA_DIR","mise-data"),("MISE_CACHE_DIR","mise-cache"),("MISE_STATE_DIR","mise-state")):
        env[vn]=str(d.parent/"frozen-retirement"/folder)
manifest=read(work/"lake-manifest.json")
mathlib,=[p["rev"] for p in manifest["packages"] if p["name"]=="mathlib"]
arch={"aarch64":"arm64","x86_64":"x64"}.get(platform.machine(),platform.machine())
key=f"lean-dependency-v4-{mathlib}-{platform.system().lower()}-{arch}-12-1"
packages=work/".lake/packages"
assert (packages/"leanInspectorInterface/.git").exists()
def step(rev,file,job):
    doc=yaml.safe_load(git("show",rev+":"+file))
    s,=[s for s in doc["jobs"][job]["steps"] if s.get("id")=="lean_seeds"]
    assert s["run"].strip().endswith("lake -d Reg env true")
    return s
rows=[]
stamp=work/".lake/.stratalint-lean-cache-stamp.json"
record=work/"build/lean-cache/dependency-restored.json"
marker=packages/".stratalint-actions-inputs.json"
reg=work/"Reg/lakefile.toml"
original_reg=reg.read_bytes()
saved={p:(p.read_bytes() if p.is_file() else None) for p in (stamp,record,marker)}
try:
    for file,job in [(".github/workflows/ci-current.yml","omega-plan"),(".github/workflows/ci-omega-batch.yml","omega-batch")]:
        modes={k:step(inputs[k],file,job) for k in ("base","head","rollback")}
        assert modes["base"]==modes["rollback"]
        assert set(modes["head"]["env"])-set(modes["base"]["env"])=={"MISE_ACTIVATE_AGGRESSIVE"}
        for case,outcome,damaged in [("restored","success",False),("skipped","skipped",False),("bad-outcome","unrecognized",False),("invalid-reg","success",True)]:
            matched=key if outcome=="success" else ""
            comparisons=[]
            for mode,s in modes.items():
                stamp.unlink(missing_ok=True);record.unlink(missing_ok=True)
                marker.write_text(json.dumps({"inputs_sha256":"fa"*32}))
                reg.write_bytes(b"invalid = [\n" if damaged else original_reg)
                log=out/(job+"-"+case+"-"+mode);log.mkdir(exist_ok=True)
                vars=env|dict(GITHUB_JOB=job,DEPENDENCY_KEY=matched,DEPENDENCY_OUTCOME=outcome,GITHUB_ENV=str(log/"env"))
                if mode=="head": vars["MISE_ACTIVATE_AGGRESSIVE"]="1"
                (log/"env").write_text("")
                result=subprocess.run(["bash","-eo","pipefail","-c",s["run"]],env=vars,capture_output=True)
                (log/"stdout").write_bytes(result.stdout);(log/"stderr").write_bytes(result.stderr)
                receipts=[json.loads(v.split(b" ",1)[1]) for v in result.stdout.splitlines() if v.startswith(b"LEAN_ACTIONS_CACHE ")]
                row=dict(exit=result.returncode,receipts=receipts,stamp=read(stamp),record=read(record),env=(log/"env").read_text(),
                         interface=git("-C",str(packages/"leanInspectorInterface"),"rev-parse","HEAD"))
                (log/"observation.json").write_text(json.dumps(row,indent=2)+"\n")
                assert bool(result.returncode)==(case in ("bad-outcome","invalid-reg")),(job,case,mode,row,result.stderr[-1600:])
                assert len(receipts)==int(case!="bad-outcome"),row
                if receipts:assert receipts[0]["status"]==("miss" if case=="skipped" else "restored")
                comparisons.append(row)
                rows.append({"job":job,"case":case,"mode":mode,**row})
            assert comparisons[0]==comparisons[1]==comparisons[2],(job,case,comparisons)
            print(job,case,flush=True)
finally:
    reg.write_bytes(original_reg)
    for path,previous in saved.items():
        if previous is None:path.unlink(missing_ok=True)
        else:path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(previous)
(out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
