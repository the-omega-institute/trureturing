import hashlib
import json
import os
from pathlib import Path
import subprocess
import yaml
env=os.environ.copy()
root=Path.cwd()
out=Path(env["RUNNER_TEMP"])/"omega-header-toolchain"
out.mkdir()
base=env["OMEGA_HEADER_BASE"]
candidate=env["OMEGA_HEADER_CANDIDATE"]
outer=root/".github/workflows/ci-current.yml"
manifest=out/"changed-paths"
manifest.write_bytes(b"D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.lean\0")
def call(args,**kwargs):
    return subprocess.check_output(args,text=True,**kwargs).strip()
assert call(["git","rev-parse","HEAD^"])==base and call(["git","rev-parse","HEAD"])==candidate
assert call(["git","diff","--name-only",base,candidate])==".github/workflows/ci-current.yml"
subprocess.run(["make","install-tools"],check=True)
records=[]
for mode,sha in [("original",base),("candidate",candidate),("rollback",base)]:
    subprocess.run(["git","switch","--detach",sha],check=True)
    steps=yaml.safe_load(outer.read_text())["jobs"]["source"]["steps"]
    step,=[s for s in steps if s.get("id")=="omega_toolchain"]
    assert "steps.omega_headers.outputs.activation == 'headers'" in step["if"]
    activation=call(["/usr/bin/python3","-B",".github/scripts/omega-consumer.py","--activation","--changed",manifest])
    assert activation=="headers",activation
    probe=root/"lean-toolchain"
    original=probe.read_bytes()
    for case in ["valid","empty","missing"]:
        path=out/(mode+"-"+case+".path")
        try:
            if case=="empty":probe.write_bytes(b"")
            if case=="missing":probe.unlink()
            child=dict(env,GITHUB_WORKSPACE=str(root),GITHUB_PATH=str(path),**step.get("env",{}))
            p=subprocess.run(["bash","-e","-o","pipefail","-c",step["run"]],env=child,capture_output=True)
            for field in ["stderr","stdout"]:(out/(mode+"-"+case+"."+field)).write_bytes(getattr(p,field))
            value=dict(mode=mode,sha=sha,case=case,activation=activation,exit=p.returncode,path=path.read_text().splitlines() if path.exists() else [],lake=[line for line in p.stdout.decode().splitlines() if line.startswith("Lake version")])
            records.append(value)
            (out/"results.json").write_text(json.dumps(records,indent=2)+"\n")
            print(json.dumps(value),flush=True)
        finally:
            if case!="valid":probe.write_bytes(original)
assert not call(["git","status","--porcelain"])
for i in range(3):
    first=records[i]
    keys=["exit","path","lake","activation","case"]
    assert all(all(row[k]==first[k] for k in keys) for row in [records[i+3],records[i+6]]),(i,records)
    if i==0:assert first["exit"]==0 and len(first["lake"])==1 and len(first["path"])==1,first
    else:assert first["exit"] and not first["path"],first
