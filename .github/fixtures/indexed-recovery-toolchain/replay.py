"""Exercise the actual indexed recovery job's toolchain and its first Reg consumer."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import yaml

root = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "indexed-recovery-toolchain"
out.mkdir(parents=True,exist_ok=True)
base,head = os.environ["INDEXED_BASE"],os.environ["INDEXED_HEAD"]
wf = ".github/workflows/ci-publication-verify.yml"
def git(*args):
    return subprocess.check_output(["git",*args],cwd=root,text=True).strip()
assert git("rev-parse","HEAD") == head and git("rev-parse","HEAD^") == base
assert git("diff","--name-only",base,head) == wf
def job_at(sha):
    return yaml.safe_load(git("show",sha+":"+wf))["jobs"]["indexed-consumer"]
old,selected = job_at(base),job_at(head)
assert old["strategy"]["matrix"]["restore"] == ["full","scoped"]
assert old["needs"] == "cache" and "needs.cache.outputs.indexed-tag != ''" in old["if"]
def route(job):
    return next(i for i,s in enumerate(job["steps"]) if 'lean-toolchain --github-path "$GITHUB_PATH"' in s.get("run",""))
i,j=route(old),route(selected)
assert j==i+1 and old["steps"][i+1:]==selected["steps"][j+1:]
assert old["steps"][:i]==selected["steps"][:i]
assert {k:v for k,v in old.items() if k!="steps"}=={k:v for k,v in selected.items() if k!="steps"}
reg=old["steps"][i+1]
assert reg["run"]=="lake -d Reg env true" and "reg-interface.toml" in reg["if"]
setup=selected["steps"][j-1]
assert setup["with"]["working_directory"]=="Meta/analysis-toolchain"
assert old["steps"][i-1]["run"]=="python3 .github/scripts/install-tools.py"
env=dict(os.environ, GITHUB_WORKSPACE=str(root),MISE_TRUSTED_CONFIG_PATHS=str(root))
def shell(script,cwd,env):
    return subprocess.run(["bash","-eo","pipefail","-c",script],cwd=cwd,env=env,capture_output=True)
# Execute the original registry/tool setup before all ordinary input trials.
reg_setup,=[s for s in old["steps"] if s.get("env",{}).get("MISE_OVERRIDE_CONFIG_FILENAMES")=="reg-interface.toml"]
reg_env={k:v.replace("${{ github.workspace }}",str(root)) for k,v in reg_setup["env"].items()}
subprocess.run(["mise","-C",reg_setup["with"]["working_directory"],"install"],cwd=root,env={**env,**reg_env},check=True)
subprocess.run(["python3",".github/scripts/install-tools.py"],cwd=root,env=env,check=True)
pin=json.loads((root/"Meta/tools-release.json").read_bytes())
assert (root/"tools/.release-sha256").read_text().strip()==pin["sha256"]
clean=out/"unbundled"
if not clean.exists():
    git("worktree","add","--quiet","--detach",str(clean),head)
    (clean/"Meta/tools-release.json").unlink()
assert all(not (clean/p).exists() for p in ("Meta/tools-release.json","tools","build/tools-releases"))
values=[]
for mode,job,idx in [("old",old,i),("new",selected,j),("rollback",old,i)]:
    step=job["steps"][idx]
    for matrix in old["strategy"]["matrix"]["restore"]:
        for case in ("valid","empty","missing","without-lock"):
            w=clean if case=="without-lock" else root
            ef={**env,**step.get("env",{}),"GITHUB_WORKSPACE":str(w),"RESTORE":matrix,"MISE_TRUSTED_CONFIG_PATHS":str(w)}
            path=out/(mode+"-"+matrix+"-"+case+".path")
            path.unlink(missing_ok=True)
            ef["GITHUB_PATH"]=str(path)
            tool=w/"lean-toolchain"
            raw=tool.read_bytes()
            try:
                if case=="empty":tool.write_bytes(b"")
                if case=="missing":tool.unlink()
                child=shell(step["run"],w,ef)
                log=out/(mode+"-"+matrix+"-"+case)
                log.with_suffix(".stdout").write_bytes(child.stdout)
                log.with_suffix(".stderr").write_bytes(child.stderr)
                paths=path.read_text().splitlines() if path.exists() else []
                lake=[line for line in child.stdout.decode().splitlines() if line.startswith("Lake version")]
                result=dict(mode=mode,matrix=matrix,case=case,exit=child.returncode,path=paths,lake=lake)
                if case=="valid":
                    assert len(paths)==len(lake)==1,(result,child.stderr[-900:])
                    resolved=shell(reg["run"],w,{**ef,"PATH":os.pathsep.join(paths+[ef["PATH"]])})
                    log.with_suffix(".reg.stdout").write_bytes(resolved.stdout)
                    log.with_suffix(".reg.stderr").write_bytes(resolved.stderr)
                    result["reg_exit"]=resolved.returncode
                    assert resolved.returncode==0,(result,resolved.stderr[-1300:])
            finally:
                tool.write_bytes(raw)
            values.append(result)
            (out/"results.json").write_text(json.dumps(values,indent=2)+"\n")
            print(result,flush=True)
for i in range(8):
    a,b,c=[{k:v for k,v in values[i+n].items() if k!="mode"} for n in (0,8,16)]
    if a["case"]=="without-lock":
        assert a==c and a["exit"]==127 and not a["path"] and b["exit"]==0
        assert b["lake"]==values[i-3]["lake"] and b["path"]==values[i-3]["path"]
    else:
        assert a==b==c and a["exit"]==(0 if a["case"]=="valid" else 1)
assert git("status","--porcelain")==""
