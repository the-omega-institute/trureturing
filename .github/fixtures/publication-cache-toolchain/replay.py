"""Exercise the guarded Lean toolchain invocation from cache publication verification."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import yaml

root = Path.cwd()
scratch = Path(os.environ["RUNNER_TEMP"])
directory = scratch/"publication-cache-toolchain"
directory.mkdir()
base = os.environ["PUBLICATION_BASE"]
candidate = os.environ["PUBLICATION_CANDIDATE"]
workflow = ".github/workflows/ci-publication-verify.yml"
pin = "Meta/analysis-toolchain/mise.toml"
def git(w,*args):return subprocess.check_output(["git",*args],cwd=w,text=True).strip()
assert platform.machine()=="aarch64" and git(root,"rev-parse","HEAD")==candidate
assert git(root,"rev-parse","HEAD^")==base and git(root,"diff","--name-only",base,candidate)==workflow
subprocess.run(["make","install-tools"],cwd=root,check=True)
clean=scratch/"publication-clean"
git(root,"worktree","add","--detach",str(clean),candidate)
(clean/"Meta/tools-release.json").unlink()
assert not (clean/"tools").exists()
spec={}
for mode,commit in [("original",base),("candidate",candidate),("rollback",base)]:
    job=yaml.safe_load(git(root,"show",commit+":"+workflow))["jobs"]["cache"]
    assert job["runs-on"]=="ubuntu-24.04-arm" and "workflow_dispatch" in job["if"]
    steps=job["steps"]
    idx,=[i for i,s in enumerate(steps) if 'lean-toolchain --github-path "$GITHUB_PATH"' in s.get("run","")]
    step=steps[idx]
    assert step["if"]=="steps.entry.outputs.hit == 'true'" and steps[idx-1]["id"]=="elan"
    entry,=[s for s in steps[:idx] if s.get("id")=="entry"]
    patterns=entry["env"]["CI_HIT_PATHS"].splitlines()
    assert (pin in patterns)==(mode=="candidate")
    assert any(s.get("uses","").startswith("jdx/mise-action@") for s in steps[:idx])
    spec[mode]=step
assert spec["original"]==spec["rollback"]
values=[]
for mode in spec:
    for w in (root,clean):
        toolchain=w/"lean-toolchain"
        before=toolchain.read_bytes()
        for case in (("valid","empty","missing") if w==root else ("valid",)):
            tag=mode+"-"+("full" if w==root else "retired")+"-"+case
            path=directory/(tag+".path")
            try:
                if case=="empty": toolchain.write_bytes(b"")
                if case=="missing": toolchain.unlink()
                child=dict(os.environ,GITHUB_WORKSPACE=str(w),GITHUB_PATH=str(path),MISE_TRUSTED_CONFIG_PATHS=str(w),**spec[mode].get("env",{}))
                r=subprocess.run(["bash","-e","-o","pipefail","-c",spec[mode]["run"]],cwd=w,env=child,capture_output=True)
                for name in ("stdout","stderr"):(directory/(tag+"."+name)).write_bytes(getattr(r,name))
                row=dict(mode=mode,case=case,bundled=w==root,exit=r.returncode,path=path.read_text().splitlines() if path.is_file() else [],lake=[l for l in r.stdout.decode().splitlines() if l.startswith("Lake version")])
                values.append(row)
                (directory/"results.json").write_text(json.dumps(values,indent=2)+"\n")
                print(json.dumps(row),flush=True)
            finally:
                if case!="valid":toolchain.write_bytes(before)
def row(mode,bundled,case):
    v,=[x for x in values if x["mode"]==mode and x["bundled"]==bundled and x["case"]==case]
    return (v["exit"],v["path"],v["lake"])
for case in ("valid","empty","missing"):
    actual=row("original",True,case)
    assert actual==row("candidate",True,case)==row("rollback",True,case)
    assert actual[0]==(0 if case=="valid" else 1)
    if case=="valid":assert len(actual[1])==len(actual[2])==1
assert row("candidate",False,"valid")==row("original",True,"valid")
assert row("original",False,"valid")==row("rollback",False,"valid")== (127,[],[])
assert not any((clean/p).exists() for p in ("tools","Meta/tools-release.json","build/tools-releases"))
