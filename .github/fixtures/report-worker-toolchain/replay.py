"""Run the report worker's selected toolchain steps using separate source, workflow and owner checkouts."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import yaml

repo=Path.cwd()
temp=Path(os.environ["RUNNER_TEMP"])
out=temp/"report-worker-toolchain"
out.mkdir(parents=True,exist_ok=True)
base=os.environ["WORKER_BASE"]
head=os.environ["WORKER_HEAD"]
hist=os.environ["WORKER_HISTORICAL"]
workflow=".github/workflows/report-release-publish.yml"
profile="Meta/analysis-toolchain/mise.toml"

def git(root,*args,**kw):
    return subprocess.check_output(["git","-C",root,*args],text=True,**kw).strip()

def checkout(path,rev,patterns=None):
    path.parent.mkdir(parents=True,exist_ok=True)
    if not path.exists():
        git(repo,"worktree","add","--quiet","--detach","--no-checkout",str(path),rev)
    if patterns is not None:
        git(path,"sparse-checkout","set","--no-cone","--stdin",input=patterns+"\n")
    git(path,"checkout","--quiet","--detach",rev)
    assert git(path,"rev-parse","HEAD")==rev

def job(rev):
    return yaml.safe_load(git(repo,"show",rev+":"+workflow))["jobs"]["worker"]

def one(steps,predicate):
    step,=[s for s in steps if predicate(s)]
    return step

assert git(repo,"diff","--name-only",base,head)==workflow
if subprocess.run(["git","cat-file","-e",hist+"^{commit}"],cwd=repo,stderr=subprocess.DEVNULL).returncode:
    git(repo,"fetch","--no-write-fetch-head","--no-tags","--refmap=","origin",hist)
old=job(base)
new=job(head)
assert {k:v for k,v in old.items() if k!="steps"}=={k:v for k,v in new.items() if k!="steps"}
assert new["permissions"]=={"actions":"read","contents":"write"}
assert all(word in new["if"] for word in ("github.ref_protected","github-actions[bot]","github.run_attempt == 1"))
before,after=old["steps"],new["steps"]
route=lambda s:"lean-toolchain --github-path" in s.get("run","")
original=one(before,route)
candidate=one(after,route)
oldindex=before.index(original)
newindex=after.index(candidate)
assert oldindex+2==newindex and before[:oldindex]==after[:newindex-2] and before[oldindex+1:]==after[newindex+1:]
config,install=after[newindex-2:newindex]
assert config["with"]["ref"]=="${{ github.workflow_sha }}" and config["with"]["sparse-checkout"]=="/"+profile
assert install["with"]["working_directory"]==config["with"]["path"]+"/Meta/analysis-toolchain"
source_step=one(before,lambda s:s.get("name")=="Check out the verified report source")
owner_step=one(before,lambda s:s.get("with",{}).get("path")=="report-workflow")
reg_step=one(before,lambda s:s.get("with",{}).get("path")=="reg-interface-workflow")
assert source_step["with"]["ref"]=="${{ inputs.source }}"
assert owner_step["with"]["ref"]=="${{ steps.owner.outputs.workflow_sha }}"
assert reg_step["with"]["ref"]=="${{ github.workflow_sha }}"
assert before.index(one(before,lambda s:s.get("id")=="owner"))<before.index(source_step)
source_setup=one(before,lambda s:s.get("name")=="Install the pinned report build tools")["run"]
keys=one(before,lambda s:s.get("id")=="keys")
transport=before[oldindex+1]
reg=before[oldindex+2]
assert transport["run"].endswith("install-release-tools.sh --transport-only") and reg["run"]=="lake -d Reg env true"

def execute(label,root,env,command,required=True):
    result=subprocess.run(["bash","-e","-o","pipefail","-c",command],cwd=root,env=env,capture_output=True)
    for stream in ("stdout","stderr"):
        (out/(label+"."+stream)).write_bytes(getattr(result,stream))
    if required and result.returncode:
        raise RuntimeError((label,result.returncode,result.stderr.decode(errors="replace")[-1500:]))
    return result

def tool(label,root,env,cfg):
    cfgdir=cfg.parent
    return execute(label,root,dict(env,MISE_OVERRIDE_CONFIG_FILENAMES=cfg.name,MISE_CEILING_PATHS=str(cfgdir.parent)),
                   'mise -C "$TRURETURING_REG_CONFIG_DIR" install')

contexts=[]
rows=[]
for context,source_sha,owner_sha in [("current",base,base),("previous-source",hist,base),("previous-owner",base,hist)]:
    root=temp/("worker-source-"+context)
    checkout(root,source_sha)
    owner=root/owner_step["with"]["path"]
    checkout(owner,owner_sha,owner_step["with"]["sparse-checkout"])
    regdir=root/reg_step["with"]["path"]/".config/mise/conf.d"
    has_reg=(root/".config/mise/conf.d/reg-interface.toml").is_file()
    has_key=(root/"Meta/publication-dependency-cache/mise.toml").is_file()
    for mode,rev,step in [("original",base,original),("candidate",head,candidate),("rollback",base,original)]:
        tag=context+"-"+mode
        environment=dict(os.environ,GITHUB_WORKSPACE=str(root),MISE_TRUSTED_CONFIG_PATHS=str(root),TRURETURING_REG_CONFIG_DIR=str(regdir))
        if has_reg:
            checkout(root/reg_step["with"]["path"],rev,reg_step["with"]["sparse-checkout"])
            tool(tag+"-reg-tool",root,environment,regdir/"reg-interface.toml")
        execute(tag+"-source-setup",root,environment,source_setup)
        release=json.loads((root/"Meta/tools-release.json").read_bytes())
        assert (root/"tools/.release-sha256").read_text().strip()==release["sha256"]
        key_env=dict(environment,GITHUB_OUTPUT=str(out/(tag+".keys")),HISTORICAL_SOURCE=str(source_sha!=rev and not has_key).lower(),MISE_ACTIVATE_AGGRESSIVE="1")
        Path(key_env["GITHUB_OUTPUT"]).unlink(missing_ok=True)
        execute(tag+"-keys",root,key_env,keys["run"])
        matches=[l.split("=",1)[1] for l in Path(key_env["GITHUB_OUTPUT"]).read_text().splitlines() if l.startswith("elan_key=")]
        assert len(matches)==1 and matches[0]
        control=root/config["with"]["path"]
        if mode=="candidate":
            checkout(control,rev,config["with"]["sparse-checkout"])
            assert git(control,"ls-files","-t",profile).startswith("H ")
            execute(tag+"-install",root,environment,"mise -C "+install["with"]["working_directory"]+" install "+install["with"]["install_args"])
        elif control.exists():
            git(repo,"worktree","remove","--force",str(control))
        lean=root/"lean-toolchain"
        expected_pin=lean.read_bytes()
        script=root/"tools/scripts/workflow/install-lean-toolchain.sh"
        backup=out/(tag+"-moved")
        for case in ("valid","empty","absent","without-script"):
            label=tag+"-"+case
            pathfile=out/(label+".path")
            pathfile.unlink(missing_ok=True)
            try:
                if case=="empty": lean.write_bytes(b"")
                if case=="absent": lean.unlink()
                if case=="without-script": script.rename(backup)
                env=dict(environment,**step.get("env",{}),GITHUB_PATH=str(pathfile))
                result=execute(label,root,env,step["run"],False)
                paths=pathfile.read_text().splitlines() if pathfile.exists() else []
                lake=[s for s in result.stdout.decode().splitlines() if s.startswith("Lake version")]
                expected=0 if case=="valid" or (case=="without-script" and mode=="candidate") else (127 if case=="without-script" else 1)
                assert result.returncode==expected and len(paths)==len(lake)==int(expected==0),(label,result.returncode)
                row=dict(context=context,mode=mode,case=case,exit=expected,lake=lake,path=paths)
                if case=="valid":
                    nextenv=dict(environment,PATH=paths[0]+os.pathsep+os.environ["PATH"])
                    assert (owner/".github/scripts/install-release-tools.sh").is_file()
                    execute(tag+"-transport",root,nextenv,transport["run"])
                    row["transport_exit"]=0
                    if has_reg:
                        execute(tag+"-reg",root,nextenv,reg["run"])
                        row["reg_exit"]=0
                rows.append(row)
            finally:
                if case in ("empty","absent"): lean.write_bytes(expected_pin)
                if backup.exists(): backup.rename(script)
        contexts.append(dict(context=context,mode=mode,source=source_sha,owner=owner_sha,workflow=rev,source_tools=release["version"],owner_tools=json.loads((owner/"Meta/tools-release.json").read_bytes())["version"],toolchain=hashlib.sha256(expected_pin).hexdigest(),has_reg=has_reg,elan_key=matches[0]))
        print(tag,release["version"],matches[0],flush=True)
        (out/"partial.json").write_text(json.dumps(rows)+"\n")
for context in ("current","previous-owner","previous-source"):
    for case in ("valid","empty","absent"):
        triple=[{k:v for k,v in row.items() if k!="mode"} for row in rows if row["context"]==context and row["case"]==case]
        assert len(triple)==3 and triple[0]==triple[1]==triple[2]
assert len(rows)==36 and len(contexts)==9 and sum(r.get("reg_exit")==0 for r in rows)==6
assert sum(r.get("transport_exit")==0 for r in rows)==9
(out/"results.json").write_text(json.dumps(dict(base=base,head=head,contexts=contexts,cases=rows),indent=2)+"\n")
