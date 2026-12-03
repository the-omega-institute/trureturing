"""Run the cache key step used by the shared and exclusive compiler workers."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess

import yaml

repo = Path.cwd()
temp = Path(os.environ["RUNNER_TEMP"])
out = temp / "compile-layer-cache-keys"
out.mkdir(parents=True, exist_ok=True)
base = os.environ["LAYER_BASE"]
head = os.environ["LAYER_HEAD"]
historical = os.environ["LAYER_HISTORICAL"]
action = ".github/actions/lean-compile-layer/action.yml"
workflow = ".github/workflows/ci-lean-release-compile.yml"
profile = "Meta/compile-layer-cache-keys"
manifest = "Meta/ci-cache-paths.json"

def git(*args, root=repo):
    return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

def load_action(revision):
    return yaml.safe_load(git("show", revision + ":" + action))["runs"]["steps"]

def invoke(label, root, command, env):
    result = subprocess.run(["bash", "-eo", "pipefail", "-c", command], cwd=root, env=env, capture_output=True)
    for field in ["stdout", "stderr"]:
        (out / (label + "." + field)).write_bytes(getattr(result, field))
    return result

def checked(label, root, command, env):
    result = invoke(label, root, command, env)
    if result.returncode:
        raise ValueError((label, result.returncode, result.stderr[-800:]))

def selected_outputs(file):
    values = {}
    lines = iter(file.read_text().splitlines())
    for line in lines:
        if "<<" in line:
            name, end = line.split("<<", 1)
            content = []
            for row in lines:
                if row == end:
                    break
                content.append(row)
            values[name] = "\n".join(content)
        else:
            name, value = line.split("=",1)
            values[name] = value
    return {key: values[key] for key in consumed if key in values}

if subprocess.run(["git", "cat-file", "-e", historical+"^{commit}"], stderr=subprocess.DEVNULL).returncode:
    git("fetch", "--no-write-fetch-head", "--no-tags", "--refmap=", "origin", historical)
old = load_action(base)
new = load_action(head)
index = next(i for i, row in enumerate(old) if row.get("id")=="keys")
assert new[:index]==old[:index] and new[index+2:]==old[index+1:]
pin = new[index]["with"]
assert pin["working_directory"]==profile and "--check-project-paths" in new[index+1]["run"]
content = git("show", head+":"+action)
consumed = set(re.findall(r"steps\.keys\.outputs\.(\w+)", content))
assert consumed=={"elan_key", "dependency_key", "dependency_archive_path", "dependency_restore_prefix"}
driver = yaml.safe_load(git("show", head+":"+workflow))["jobs"]
assert [s["with"]["stage"] for s in driver["common"]["steps"] if s.get("uses")=="./.github/actions/lean-compile-layer"]==["common"]
assert driver["worker"]["strategy"]["matrix"]["stage"]==[0,1,2,3]
assert [s["with"]["stage"] for s in driver["worker"]["steps"] if s.get("uses")=="./.github/actions/lean-compile-layer"]==["${{ matrix.stage }}"]
results=[]
history=[]
for source, revision in [("current",head),("historical",historical)]:
    root=temp/("layer-keys-"+source)
    if not root.exists():
        git("worktree","add","--quiet","--detach",str(root),revision)
    assert git("rev-parse","HEAD",root=root)==revision
    env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(root),GITHUB_WORKSPACE=str(root),GITHUB_EVENT_NAME="workflow_dispatch",GITHUB_RUN_ID="47190720509",GITHUB_RUN_ATTEMPT="2",GITHUB_REPOSITORY="the-omega-institute/trureturing",PYTHONDONTWRITEBYTECODE="1")
    config=root/".config/mise/conf.d/reg-interface.toml"
    if config.is_file():
        checked(source+"-reg",root,'mise -C .config/mise/conf.d install',dict(env,MISE_OVERRIDE_CONFIG_FILENAMES="reg-interface.toml",MISE_CEILING_PATHS=str(config.parent.parent)))
    checked(source+"-source",root,"python3 -I -B .github/scripts/install-tools.py",env)
    tools=json.loads((root/"Meta/tools-release.json").read_bytes())
    assert (root/"tools/.release-sha256").read_text().strip()==tools["sha256"]
    if source=="historical":
        assert not (root/profile/"mise.toml").is_file()
        previous=next(s for s in load_action(historical) if s.get("id")=="keys")
        modes=[("historical-source",previous)]
    else:
        checked("install-key-reader",root,'mise -C '+profile+' install '+pin["install_args"],env)
        modes=[("original",old[index]),("candidate",new[index+1]),("rollback",old[index])]
    target=root/manifest
    raw=target.read_bytes()
    for mode, step in modes:
        for case in ["valid","ordered-list","bad-project","bad-dependency","duplicate-field","missing-registration","empty-toolchain","missing-toolchain","no-script"]:
            entry=json.loads(raw)
            code=root/"tools/scripts/worktree/lean_actions.py"
            toolchain=root/"lean-toolchain"
            doc=root/"Meta/FILEMAP.toml"
            backups={p:p.read_bytes() for p in [target,doc,toolchain]}
            saved=code.with_suffix(".fixture-saved")
            label=mode+"-"+case
            output=out/(label+".actions")
            output.write_text("previous=1\n")
            try:
                if case=="ordered-list":
                    entry["layers"]["dependency"]=[".lake/packages/z",".lake/packages/a"]
                if case=="bad-project":entry["layers"]["project"]=[".lake/packages"]
                if case=="bad-dependency":entry["layers"]["dependency"]=[".lake/build"]
                target.write_bytes(raw if case=="valid" else json.dumps(entry).encode())
                if case=="duplicate-field":target.write_bytes(target.read_bytes().replace(b'"dependency":',b'"dependency": [], "dependency":',1))
                if case=="missing-registration":doc.write_bytes(backups[doc].replace(b'pattern = "Meta/ci-cache-paths.json"',b'pattern = "Meta/absent-cache-paths.json"'))
                if case=="empty-toolchain":toolchain.write_bytes(b"")
                if case=="missing-toolchain":toolchain.unlink()
                if case=="no-script":code.rename(saved)
                result=invoke(label,root,step["run"],dict(env,**step.get("env",{}),GITHUB_OUTPUT=str(output)))
                values=selected_outputs(output)
                expected=0 if case in ["valid","ordered-list","empty-toolchain"] or (case=="no-script" and mode=="candidate") else 2
                assert result.returncode==expected,(label,expected,result.returncode,result.stderr[-800:])
                if not expected:assert values.keys()==consumed and all(values.values()),(label,values)
                else:assert not values,(label,values)
                row=dict(mode=mode,case=case,exit=result.returncode,outputs=values)
                (history if source=="historical" else results).append(row)
            finally:
                for path,buffer in backups.items():path.write_bytes(buffer)
                if saved.exists():saved.rename(code)
    print(source,tools["version"],flush=True)
for case in {r["case"] for r in results} - {"no-script"}:
    group=[r for r in results if r["case"]==case]
    assert len(group)==3 and all((r["exit"],r["outputs"])==(group[0]["exit"],group[0]["outputs"]) for r in group),group
assert len(results)==27 and len(history)==9
receipt=out/"results.json"
tmp=receipt.with_suffix(".part");tmp.write_text(json.dumps(dict(base=base,head=head,historical=historical,cases=results,history=history),indent=2)+"\n");tmp.replace(receipt)
