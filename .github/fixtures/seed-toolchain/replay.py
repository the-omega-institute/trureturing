import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import yaml

host, source, ancient, out = map(Path, sys.argv[1:5])
host, source, ancient, out = (p.resolve() for p in (host,source,ancient,out))
out.mkdir(parents=True, exist_ok=True)
wf = ".github/workflows/ci-lean-release-compile.yml"
profile = "Meta/analysis-toolchain/mise.toml"
action = ".github/actions/lean-compile-layer/action.yml"
reg = ".config/mise/conf.d/reg-interface.toml"
base, head = sys.argv[5:7]
guard = "steps.support.outputs.supported == 'true' && inputs.strategy != 'parallel' && hashFiles('.config/mise/conf.d/reg-interface.toml') != ''"

def git(where,*args):
    return subprocess.check_output(["git","-C",where,*args])
def run(path, env, script):
    return subprocess.run(["bash","-e","-o","pipefail","-c",script],cwd=path,env=env,capture_output=True)
def rendered(values):
    return {k:str(v).replace("${{ github.workspace }}",str(source)) for k,v in values.items()}

assert git(host,"rev-parse","HEAD").decode().strip()==head
assert git(host,"diff","--name-only",base,head).decode().splitlines()==[wf]
assert git(source,"rev-parse","HEAD").decode().strip()=="bf484f2e85f2e65024b380c3e30ff215675c822d"
assert git(ancient,"rev-parse","HEAD").decode().strip()=="35e618b5eba61f8e3b0089ec31e442c11515c36e"
assert (source/action).exists() and (source/reg).exists()
assert (ancient/action).exists() and not (ancient/reg).exists() and not git(ancient,"ls-tree","HEAD",reg)
assert not git(ancient,"ls-tree","HEAD",profile)
assert git(source,"hash-object","tools/scripts/workflow/install-lean-toolchain.sh").decode().strip()=="26c8cc30f45a82c7d17d06991ed502150cb0cf02"
old = git(host,"show",base+":"+wf); new = git(host,"show",head+":"+wf)
pin=source/"lean-toolchain"; valid=pin.read_bytes()
assert valid==git(source,"show","HEAD:lean-toolchain")
source_profile=source/profile
source_profile_bytes=source_profile.read_bytes()
nested=source/"reg-interface-workflow"/profile
assert nested.read_bytes()==git(host,"show",head+":"+profile)
with_env=dict(os.environ,GITHUB_WORKSPACE=str(source))
rows=[]
try:
    for mode in ("original","candidate","rollback"):
        raw = new if mode=="candidate" else old
        (host/wf).write_bytes(raw)
        jobs=yaml.safe_load((host/wf).read_bytes())["jobs"]
        steps=jobs["common"]["steps"]
        checkouts=[s for s in steps if s.get("uses","").startswith("actions/checkout@")]
        assert checkouts[0]["with"]["ref"]=="${{ inputs.source }}" and "path" not in checkouts[0]["with"]
        config=checkouts[1]["with"]
        assert config["ref"]=="${{ github.workflow_sha }}" and config["path"]=="reg-interface-workflow"
        assert config["sparse-checkout-cone-mode"] is False
        assert ("/"+profile in config["sparse-checkout"].splitlines())==(mode=="candidate")
        parts=[s for s in steps if s.get("if")==guard]
        assert len(parts)==(3 if mode=="candidate" else 2)
        setup, resolve=parts[-2:]
        assert resolve["run"]=="lake -d Reg env true"
        assert [s.get("if") for s in steps if "Reg seed selection" in s.get("name","")]==[guard]*len(parts[:-1])
        if mode=="candidate":
            bootstrap=parts[0]
            assert bootstrap["uses"]=="jdx/mise-action@924e7c586e33d7d4bae9c14e26c5d22e2beb6e78"
            assert bootstrap["with"]["working_directory"]=="reg-interface-workflow/Meta/analysis-toolchain"
            assert bootstrap["with"]["install_args"]=="http:trureturing-lean-toolchain http:elan-init"
            assert setup["env"]["MISE_CEILING_PATHS"]==bootstrap["env"]["MISE_CEILING_PATHS"]
        for case in ("valid","empty","missing"):
            if case=="empty":pin.write_bytes(b"")
            if case=="missing":pin.unlink()
            name=mode+"-"+case
            export=out/(name+".path")
            env=dict(with_env,GITHUB_PATH=str(export),**rendered(setup.get("env",{})))
            result=run(source,env,setup["run"])
            (out/(name+".stderr")).write_bytes(result.stderr)
            items=export.read_text().splitlines() if export.exists() else []
            lake=[x for x in result.stdout.decode().splitlines() if x.startswith("Lake version")]
            resolved=None
            if case=="valid":
                assert result.returncode==0 and len(items)==len(lake)==1,result
                env["PATH"]=items[0]+os.pathsep+env["PATH"]
                assert run(source,env,"lake --version").stdout.decode().strip()==lake[0]
                completed=run(source,env,resolve["run"])
                assert completed.returncode==0,completed
                resolved=completed.returncode
            else:
                assert result.returncode==1 and not items and not lake,result
            rows.append(dict(mode=mode,case=case,exit=result.returncode,path=items,lake=lake,reg=resolved))
            pin.write_bytes(valid)
    for a,b,c in zip(rows,rows[3:],rows[6:]):
        for key in ("case","exit","path","lake","reg"):assert a[key]==b[key]==c[key]
finally:
    pin.write_bytes(valid)
    (host/wf).write_bytes(new)
assert source_profile.read_bytes()==source_profile_bytes
candidate_steps=yaml.safe_load(new)["jobs"]["common"]["steps"]
candidate,=[s for s in candidate_steps if s.get("name")=="Install Lean for Reg seed selection"]
try:
    source_profile.unlink()
    extra_path=out/"profile-independence.path"
    env=dict(with_env,GITHUB_PATH=str(extra_path),**rendered(candidate["env"]))
    extra=run(source,env,candidate["run"])
    assert extra.returncode==0 and len(extra_path.read_text().splitlines())==1, extra
    evidence={"historical_source":git(source,"rev-parse","HEAD").decode().strip(),
              "historical_without_reg":git(ancient,"rev-parse","HEAD").decode().strip(),
              "active_without_source_profile":extra.returncode,
              "workflow_profile_sha256":hashlib.sha256(nested.read_bytes()).hexdigest()}
    (out/"historical.json").write_text(json.dumps(evidence,indent=2)+"\n")
finally:
    source_profile.write_bytes(source_profile_bytes)
(out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
print(json.dumps(rows,indent=2))
