import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import yaml

host, reg, ancient, out = (Path(x).resolve() for x in sys.argv[1:5])
base, head = sys.argv[5:7]
wf = ".github/workflows/ci-lean-report-source.yml"
profile = "Meta/analysis-toolchain/mise.toml"
guard = "needs.pin.outputs.source != '' && needs.pin.outputs.already_published != 'true'"
out.mkdir(parents=True, exist_ok=True)

def git(where, *args):
    return subprocess.check_output(["git", "-C", where, *args])

def execute(root, env, script):
    return subprocess.run(["bash", "-e", "-o", "pipefail", "-c", script], cwd=root, env=env, capture_output=True)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

assert git(host,"rev-parse","HEAD").decode().strip() == head
assert git(host,"diff","--name-only",base,head).decode().splitlines()==[wf]
old=git(host,"show",base+":"+wf); new=git(host,"show",head+":"+wf)
baseline=yaml.safe_load(old)["jobs"]["coordinate"]
original_coordinator=[s for s in baseline["steps"] if s.get("uses")=="./report-workflow/.github/actions/lean-report-cache"]
assert len(original_coordinator)==1
srcs=[("reg",reg,"bf484f2e85f2e65024b380c3e30ff215675c822d"),("pre-reg",ancient,"35e618b5eba61f8e3b0089ec31e442c11515c36e")]
expected_publish_pin=json.loads(git(host,"show",head+":Meta/tools-release.json"))
rows=[]
context={}
try:
    for label,source,revision in srcs:
        assert git(source,"rev-parse","HEAD").decode().strip()==revision
        workflow_root=source/"report-workflow"
        assert git(workflow_root,"rev-parse","HEAD").decode().strip()==head
        assert (workflow_root/profile).read_bytes()==git(host,"show",head+":"+profile)
        assert (source/".config/mise/conf.d/reg-interface.toml").is_file()==(label=="reg")
        assert (source/profile).is_file()==(label=="reg")
        source_lock=json.loads((source/"Meta/tools-release.json").read_text())
        assert (source_lock==expected_publish_pin)==(label=="reg")
        install="bash report-workflow/.github/scripts/install-report-tools.sh\nbash report-workflow/.github/scripts/install-release-tools.sh --transport-only"
        install,=[s["run"] for s in baseline["steps"] if s.get("run","").strip()==install]
        env=dict(os.environ,GITHUB_WORKSPACE=str(source),TRURETURING_REG_CONFIG_DIR=str(workflow_root/".config/mise/conf.d"))
        setup=execute(source,env,install)
        (out/(label+"-bootstrap.stderr")).write_bytes(setup.stderr)
        (out/(label+"-bootstrap.stdout")).write_bytes(setup.stdout)
        assert setup.returncode==0,setup
        original_script=source/"tools/scripts/workflow/install-lean-toolchain.sh"
        context[label]={"source":revision,"original_installer":sha(original_script),"source_archive":source_lock["sha256"],"publisher_archive":expected_publish_pin["sha256"],"profile_from_source":(source/profile).is_file()}
        pin=source/"lean-toolchain"; valid=pin.read_bytes()
        assert valid==git(source,"show","HEAD:lean-toolchain")
        try:
            for mode in ("original","candidate","rollback"):
                raw = new if mode=="candidate" else old
                (host/wf).write_bytes(raw)
                coordinator=yaml.safe_load((host/wf).read_bytes())["jobs"]["coordinate"]
                assert coordinator["if"]==guard and coordinator["needs"]=="pin"
                assert coordinator["permissions"]==baseline["permissions"]
                assert [s for s in coordinator["steps"] if s.get("uses")=="./report-workflow/.github/actions/lean-report-cache"]==original_coordinator
                steps=coordinator["steps"]
                source_checkout,workflow_checkout,uploader=[s for s in steps if s.get("uses","").startswith("actions/checkout@")]
                assert source_checkout["with"]["ref"]=="${{ needs.pin.outputs.source }}" and "path" not in source_checkout["with"]
                assert workflow_checkout["with"]["ref"]=="${{ github.workflow_sha }}" and workflow_checkout["with"]["path"]=="report-workflow"
                assert ("/"+profile in workflow_checkout["with"]["sparse-checkout"].splitlines())==(mode=="candidate")
                tool,=[s for s in steps if "--github-path" in s.get("run","")]
                assert "if" not in tool
                resolve,=[s for s in steps if s.get("run")=="lake -d Reg env true"]
                assert resolve["if"]=="hashFiles('.config/mise/conf.d/reg-interface.toml') != ''"
                assert steps.index(tool)<steps.index(resolve)<steps.index(uploader)<steps.index(original_coordinator[0])
                if mode=="candidate":
                    bootstrap=steps[steps.index(tool)-1]
                    assert bootstrap["uses"]=="jdx/mise-action@924e7c586e33d7d4bae9c14e26c5d22e2beb6e78"
                    assert bootstrap["with"]["working_directory"]=="report-workflow/Meta/analysis-toolchain" and "if" not in bootstrap
                    assert bootstrap["with"]["install_args"]=="http:trureturing-lean-toolchain http:elan-init"
                for case in ("valid","empty","missing"):
                    if case=="empty":pin.write_bytes(b"")
                    if case=="missing":pin.unlink()
                    name=label+"-"+mode+"-"+case; export=out/(name+".path")
                    spec={k:str(v).replace("${{ github.workspace }}",str(source)) for k,v in tool.get("env",{}).items()}
                    child=dict(env,GITHUB_PATH=str(export),**spec)
                    result=execute(source,child,tool["run"])
                    (out/(name+".stderr")).write_bytes(result.stderr)
                    items=export.read_text().splitlines() if export.exists() else []
                    versions=[x for x in result.stdout.decode().splitlines() if x.startswith("Lake version")]
                    resolution=None
                    if case=="valid":
                        assert result.returncode==0 and len(items)==len(versions)==1,result
                        child["PATH"]=items[0]+os.pathsep+child["PATH"]
                        assert execute(source,child,"lake --version").stdout.decode().strip()==versions[0]
                        if label=="reg":
                            resolved=execute(source,child,resolve["run"])
                            assert resolved.returncode==0,resolved
                            resolution=0
                    else:assert result.returncode==1 and not items and not versions,result
                    rows.append(dict(source=label,mode=mode,case=case,exit=result.returncode,path=items,lake=versions,reg=resolution))
                    pin.write_bytes(valid)
        finally:
            pin.write_bytes(valid)
        group=rows[-9:]
        for a,b,c in zip(group,group[3:],group[6:]):
            for k in ("source","case","exit","path","lake","reg"):
                assert a[k]==b[k]==c[k]
finally:
    (host/wf).write_bytes(new)
assert context["reg"]["source_archive"] == context["pre-reg"]["publisher_archive"]
assert len(rows)==18
(out/"historical.json").write_text(json.dumps(context,indent=2)+"\n")
(out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
print(json.dumps(context),len(rows),flush=True)
