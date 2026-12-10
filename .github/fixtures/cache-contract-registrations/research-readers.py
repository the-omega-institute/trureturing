"""Build and read the original author deposits via both accepted host recipes."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import platform
import subprocess

fixtures = Path(__file__).resolve().parent
spec = json.loads((fixtures/"research-binding.json").read_bytes())
inputs = json.loads((fixtures/"research-subjects.json").read_bytes())
host = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations/research"
out.mkdir()
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip() == spec["selected_tree"]
assert not any(os.path.lexists(host/path) for path in ("tools","Meta/tools-release.json","build/tools-releases"))


def execute(stage, command, cwd, env):
    stdout = out/(stage+".stdout")
    stderr = out/(stage+".stderr")
    with stdout.open("wb") as so, stderr.open("wb") as se:
        result = subprocess.run(command,cwd=cwd,env=env,stdout=so,stderr=se)
    if result.returncode:
        raise RuntimeError((stage,result.returncode,stderr.read_bytes()[-2000:]))
    return stdout.read_bytes()


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


records = {}
with TemporaryDirectory(prefix="deposit proof readers ") as tmp:
    scratch = Path(tmp).resolve(strict=True)
    work = scratch/"query"
    work.mkdir()
    env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS":str(host.parent),"WORK":str(work),
                        "PYTHONDONTWRITEBYTECODE":"1","LAKE_ARTIFACT_CACHE":"true",
                        "LAKE_RESTORE_ARTIFACTS":"true","LEAN_NUM_THREADS":"2"}
    env.update({"MISE_"+key+"_DIR":str(scratch/key) for key in ("CONFIG","CACHE","STATE","DATA")})
    suffix = "macos-aarch64" if platform.system()=="Darwin" else "linux-aarch64"
    for n,profile,program in (("75","deposit-proof-edges","trureturing-proof-edges"),("76","deposit-evidence-table","trureturing-deposit-table")):
        config = host/"Meta"/profile
        assert digest(config/"mise.toml") == inputs[n]["profile"]
        tool = "http:"+program
        execute(n+"-install",["mise","-C",config,"install",tool],host,env)
        binary = Path(execute(n+"-which",["mise","-C",config,"which","--tool",tool,program],host,env).decode().strip()).resolve(strict=True)
        assert binary.is_relative_to(scratch/"DATA")
        assert digest(binary) == inputs[n]["release"]["files"][program+"-"+suffix]
        records[n] = dict(binary=digest(binary),profile=inputs[n]["profile"],cases={})
    previous = None
    assert inputs["75"]["subjects"] == inputs["76"]["subjects"]
    for number,subject in inputs["75"]["subjects"].items():
        math = Path(os.environ["GITHUB_WORKSPACE"])/("math"+number)
        module = subject["module"]
        assert subprocess.check_output(["git","-C",math,"rev-parse","HEAD"],text=True).strip()==subject["head"]
        for path,wanted in subject["files"].items():
            assert digest(math/path)==wanted
        execute(number+"-upstream",["git","update-ref","refs/remotes/origin/dev",subject["base"]],math,env)
        assert execute(number+"-merge-base",["git","merge-base","origin/dev","HEAD"],math,env).decode().strip()==subject["base"]
        if previous is not None:
            assert (previous/"lake-manifest.json").read_bytes()==(math/"lake-manifest.json").read_bytes()
            (math/".lake").mkdir(exist_ok=True)
            (math/".lake/packages").symlink_to(previous/".lake/packages",target_is_directory=True)
        execute(number+"-dependencies",["lake","exe","cache","get",*subject["imports"]],math,env)
        execute(number+"-compile",["lake","build",module],math,env)
        previous = math
        common = ["WORKTREE="+str(math),"MODULE="+module]
        native = out/(number+"-direct.json")
        expected = subject["accepted"]
        counts = execute(number+"-direct",["make","--no-print-directory","-s","deposit-proof-edges",*common,"OUT_JSON="+str(native)],host,env)
        assert counts == (expected["extraction"]+"\n").encode() and digest(native)==expected["edges"]
        records["75"]["cases"][number] = dict(edges=digest(native),counts=counts.decode().strip())
        table = execute(number+"-table",["make","--no-print-directory","-s","deposit-evidence-table",*common],host,env)
        assert sha256(table).hexdigest()==expected["table"]
        assert expected["extraction"] in (out/(number+"-table.stderr")).read_text()
        recovered = (work/("edges-"+module.replace(".","_")+".json")).read_bytes()
        assert recovered==native.read_bytes()
        (out/(number+"-table.json")).write_bytes(recovered)
        records["76"]["cases"][number] = dict(edges=digest(native),table=sha256(table).hexdigest())
assert not any(os.path.lexists(host/path) for path in ("tools","Meta/tools-release.json","build/tools-releases"))
(out/"receipt.json").write_text(json.dumps(dict(tree=spec["selected_tree"],readers=records),indent=2)+"\n")
