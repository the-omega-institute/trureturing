"""Run both FILEMAP entries and the installed benchmark consumers in the retired candidate."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import base64
import json
import os
import platform
import subprocess
import sys

host = Path.cwd()
fx = Path(__file__).resolve().parent
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations"
out.mkdir()
spec = json.loads((fx/"benchmark-states.json").read_bytes())
owner = host.parent / "benchmark-protocol"
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_CEILING_PATHS=str(host.parent),
                        PYTHONDONTWRITEBYTECODE="1", SCOPE="218", REPEAT="0", SMOKE="false")

def git(*args,cwd=host):
    return subprocess.check_output(["git",*args],cwd=cwd,text=True).strip()

def apply(patch, tree):
    path = out.parent / "benchmark-state.patch"
    path.write_bytes(base64.b64decode((fx / patch).read_bytes(), validate=True))
    git("apply","--index","--",str(path))
    assert git("write-tree") == tree
    git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select benchmark registration state")

def installed(profile, tool):
    cmd = ["mise","--quiet","-C",str(host/"Meta"/profile)]
    subprocess.run([*cmd,"install","http:"+tool],env=env,check=True)
    return Path(subprocess.check_output([*cmd,"which",tool,"--tool","http:"+tool],env=env,text=True).strip()).resolve(strict=True)

def recover(row):
    folder = out.parent / "actual-samples" / str(row["id"])
    folder.mkdir(parents=True)
    archive = folder.with_suffix(".zip")
    with archive.open("wb") as f:
        subprocess.run(["gh","api","--allow-escape-sequences",
            f"repos/the-omega-institute/trureturing/actions/artifacts/{row['id']}/zip"],stdout=f,check=True)
    assert "sha256:"+sha256(archive.read_bytes()).hexdigest() == row["digest"]
    with ZipFile(archive) as z:
        assert len(z.namelist()) == 16
        for name in z.namelist():
            assert "/" not in name and name.endswith(".json")
            (folder/name).write_bytes(z.read(name))

def benchmark():
    proof = spec["summary"]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(recover, proof["artifacts"]))
    evaluator = installed("scoped-benchmark-summary","trureturing-scoped-benchmark-summary")
    for label, command, directory in (("historical",[sys.executable,"-B",owner/"tools/benchmarks/scoped_report.py"],owner),
                                      ("installed",[evaluator],host)):
        result = out / (label+"-summary.json")
        proc = subprocess.run([*command,"summary","--evidence",out.parent/"actual-samples","--output",result],cwd=directory,env=env,capture_output=True)
        (out/(label+"-summary.stdout")).write_bytes(proc.stdout)
        (out/(label+"-summary.stderr")).write_bytes(proc.stderr)
        assert proc.returncode == 1 and sha256(result.read_bytes()).hexdigest()==proof["results"][label]["output"]
        assert sha256(proc.stdout).hexdigest()==proof["results"][label]["stdout"]
    cmd=[sys.executable,"-B",".github/scripts/test-request-cgroup.py","-v"]
    checked=subprocess.run(cmd,cwd=owner,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
    (out/"protocol-tests.log").write_bytes(checked.stdout)
    if sys.platform != "linux":
        return
    service=installed("benchmark-resource-service","trureturing-benchmark-round")
    launcher=installed("benchmark-round","trureturing-benchmark-round").with_name("cgroup-launch")
    old=owner/"tools/benchmarks"
    compiled=out.parent/"historical-cgroup-launch"
    subprocess.run(["cc","-O2","-Wall","-Werror",old/"cgroup_launch.c","-o",compiled],check=True)
    with (out/"delegated.log").open("wb") as log:
        def invoke(*args):
            subprocess.run([service,"service",*args],cwd=host,env=env,stdout=log,stderr=log,check=True)
        try:
            invoke("start")
            invoke("test-attachment")
            invoke("measure",fx/"delegated.py",old,out/"fresh-requests.json",compiled,launcher,compiled)
        finally:
            invoke("stop")
    (out/"launchers.json").write_text(json.dumps({k:sha256(p.read_bytes()).hexdigest() for k,p in
        (("compiled",compiled),("installed",launcher),("service",service))}))

"""Compare the real fork scope, the archived caller and the public command on the retired tree."""
from hashlib import sha256
from pathlib import Path
import json
import os
import runpy
import subprocess
import sys

def exercise(host, owner, out, spec, env):
    data=spec["fork"]
    for path,digest in data["files"].items():
        assert sha256((owner/path).read_bytes()).hexdigest()==digest
    assert sha256((owner/data["test"]).read_bytes()).hexdigest()==data["test_sha256"]
    for path,digest in data["proof"]["pins"].items():
        assert sha256((host/path).read_bytes()).hexdigest()==digest
    native=data["command"]
    archived=owner/"tools/scripts/lean-fork-contribute/scripts/check.py"
    result={}
    def run(label,args,cwd,code,marker):
        proc=subprocess.run(args,cwd=cwd,env=env,capture_output=True)
        (out/(label+".stdout")).write_bytes(proc.stdout)
        (out/(label+".stderr")).write_bytes(proc.stderr)
        assert proc.returncode==code and marker in proc.stdout+proc.stderr,(label,proc.returncode,(proc.stdout+proc.stderr)[-1500:])
        result[label]=code
        return proc.stdout
    run("tools-tests",[sys.executable,"-B","-m","unittest","discover","-v","-s",str((owner/data["test"]).parent),"-p","test_check.py"],owner,0,b"Ran 8 tests")
    assert b"OK" in (out/"tools-tests.stderr").read_bytes()
    # CLI parsing is available in a normal checkout. A full public check requires a linked checkout.
    commit=subprocess.check_output(["git","rev-parse","HEAD"],cwd=host,text=True).strip()
    module="D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena"
    module_path=module.replace(".","/")+".lean"
    for prefix,cmd in (("historical",[sys.executable,"-B",str(archived)]),("installed",native)):
        run(prefix+"-help",[*cmd,"--help"],host,0,b"--base")
        run(prefix+"-missing-base",cmd,host,2,b"--base")
        run(prefix+"-main-checkout",[*cmd,"--repository",str(host),"--base",commit,"--module",module],host,1,b"use a linked worktree")
    historical_reader=Path(__file__).with_name("fork-scope-before-native.py")
    assert sha256(historical_reader.read_bytes()).hexdigest()=="0aed39d1d2a0fa5cae858ab1f0fca2613362291d99837a81e55ac783090d1be7"
    old=runpy.run_path(str(historical_reader))["select"]
    # The archived selector invokes Git in its repository argument. The native CLI reads the same worktree.
    modes={"explicit":[module],"mirror":["Reg."+module],"both":[module,module]}
    if not (host/("Reg/"+module_path)).is_file():
        del modes["mirror"]
    # mise -C selects the pin directory. Run the positional scope reader from the repository root.
    resolve = subprocess.check_output(["mise","-C",str(host/"Meta/fork-contribution"),"which","trureturing-fork-scope","--tool","http:trureturing-fork-scope"],cwd=host,env=env,text=True)
    scope_binary = Path(resolve.strip()).resolve(strict=True)
    for name,modules in modes.items():
        roots,paths=old(host,commit,modules)
        stdout=run("scope-"+name,[scope_binary,commit,*modules],host,0,b'"roots"')
        assert json.loads(stdout)==dict(roots=roots,paths=paths) and module_path in roots
    failure="no Lean targets; specify --module or change D5/Reg sources"
    try:
        old(host,commit,[])
    except ValueError as err:
        assert str(err)==failure
    else:
        raise ValueError("the archived reader accepted an empty input")
    run("scope-empty",[scope_binary,commit],host,1,failure.encode())
    (out/"fork-measured.json").write_text(json.dumps(dict(tree=spec["selected_tree"],cli=result,
            scopes=list(modes),reference_sha256=sha256(historical_reader.read_bytes()).hexdigest(),sources=data["files"],pins=data["proof"]["pins"]),indent=2)+"\n")


assert git("rev-parse","HEAD")==spec["original"] and git("rev-parse","HEAD",cwd=owner)==spec["owner"]
for rule,digest in spec["sources"].items():
    assert sha256((owner/rule).read_bytes()).hexdigest()==digest
git("update-ref","refs/remotes/origin/dev",spec["base"])
apply("benchmark-previous.b64",spec["previous_tree"])
base=git("rev-parse","HEAD")
observed={}
for label,state in spec["states"].items():
    git("checkout","-q","--detach",base)
    if state["patch"]:
        apply(state["patch"],state["tree"])
    assert git("rev-parse","HEAD^{tree}")==state["tree"]
    for mode,cmd in (("direct",["make","filemap-conform"]),("registered",["make","ci-unit","UNIT=filemap"])):
        run=subprocess.run(cmd,env=env,capture_output=True)
        (out/(label+"-"+mode+".stdout")).write_bytes(run.stdout)
        (out/(label+"-"+mode+".stderr")).write_bytes(run.stderr)
        diagnostics=sorted(v.decode() for v in (run.stdout+b"\n"+run.stderr).splitlines() if v.startswith(b"FILEMAP-"))
        assert run.returncode==2 and diagnostics==state["diagnostics"]
    if label=="selected":
        benchmark()
        exercise(host,host.parent/"fork-protocol",out,spec,env)
    assert not git("status","--porcelain") and not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    observed[label]=dict(tree=state["tree"],count=len(state["diagnostics"]),cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=observed)))
