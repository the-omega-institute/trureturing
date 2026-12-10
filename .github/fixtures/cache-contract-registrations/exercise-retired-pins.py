from hashlib import sha256
from pathlib import Path
import base64
import json
import os
import platform
import runpy
import subprocess
import sys

host=Path.cwd()
fx=Path(__file__).resolve().parent
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
out.mkdir()
read=lambda p:json.loads(p.read_bytes())
states=read(fx/"pin-states.json")
inputs=read(fx/"consumer-pin.json")
owner=host.parent/"pin-owner"
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),PYTHONDONTWRITEBYTECODE="1")
def git(*args,cwd=host):
    return subprocess.check_output(["git",*args],cwd=cwd,text=True).strip()
def apply(label,tree):
    p=out.parent/(label+".patch")
    p.write_bytes(base64.b64decode((fx/(label+".b64")).read_bytes(),validate=True))
    git("apply","--index","--",str(p))
    assert git("write-tree")==tree
    git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm",label)
assert git("rev-parse","HEAD")==states["original"] and git("rev-parse","HEAD",cwd=owner)==states["owner"]
git("update-ref","refs/remotes/origin/dev",states["base"])
apply("pin-previous",states["previous_tree"])
parent=git("rev-parse","HEAD")
def exercise():
    passed=runpy.run_path(str(fx/"parse-results.py"))["passed"]
    local=inputs["local"]
    controls={}
    def call(key,cwd,args,expected,missing=None):
        raw=subprocess.run([sys.executable,"-B",*args],cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        body=raw.stdout
        (out/(key+".log")).write_bytes(body)
        if missing is None:
            assert raw.returncode==0 and passed(body)==sorted(expected) and b"\nOK\n" in body,(key,body[-2300:])
        else:
            assert raw.returncode!=0 and b"No module named '"+missing.encode()+b"'" in body,(key,body[-2300:])
        controls[key]=dict(exit=raw.returncode,tests=passed(body),log=sha256(body).hexdigest())
    host_cases=read(fx/"candidate-installer-tests.json")
    call("candidate-admission",host,[".github/scripts/test-install-tools.py","-v","Admission"],["__main__."+v for v in host_cases])
    groups=("test_pin","test_source_pr")
    for module in groups:
        expected=[v for v in local["bootstrap_pin_review"] if v.startswith(module+".")]
        assert expected
        call(module,owner,["-m","unittest","discover","-v","-s",".github/scripts/consumer-tests","-p",module+".py"],expected)
    args=[".github/scripts/test-adopt-tools.py","-v"]
    call("producer-adoption",owner,args,local["producer_adoption"])
    for name,meta in local["files"].items():
        module=owner/name
        assert sha256(module.read_bytes()).hexdigest()==meta["sha256"] and not (host/name).exists()
        args=["-m","unittest","discover","-s",".github/scripts/consumer-tests","-v","-p",("test_source_pr.py" if module.stem=="source_pr" else "test_pin.py")]
        backup=module.with_suffix(".withheld")
        module.rename(backup)
        try:call("withdraw-"+module.stem,owner,args,[],module.stem)
        finally:backup.rename(module)
        assert sha256(module.read_bytes()).hexdigest()==meta["sha256"]
        prefix="test_source_pr." if module.stem=="source_pr" else "test_pin."
        call("restore-"+module.stem,owner,args,[v for v in local["bootstrap_pin_review"] if v.startswith(prefix)])
    (out/"pin-consumers.json").write_text(json.dumps(controls,indent=2))
observed={}
for label,state in states["states"].items():
    git("checkout","--quiet","--detach",parent)
    if state["tree"]!=states["previous_tree"]:
        apply("selected" if label=="restored" else label,state["tree"])
    assert git("rev-parse","HEAD^{tree}")==state["tree"]
    for mode,args in (("direct",["make","filemap-conform"]),("registered",["make","ci-unit","UNIT=filemap"])):
        r=subprocess.run(args,env=env,capture_output=True)
        (out/(label+"-"+mode+".stdout")).write_bytes(r.stdout)
        (out/(label+"-"+mode+".stderr")).write_bytes(r.stderr)
        result=r.stdout+b"\n"+r.stderr
        assert r.returncode==2 and sorted(v.decode() for v in result.splitlines() if v.startswith(b"FILEMAP-"))==state["diagnostics"]
    if label=="selected":
        exercise()
        readers=fx/"research"
        subprocess.run([sys.executable,"-B",readers/"five-readers.py",host,readers,out/"research"],cwd=host,env=env,check=True)
    assert not git("status","--porcelain") and not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    observed[label]=dict(tree=state["tree"],count=len(state["diagnostics"]),cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=observed)))
