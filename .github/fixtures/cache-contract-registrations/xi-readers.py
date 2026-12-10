"""Execute the retired checkout's normal Make targets, including their rejection paths."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import fcntl
import json
import os
import subprocess

host=Path.cwd()
controls=Path(__file__).resolve().parent
spec=json.loads((controls/"research-binding.json").read_bytes())
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations/xi"
out.mkdir(parents=True,exist_ok=True)
archive=json.loads((controls/"paper.md").read_text().split("```json\n")[1].split("\n```")[0])
fields=("rational_intervals_a_b_d","input_certification","coverage","exact_counts","classification_sha256","controls","tail","witnesses","gpu_comparisons","schur_reconstruction_identity_checked_count")
def git(*args):return subprocess.check_output(["git",*args],cwd=host,text=True).strip()
def clean():
    assert all(not os.path.lexists(host/path) for path in ("tools","Meta/tools-release.json","build/tools-releases"))
def execute(label,cmd,env,ok=True):
    p=subprocess.run(cmd,cwd=host,env=env,capture_output=True,timeout=2200)
    (out/(label+".stdout")).write_bytes(p.stdout);(out/(label+".stderr")).write_bytes(p.stderr)
    assert bool(p.returncode==0)==ok,(label,p.returncode,p.stderr[-900:],p.stdout[-500:])
    return p

assert git("rev-parse","HEAD^{tree}")==spec["selected_tree"] and not git("status","--porcelain")
clean()
with TemporaryDirectory() as directory:
    outside=Path(directory)
    shared=outside/"shared";shared.mkdir()
    env=os.environ|{"GPU5040_SHARED_ROOT":str(shared),"MISE_TRUSTED_CONFIG_PATHS":str(host),"MISE_CEILING_PATHS":str(host.parent),"MISE_YES":"1","MISE_QUIET":"1"}
    for name in ("CONFIG","DATA","STATE","CACHE"):
        env["MISE_"+name+"_DIR"]=str(outside/("mise-"+name))
    selftest=execute("selftest",["make","xi-quantization-test"],env)
    assert b"Ran 11 tests" in selftest.stderr and b"Ran 10 tests" in selftest.stderr and selftest.stderr.count(b"\nOK\n")==2
    snap=outside/"published.md"
    command=["make","xi-quantization","XI_MODE=cpu","XI_STATE="+str(outside/"run"),"XI_REPORT="+str(snap)]
    with (shared/"gpu-verifier.lock").open("a") as guard:
        fcntl.flock(guard,fcntl.LOCK_EX|fcntl.LOCK_NB)
        assert b"another worker or verifier holds lock" in execute("held-lock",command,env,False).stderr
    for option,reason in (("XI_FIRST=0",b"range/chunk outside"),("XI_PRECISION=127",b"unsupported precision/digits"),("XI_STATE="+str(host/"inside"),b"runtime files must be external")):
        assert reason in execute(option.split("=")[0],command+[option],env,False).stderr
    result=execute("complete",command,env)
    receipt=json.loads(result.stdout.splitlines()[-1])
    runtime=Path(receipt["runtime_record"]).read_bytes()
    (out/"runtime.json").write_bytes(runtime);(out/"report.md").write_bytes(snap.read_bytes())
    document=json.loads(runtime);snapshot=json.loads(snap.read_text().split("```json\n")[1].split("\n```")[0])
    assert document["status"]=="complete" and snapshot["status"]=="publication_unconfirmed"
    for key in fields:
        match=archive[key]
        if key=="gpu_comparisons":match=None
        if key=="controls":match={n:{k:v for k,v in r.items() if k!="mps"} for n,r in match.items()}
        assert document[key]==snapshot[key]==match,key
    sources=document["environment"]["source_manifest"]
    for name,product in (("experiment","xi-experiment"),("grid","xi-quantization-grid"),("arb","xi-arb"),("publication","xi-publication")):
        assert sources[name] in spec["products"][product]["binaries"].values()
    rejected=execute("repository-write",command+["XI_FIRST=200","XI_LAST=200","XI_REPORT="+str(host/"invalid.md")],env,False)
    disposition=json.loads(rejected.stdout.splitlines()[-1]);assert disposition["mathematical_status"]=="complete" and disposition["status"]=="publication_failed"
    if "historical" in spec:
        import runpy
        replay=runpy.run_path(str(controls/"xi-rollback.py"))["replay"]
        replay(host,out/"pin-rollback",outside,env,spec["historical"])
    clean();assert not git("status","--porcelain")
    (out/"receipt.json").write_text(json.dumps(dict(tree=spec["selected_tree"],rows=receipt["coverage"]["classified_count"],digest=receipt["classification_sha256"],sources=sources,fields=list(fields),offline=[11,10],rejections=5),indent=2))
