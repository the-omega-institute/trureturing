"""Prove one historical pin at a time through the selected checkout's real Make targets."""
from hashlib import sha256
from pathlib import Path
import json,subprocess,sys

KEYS=("input_certification","rational_intervals_a_b_d","coverage","classification_sha256","controls","witnesses","tail","exact_counts","gpu_comparisons","schur_reconstruction_identity_checked_count")
def replay(host, output, workspace, env, old, modes=("cpu",)):
    output.mkdir(parents=True,exist_ok=True)
    def call(label,command):
        p=subprocess.run(["make","--no-print-directory",*command],cwd=host,env=env,capture_output=True,timeout=850)
        (output/(label+".stdout")).write_bytes(p.stdout);(output/(label+".stderr")).write_bytes(p.stderr)
        assert p.returncode==0,(label,p.stdout[-700:],p.stderr[-1100:])
        return p
    def scientific(stage,mode):
        dest=workspace/(stage+".md");state=workspace/(stage+"-runs")
        p=call(stage,["xi-quantization","XI_MODE="+mode,"XI_FIRST=180","XI_LAST=220","XI_STATE="+str(state),"XI_REPORT="+str(dest)])
        meta=json.loads(next(l for l in reversed(p.stdout.splitlines()) if l.startswith(b"{")))
        raw=Path(meta["runtime_record"]).read_bytes();(output/(stage+"-runtime.json")).write_bytes(raw)
        doc=json.loads(raw);snapshot=json.loads(dest.read_text().split("```json\n")[1].split("\n```")[0])
        assert doc["status"]=="complete" and snapshot["status"]=="publication_unconfirmed" and all(snapshot[k]==doc[k] for k in KEYS)
        assert doc["coverage"]["classified_count"]==41
        return {k:doc[k] for k in KEYS}, doc["environment"]["source_manifest"]
    base={m:scientific("base-"+m,m)[0] for m in modes}
    def test(stage,legacy):
        result=call(stage,["xi-quantization-test"])
        assert b"Ran 11 tests" in result.stderr
        assert (b"Ran 10 tests" in result.stderr) is not legacy
    test("base-selftest",False)
    checked={}
    for role,pin in old["profiles"].items():
        path=host/"Meta"/role/"mise.toml";saved=path.read_bytes()
        path.write_text(pin)
        try:
            changed=subprocess.check_output(["git","-C",host,"diff","--name-only"],text=True).splitlines()
            assert changed==[str(path.relative_to(host))],changed
            if role=="xi-selftest":
                test("previous-"+role,True)
            elif role=="xi-mps" and "mps" not in modes:
                # The offline suite consumes the previous CPU implementation of the MPS comparison.
                test("previous-"+role,False)
            else:
                mode="mps" if role=="xi-mps" else "cpu"
                reading,sources=scientific("previous-"+role,mode);assert reading==base[mode],role
                key={"xi-arb":"arb","xi-mps":"mps","xi-publication":"publication","xi-experiment":"historical","xi-quantization-grid":"grid"}[role]
                actual=sources[key]
                expected=old["archive"] if key=="historical" else old["binaries"][role]
                assert actual in expected,(role,actual,expected)
        finally:path.write_bytes(saved)
        if role=="xi-selftest" or (role=="xi-mps" and "mps" not in modes):test("restored-"+role,False)
        else:assert scientific("restored-"+role,mode)[0]==base[mode]
        assert not subprocess.check_output(["git","-C",host,"diff","--name-only"])
        checked[role]=dict(previous=sha256(pin.encode()).hexdigest(),selected=sha256(saved).hexdigest())
    receipt=dict(roles=checked,range=[180,220],modes=list(modes),source=old["source"],url=old["url"],sha256=base["cpu"]["classification_sha256"])
    (output/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    return receipt
