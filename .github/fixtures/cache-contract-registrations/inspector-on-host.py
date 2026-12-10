"""Run the portable Inspector suites against the candidate without a host Tools tree."""
def check_inspector(host, fixture, out, env):
    from hashlib import sha256
    from pathlib import Path
    import json
    import subprocess
    import sys

    inspector = json.loads((fixture/"inspector-inputs.json").read_bytes())
    owner = host.parent/"inspector-source"
    assert subprocess.check_output(["git","-C",owner,"rev-parse","HEAD"],text=True).strip()==inspector["producer"]
    for name,digest in inspector["files"].items():
        assert not (host/name).exists()
        assert sha256((owner/name).read_bytes()).hexdigest()==digest
    source = owner/"tools/lean-inspector/tests"
    target = source/"test_native_support.py"
    parked = out/"withdrawn-test-support"
    baseline = json.loads((fixture/"inspector-expected.json").read_bytes())
    assert len(set(baseline))==len(baseline)==43
    def run(label):
        cases=out/(label+"-inspector-cases.json")
        with (out/(label+"-inspector.log")).open("wb") as log:
            return subprocess.run([sys.executable,"-I","-B",fixture/"inspector-portable.py",source,cases],cwd=host,env=env,stdout=log,stderr=log)
    for phase in ("provided","withdrawn","restored"):
        if phase=="withdrawn":
            target.rename(parked)
        try:
            r = run(phase)
        finally:
            if phase=="withdrawn":
                parked.rename(target)
        observed = json.loads((out/(phase+"-inspector-cases.json")).read_bytes())
        if phase=="withdrawn":
            assert r.returncode!=0 and b"No module named 'test_native_support'" in (out/(phase+"-inspector.log")).read_bytes()
            assert set(observed) < set(baseline)
        else:
            assert r.returncode==0 and observed==baseline
    assert sha256(target.read_bytes()).hexdigest()==inspector["files"]["tools/lean-inspector/tests/test_native_support.py"]
