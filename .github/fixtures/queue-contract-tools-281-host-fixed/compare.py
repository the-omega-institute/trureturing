"""Exercise both FILEMAP entries and the installed managed contribution queue on native ARM."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import tempfile
from xml.etree import ElementTree as ET

CONTRACT = {'old': {'version': 'v0.1.1-pr.213.357.gdf78500cb7a3', 'sha256': '6b6e33a039e1e3bfd35a9003b2932cb3295c27254fd8851309d33158c3b146b0', 'source_sha': 'df78500cb7a36e40b40eae6c09ad25d1a66f8306', 'previous_pin': 'fc94b78eaddedf0fd08dbbb1b26d12d1f91605e3'}, 'new': {'version': 'v0.1.1-pr.281.379.gfa517d2e120e', 'sha256': '73200122b00384f2a39070982dbafbe952e03d3c9252f9ed8750f42e998d738e', 'source_sha': 'fa517d2e120e79d5cad3fca6a9ad7fa4930e6a1b', 'previous_pin': '542926765c75d71196d2041ca94f157a1a358863'}, 'removed': ['tools/scripts/agent/contribution_queue.py', 'tools/tests/StrataLint.ScriptTests/Fixtures/contribution_queue_contract.py'], 'wrapper': 'tools/tests/StrataLint.ScriptTests/ContributionQueueScriptTests.cs', 'neighbor': 'tools/scripts/stratalint-selftest.sh', 'method': 'StrataLint.Tests.ContributionQueueScriptTests.ReadOnlyQueueHonorsOwnerAndCiBoundaries', 'argv': ['make', '-C', 'tools', 'test', 'TEST_PROJECT=tools/tests/StrataLint.ScriptTests/StrataLint.ScriptTests.csproj', 'TEST_FILTER=FullyQualifiedName=StrataLint.Tests.ContributionQueueScriptTests.ReadOnlyQueueHonorsOwnerAndCiBoundaries'], 'profile': 'Meta/contribution-queue-contract/mise.toml', 'binary_profiles': ['Meta/contribution-queue/mise.toml', 'Meta/contribution-queue/source/mise.toml'], 'profile_hashes': {'Meta/contribution-queue/mise.toml': '4530b25f9a7cbeae72924c25da67a956c9bf58d10d04b84886bb918a287e43d9', 'Meta/contribution-queue/source/mise.toml': 'e3000f57e9b963857cd9b7be2610fe92f354bfdff0b73ce35ad51e64ee59e3b1', 'Meta/contribution-queue-contract/mise.toml': '4fd061760e2b0631b48efff0d6fee9fd56b43c8067248631c4ce3f4adc1a6aed'}, 'wrapper_hashes': {'before': '645eb3d7c354a1177cdc2276afe00d1de683ee4eb3ec401a04b7c0dd62294de7', 'after': '548e20317fde89d9426307793c5efbd8028389a4dfca2d2dbb95346c89bb4a6e'}, 'previous_profiles': {'Meta/contribution-queue/mise.toml': '# Source 01785eff713a13ed34e3e99573528dd1d7469411\n[tools."http:chrono-pr"]\nversion = "0.1.30-alpha.283"\nbin = "chrono-pr"\n\n[tools."http:chrono-pr".platforms.linux-x64]\nurl = "https://github.com/chrono-harness/chrono-harness-pr/releases/download/v0.1.30-alpha.283/chrono-pr-linux-x86_64"\nchecksum = "sha256:44e05652c4b6bcbf7a100e45eb2af1da4d65209c3cbab1058c9703fc21cb9b45"\n\n[tools."http:chrono-pr".platforms.macos-arm64]\nurl = "https://github.com/chrono-harness/chrono-harness-pr/releases/download/v0.1.30-alpha.283/chrono-pr-macos-aarch64"\nchecksum = "sha256:2e00bfb13644a11f2d461567cab18ee7b25fb064767835b019591c6e347fa4c0"\n', 'Meta/contribution-queue/source/mise.toml': '# Source 01785eff713a13ed34e3e99573528dd1d7469411\n[tools."cargo:chrono-harness/chrono-harness-pr"]\nversion = "rev:01785eff713a13ed34e3e99573528dd1d7469411"\ncrate = "chrono-pr"\nbin = "chrono-pr"\nlocked = "true"\n'}}
states=json.loads(os.environ["SECTION_STATES"])
tmp=Path(os.environ["RUNNER_TEMP"])
out=tmp/"section-evidence"
out.mkdir()
removed=CONTRACT["removed"]
profile=CONTRACT["profile"]
binary,source_profile=CONTRACT["binary_profiles"]
routes={"direct":["make","filemap-conform"],"registered":["make","ci-unit","UNIT=filemap"]}
runner=platform.system()
assert platform.machine() in ("arm64","aarch64")

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def measure(host,env,label,args,expected,managed=False):
    exp=out/(label+".trx")
    if managed:
        exp.mkdir()
        env=env|{"TEST_RESULTS_DIRECTORY":str(exp),"DOTNET_CLI_TELEMETRY_OPTOUT":"1"}
    proc=subprocess.run(args,cwd=host,env=env,capture_output=True)
    proof=dict(argv=args,exit=proc.returncode)
    for ext,raw in [("stdout",proc.stdout),("stderr",proc.stderr)]:
        (out/(label+"."+ext)).write_bytes(raw)
        proof[ext]=digest(raw)
    print(label,proc.returncode,flush=True)
    assert proc.returncode==expected,(label,proc.stderr[-1000:],proc.stdout[-1000:])
    if managed:
        trx,=exp.rglob("*.trx")
        tests=ET.fromstring(trx.read_bytes()).findall(".//{*}UnitTestResult")
        test,=tests
        assert test.get("testName")==CONTRACT["method"]
        outcome="Passed" if expected==0 else "Failed"
        assert test.get("outcome")==outcome
        proof.update(trx=str(trx.relative_to(out)),sha256=digest(trx.read_bytes()),outcome=outcome)
    else:
        proof["findings"]=sorted({line.decode() for data in (proc.stdout,proc.stderr) for line in data.splitlines() if line.startswith(b"FILEMAP-")})
    return proof

def run_managed(host,env,name):
    cases={}
    def run(case,code):
        cases[case]=measure(host,env,name+"-"+case,CONTRACT["argv"],code,True)
    run("selected",0)
    changes=removed if name=="before" else [profile,binary if runner=="Darwin" else source_profile]
    for path in changes:
        dest=host/path
        data=dest.read_bytes()
        mode=dest.stat().st_mode
        dest.unlink()
        run("without-"+dest.parent.name+"-"+dest.name,2)
        dest.write_bytes(data)
        dest.chmod(mode)
    if name=="after":
        dest=host/changes[-1]
        data=dest.read_bytes()
        dest.write_text(CONTRACT["previous_profiles"][changes[-1]])
        run("previous-component",2)
        dest.write_bytes(data)
    run("restored",0)
    return cases

results={}
managed={}
for name,ref in states.items():
    with tempfile.TemporaryDirectory(dir=tmp) as td:
        host=Path(td)/"host"
        subprocess.run(["git","worktree","add","--quiet","--detach",host,ref],check=True)
        try:
            env=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":str(host),"MISE_CEILING_PATHS":td,"MISE_ACTIVATE_AGGRESSIVE":"1"}
            pin=host/"Meta/tools-release.json"
            installed=not name.startswith("retired-")
            assert pin.exists()==installed and not (host/"tools").exists()
            if installed:
                expected=CONTRACT["old" if name=="before" else "new"]
                assert json.loads(pin.read_bytes())==expected
            for path,sha in CONTRACT["profile_hashes"].items():
                if path!=profile or name not in ("before","retired-before"):
                    assert digest((host/path).read_bytes())==sha
            rows={}
            for label,args in routes.items():
                rows[label]=measure(host,env,name+"-"+label,args,0 if name in ("before","after") else 2)
            assert rows["direct"]["findings"]==rows["registered"]["findings"]
            results[name]=rows
            if installed:
                assert (host/"tools/.release-sha256").read_text().strip()==expected["sha256"]
                assert all((host/p).exists()==(name=="before") for p in removed)
            else:assert not (host/"tools").exists()
            if name in ("before","after"):
                assert digest((host/CONTRACT["wrapper"]).read_bytes())==CONTRACT["wrapper_hashes"][name]
                managed[name]=run_managed(host,env,name)
        finally:
            subprocess.run(["git","worktree","remove","--force",host],check=True)
def findings(key):return set(results[key]["direct"]["findings"])
assert not findings("before") and not findings("after")
all_missing=set()
for i,path in enumerate(removed):
    msg,=findings("restore-"+str(i))
    assert msg.startswith("FILEMAP-PATTERN-EMPTY "+path+":")
    all_missing.add(msg)
assert findings("restore-both")==all_missing
assert findings("retired-before")-findings("retired-after")==all_missing and not findings("retired-after")-findings("retired-before")
assert all_missing<findings("neighbor") and any(CONTRACT["neighbor"] in v for v in findings("neighbor")-all_missing)
(out/"results.json").write_text(json.dumps(dict(states=states,mode=os.environ["SECTION_MODE"],runner=runner,arch=platform.machine(),observations=results,removed=sorted(all_missing),managed=managed),indent=2)+"\n")
