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
spec = json.loads((fx/"project-script-states.json").read_bytes())
owner = host.parent / "fork-protocol"
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_CEILING_PATHS=str(host.parent),
                        PYTHONDONTWRITEBYTECODE="1", SCOPE="218", REPEAT="0", SMOKE="false")

def git(*args,cwd=host):
    return subprocess.check_output(["git",*args],cwd=cwd,text=True).strip()

def apply(patch, tree):
    path = out.parent / "fork-state.patch"
    path.write_bytes(base64.b64decode((fx / patch).read_bytes(), validate=True))
    git("apply","--index","--",str(path))
    assert git("write-tree") == tree
    git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select benchmark registration state")


"""Replay the two released consumers, withholding one input at a time in a private installation."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from xml.etree import ElementTree
import json
import os
import subprocess


def check_project(host, out, local, project, selection, label, expect):
    suite = project
    location = out / label
    location.mkdir()
    target = "TEST_PROJECT=tools/tests/" + suite + "/" + suite + ".csproj"
    p = subprocess.run(["make", "test-project", target, "TEST_FILTER=" + selection],
                       cwd=host, env=local | {"TEST_RESULTS_DIRECTORY": str(location)}, capture_output=True)
    (location / "stdout").write_bytes(p.stdout)
    (location / "stderr").write_bytes(p.stderr)
    rows = {}
    for trx in location.glob("invocation.*/*.trx"):
        for case in ElementTree.parse(trx).findall(".//{*}UnitTestResult"):
            assert case.get("testId") not in rows
            rows[case.get("testId")] = [case.get("testName"), case.get("outcome")]
    if expect:
        assert p.returncode == 0 and len(rows) == expect, (label, p.returncode, rows, p.stderr[-1800:])
        assert all(row[1] == "Passed" for row in rows.values())
    return {"exit": p.returncode, "tests": rows}


def project_scripts(host, fx, out, spec, env):
    checks = spec["project_scripts"]
    with TemporaryDirectory(dir=out.parent) as temporary:
        private = Path(temporary).resolve()
        local = env | {"MISE_" + k + "_DIR": str(private / k.lower()) for k in ("DATA", "CACHE", "CONFIG", "STATE")}
        profile = host / "Meta/admission-test-project"
        mise = ["mise", "--quiet", "-C", str(profile)]
        subprocess.run([*mise, "install", "http:trureturing-admission"], cwd=host, env=local, check=True)
        driver = Path(subprocess.check_output([*mise, "which", "trureturing-admission", "--tool",
                                               "http:trureturing-admission"], cwd=host, env=local, text=True).strip()).resolve(strict=True)
        assert driver.is_relative_to(private / "data")
        installed = driver.parent
        observations = {}
        for key, c in checks.items():
            matches = {}
            for member in c["members"]:
                content = (installed / member).read_bytes()
                matches[member] = sha256(content).hexdigest()
                assert matches[member] == c["sha256"]
            data = installed / c["input"]
            assert data.is_file() and data.resolve().is_relative_to(private / "data")
            before = check_project(host, out, local, c["project"], c["filter"], key+"-present", c["cases"])
            withheld = data.with_name(data.name+".withheld")
            data.rename(withheld)
            try:
                rejected = check_project(host, out, local, c["project"], c["filter"], key+"-withdrawn", 0)
                assert rejected["exit"] != 0 and not rejected["tests"], rejected
                error = (out / (key+"-withdrawn") / "stderr").read_bytes() + (out / (key+"-withdrawn") / "stdout").read_bytes()
                assert c["input"].split("/")[-1].encode() in error, error[-1400:]
            finally:
                withheld.rename(data)
            restored = check_project(host, out, local, c["project"], c["filter"], key+"-restored", c["cases"])
            assert restored == before
            observations[key] = {"present": before, "withheld": rejected, "restored": restored, "archives": matches,
                                 "input_sha256": sha256(data.read_bytes()).hexdigest()}
        (out/"project-script-cases.json").write_text(json.dumps({"tree": spec["selected_tree"], "rows": observations}))

"""Check the historical observer consumed by ReportSupervisor and the current CI command wrapper."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess


def exercise_observer(host, out, spec, env):
    evidence = spec['observer']
    archives = evidence['archives']
    assembly = 'StrataLint.ReportSupervisor.Tests'
    selection = 'FullyQualifiedName~RunnerDiagnosticsTests.OptInObservationPreservesBusinessAndReapsObservers'
    with TemporaryDirectory(dir=out.parent) as temporary:
        private = Path(temporary).resolve()
        local = env | {'MISE_'+k+'_DIR':str(private/k.lower()) for k in ('DATA','CACHE','CONFIG','STATE')}
        mise = ['mise','--quiet','-C',str(host/'Meta/admission-test-project')]
        subprocess.run([*mise,'install','http:trureturing-admission'],cwd=host,env=local,check=True)
        driver = Path(subprocess.check_output([*mise,'which','trureturing-admission','--tool','http:trureturing-admission'],cwd=host,env=local,text=True).strip()).resolve(strict=True)
        member = driver.parent/'project-tests/report-supervisor/inputs'/evidence['path']
        assert member.is_relative_to(private/'data') and not (host/evidence['path']).exists()
        digest = sha256(member.read_bytes()).hexdigest()
        assert all(digest==value for value in archives.values())
        present = check_project(host,out,local,assembly,selection,'observer-present',13)
        assert present['tests']==evidence['tests']
        saved = private/'original-observer'
        member.rename(saved)
        try:
            missing = check_project(host,out,local,assembly,selection,'observer-withdrawn',0)
            errors = (out/'observer-withdrawn/stdout').read_bytes()+(out/'observer-withdrawn/stderr').read_bytes()
            assert missing['exit'] != 0
            assert b'runner-diagnostics.py' in errors or any(row[1]=='Failed' for row in missing['tests'].values()), errors[-1600:]
        finally:
            saved.rename(member)
        recovered = check_project(host,out,local,assembly,selection,'observer-restored',13)
        assert recovered == present
    sf = '.github/actions/lean-compile-layer/measure.sh'
    source = (host/'.github/workflows/ci-current.yml').read_text()
    guard = 'if [[ "$STRATALINT_RUNNER_DIAGNOSTICS" == true ]]; then'
    choice = source.split(guard,1)[1].split('fi',1)[0]
    assert choice.strip().splitlines()[0].strip()=='bash '+sf+' --report "${check[@]}"'
    assert choice.strip().splitlines()[-1].strip()=='"${check[@]}"'
    assert sha256((host/sf).read_bytes()).hexdigest()==evidence['measurement_sha256']
    # Use an observed child long enough to take the first resource sample.
    business = 'sleep 2; echo observer-business; exit "$1"'
    command = ['bash','-c',business,'actual-child']
    current = {}
    for code in (0,19):
        for mode, args in [('direct',command),('observed',['bash',sf,'--report',*command])]:
            result = subprocess.run([*args,str(code)],cwd=host,env=env,capture_output=True,timeout=45)
            lines = result.stdout.splitlines()
            assert result.returncode == code and lines.count(b'observer-business')==1
            readings = [json.loads(line.split(b' ',1)[1]) for line in lines if line.startswith(b'LEAN_RUNNER_RESOURCES ')]
            assert bool(readings)==(mode=='observed') and all(x['disk_total_bytes']>0 for x in readings)
            current[mode+'-'+str(code)]=dict(exit=result.returncode,readings=len(readings),stdout_sha256=sha256(result.stdout).hexdigest())
            (out/f'observer-ci-{mode}-{code}.stdout').write_bytes(result.stdout)
            (out/f'observer-ci-{mode}-{code}.stderr').write_bytes(result.stderr)
    (out/'observer-165.json').write_text(json.dumps(dict(tree=spec['selected_tree'],digest=digest,present=present,withdrawn=missing,restored=recovered,ci=current),indent=2)+'\n')

assert git("rev-parse","HEAD")==spec["original"]
git("update-ref","refs/remotes/origin/dev",spec["base"])
apply("scripts-parent.b64",spec["previous_tree"])
apply(spec["states"]["selected"]["patch"],spec["selected_tree"])
spec=json.loads((fx/"germ-113-binding.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==spec["predecessor_tree"]
apply("germ-113-install.b64",spec["previous_tree"])
apply(spec["states"]["selected"]["patch"],spec["selected_tree"])
spec=json.loads((fx/"observer-binding.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==spec["previous_tree"]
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
        exercise_observer(host,out,spec,env)
    assert not git("status","--porcelain") and not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    observed[label]=dict(tree=state["tree"],count=len(state["diagnostics"]),cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=observed)))
