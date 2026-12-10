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

"""Exercise both installed owners of the same historical report-consumer script."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess


def exercise_consumer(host,out,spec,env):
    expected=spec['consumer'];path=expected['path']
    assert not (host/path).exists() and not (host/'Meta/tools-release.json').exists()
    with TemporaryDirectory(dir=out.parent) as tmp:
        private=Path(tmp).resolve()
        local=env|{'MISE_'+k+'_DIR':str(private/k.lower()) for k in ('CONFIG','DATA','CACHE','STATE')}
        binaries={}
        for name,tool in [('scoped-report-workspace','trureturing-compiled-judge-runtime'),('admission-test-project','trureturing-admission')]:
            mise=['mise','--quiet','-C',str(host/'Meta'/name)]
            subprocess.run([*mise,'install','http:'+tool],cwd=host,env=local,check=True)
            executable=Path(subprocess.check_output([*mise,'which',tool,'--tool','http:'+tool],cwd=host,env=local,text=True).strip()).resolve(strict=True)
            assert executable.is_relative_to(private/'data')
            binaries[name]=executable.parent
        members={'ReportSupervisor':binaries['scoped-report-workspace']/path,'WorkflowScript':binaries['admission-test-project']/'project-tests/workflow'/path}
        observations={}
        for name,member in members.items():
            bound=expected['cases'][name];selection=bound['filter'];tests=bound['tests'];assembly='StrataLint.'+name+'.Tests'
            assert sha256(member.read_bytes()).hexdigest()==expected['digest'] and member.is_file()
            present=check_project(host,out,local,assembly,selection,name+'-present',len(tests));assert present['tests']==tests
            temp=private/('withheld-'+name);member.rename(temp)
            try:
                missing=check_project(host,out,local,assembly,selection,name+'-withheld',0)
                assert missing['exit']!=0
            finally:temp.rename(member)
            restored=check_project(host,out,local,assembly,selection,name+'-restored',len(tests));assert restored==present
            observations[name]=dict(present=present,withheld=missing,restored=restored,digest=sha256(member.read_bytes()).hexdigest())
    (out/'consumer-164.json').write_text(json.dumps(dict(tree=spec['selected_tree'],cases=observations),indent=2)+'\n')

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
apply(spec["states"]["selected"]["patch"],spec["selected_tree"])
spec=json.loads((fx/"consumer-binding.json").read_bytes())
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
        exercise_consumer(host,out,spec,env)
    assert not git("status","--porcelain") and not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    observed[label]=dict(tree=state["tree"],count=len(state["diagnostics"]),cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=observed)))
