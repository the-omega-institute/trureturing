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

"""Replay the historical test programs that execute or refer to the report-input helper."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import shlex


def exercise_input(host, out, spec, env):
    bound = spec['input_helper']
    assert not (host / bound['path']).exists() and not (host / 'Meta/tools-release.json').exists()
    with TemporaryDirectory(dir=out.parent) as tmp:
        private = Path(tmp).resolve()
        local = env | {'MISE_'+k+'_DIR': str(private/k.lower()) for k in ('CONFIG','DATA','CACHE','STATE')}
        mise = ['mise', '--quiet', '-C', str(host/'Meta/admission-test-project')]
        subprocess.run([*mise, 'install', 'http:trureturing-admission'], cwd=host, env=local, check=True)
        driver = Path(subprocess.check_output([*mise, 'which', 'trureturing-admission', '--tool', 'http:trureturing-admission'],
                                             cwd=host, env=local, text=True).strip()).resolve(strict=True)
        assert driver.is_relative_to(private/'data')
        folders = {'LeanReportScript': 'cache', 'WorkflowScript': 'workflow'}
        members = {p: driver.parent/'project-tests'/folder/bound['path'] for p, folder in folders.items()}
        assert all(sha256(member.read_bytes()).hexdigest() == bound['digest'] for member in members.values())
        consumer = members['WorkflowScript'].with_name('report-consumer.sh')
        assert sha256(consumer.read_bytes()).hexdigest() == bound['text_reader'] and bound['path'] in consumer.read_text()
        observer = private/'observe-bash.sh'
        observer.write_text('if [[ "$0" == "$REPORT_INPUT_TEST_PROGRAM" ]]; then\n'
                            '  printf "%s\\n" "${1-}" >> "$REPORT_INPUT_TEST_TRACE"\nfi\n')
        activities = {}
        for project, member in members.items():
            assembly = 'StrataLint.' + project + '.Tests'
            cases = bound['cases'][project]
            history = {}
            for state in ('present', 'withheld', 'restored'):
                trace = out / (project+'-'+state+'.calls')
                trace.touch()
                observed_env = local | {'BASH_ENV': str(observer), 'REPORT_INPUT_TEST_TRACE': str(trace),
                                        'REPORT_INPUT_TEST_PROGRAM': str(member)}
                backup = private / ('original-'+project)
                if state == 'withheld':
                    member.rename(backup)
                try:
                    result = check_project(host, out, observed_env, assembly, cases['filter'], project+'-'+state,
                                           0 if state == 'withheld' else len(cases['tests']))
                finally:
                    if state == 'withheld':
                        backup.rename(member)
                calls = trace.read_text().splitlines()
                if state == 'withheld':
                    assert result['exit'] != 0
                    folder = out / (project+'-'+state)
                    records = [folder/'stderr', folder/'stdout', *folder.glob('invocation.*/*.trx')]
                    if project == 'LeanReportScript':
                        assert set(result['tests']) == set(cases['tests'])
                        assert all(x[1] == 'Failed' for x in result['tests'].values())
                        assert any(b'127' in file.read_bytes() for file in records)
                    else:
                        assert any(bound['path'].encode() in file.read_bytes() for file in records)
                else:
                    assert result['tests'] == cases['tests']
                    if project == 'WorkflowScript':
                        assert not calls
                history[state] = dict(result=result, calls=calls)
            assert history['present']['result'] == history['restored']['result']
            if project == 'LeanReportScript':
                normal = member.read_bytes()
                assert sha256(normal).hexdigest() == bound['digest']
                first, body = normal.split(b'\n', 1)
                trace = out/'LeanReportScript-traced.calls'
                trace.touch()
                statement = ('printf "%s\\n" "$1" >> ' + shlex.quote(str(trace)) + '\n').encode()
                try:
                    member.write_bytes(first+b'\n'+statement+body)
                    traced = check_project(host,out,local,assembly,cases['filter'],'LeanReportScript-traced',len(cases['tests']))
                finally:
                    member.write_bytes(normal)
                calls = trace.read_text().splitlines()
                assert traced == history['present']['result']
                assert {'address','modules','producer-paths','scribe-producer-paths'} <= set(calls), calls
                assert sha256(member.read_bytes()).hexdigest() == bound['digest']
                history['traced'] = dict(result=traced, calls=calls)
            activities[project] = history
    (out/'input-162.json').write_text(json.dumps(dict(tree=spec['selected_tree'], cases=activities), indent=2)+'\n')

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
apply(spec["states"]["selected"]["patch"],spec["selected_tree"])
spec=json.loads((fx/"input-binding.json").read_bytes())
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
        exercise_input(host,out,spec,env)
    assert not git("status","--porcelain") and not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    observed[label]=dict(tree=state["tree"],count=len(state["diagnostics"]),cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=observed)))
