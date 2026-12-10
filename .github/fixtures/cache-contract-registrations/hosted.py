import sys
"""Measure both public FILEMAP entries at each reviewed registration change."""
import json
import os
from pathlib import Path
import platform
import subprocess

fixture = Path(__file__).resolve().parent
plan = json.loads((fixture / "binding.json").read_bytes())
host = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations"
out.mkdir()
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(host.parent),
                    "MISE_ACTIVATE_AGGRESSIVE": "1", "PYTHONDONTWRITEBYTECODE": "1"}

def git(*args, **kwargs):
    return subprocess.check_output(["git", *args], **kwargs).decode().strip()

def measure(label, expected):
    assert not git("status", "--porcelain")
    assert not (host / "tools").exists() and not (host / "Meta/tools-release.json").exists()
    assert not list((host / "build/tools-releases").glob("*.tar.gz"))
    for target, argv in (("direct", ["make", "filemap-conform"]), ("registered", ["make", "ci-unit", "UNIT=filemap"])):
        proc = subprocess.run(argv, cwd=host, env=env, capture_output=True)
        (out / (label + "-" + target + ".stdout")).write_bytes(proc.stdout)
        (out / (label + "-" + target + ".stderr")).write_bytes(proc.stderr)
        lines = (proc.stdout + b"\n" + proc.stderr).splitlines()
        observed = sorted(line.decode() for line in lines if line.startswith(b"FILEMAP-"))
        assert not any(line.startswith(b"INFRASTRUCTURE_FAILURE") for line in lines)
        assert proc.returncode == 2 and observed == sorted(expected), (label,target,len(observed),len(expected))
    assert not git("status", "--porcelain")
    return len(expected)

assert git("rev-parse", "HEAD") == plan["original"]
git("update-ref", "refs/remotes/origin/dev", plan["base"])
from xml.etree import ElementTree
spec = json.loads((fixture / "repositoryconfiguration.json").read_bytes())
for item in plan["steps"]:
    git("apply", "--index", "--", str(fixture / (str(item["pr"]) + ".patch")))
    assert git("write-tree") == item["tree"]
    git("-c", "user.name=Qualification", "-c", "user.email=qualification@localhost",
        "commit", "-qm", "Apply previously qualified cache registration " + str(item["pr"]))
queue = json.loads((fixture/"queue.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == queue["previous_tree"]
git("apply","--index","--",str(fixture/"queue.patch"))
assert git("write-tree") == queue["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost",
    "commit","-qm","Replay the qualified contribution queue registration")
evidence = json.loads((fixture/"evidence.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == evidence["previous_tree"]
git("apply","--index","--",str(fixture/"evidence.patch"))
assert git("write-tree") == evidence["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Apply the released TestEvidence registration")
previous_step = json.loads((fixture/"configuration.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == previous_step["previous_tree"]
git("apply","--index","--",str(fixture/"configuration.patch"))
assert git("write-tree") == previous_step["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Apply the verified Configuration withdrawal")
prev = json.loads((fixture/"filemap.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == prev["previous_tree"]
git("apply","--index","--",str(fixture/"filemap.patch"))
assert git("write-tree") == prev["selected_tree"] == spec["predecessor_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the FileMap withdrawal")
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"repositoryconfiguration-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the adopted project test release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"repositoryconfiguration.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted RepositoryConfiguration registration removal")
spec=json.loads((fixture/"rules.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"rules-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the Rules release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"rules.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted Rules registration removal")
spec=json.loads((fixture/"engine.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"engine-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the Engine release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"engine.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted Engine registration removal")
spec=json.loads((fixture/"repositorycontract.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"repositorycontract-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the RepositoryContract release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"repositorycontract.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted RepositoryContract registration removal")
spec=json.loads((fixture/"resourceobservation.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"resourceobservation-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the ResourceObservation release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"resourceobservation.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted ResourceObservation registration removal")
spec=json.loads((fixture/"repositorytopology.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"repositorytopology-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the RepositoryTopology release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"repositorytopology.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted RepositoryTopology registration removal")
spec=json.loads((fixture/"reportsupervisor.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"reportsupervisor-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the ReportSupervisor release")
assert git("rev-parse","HEAD^{tree}")==spec["previous_tree"]
git("apply","--index","--",str(fixture/"reportsupervisor.patch"))
assert git("write-tree")==spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the ReportSupervisor withdrawal")
batch=json.loads((fixture/"four.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==batch["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"four-pin.toml").read_bytes())
(host/"Makefile").write_bytes((fixture/"four-Makefile").read_bytes())
git("add","--","Makefile","Meta/admission-test-project/mise.toml")
assert git("write-tree")==batch["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Use the released test package")
base=git("rev-parse","HEAD")
def check_projects(label):
    counts = {}
    for project, phases in batch["projects"].items():
        assembly = "StrataLint." + project + ".Tests"
        for mode, expected in phases.items():
            folder = out / (label + "-" + project + "-" + mode)
            args = ["make", "test-project", f"TEST_PROJECT=tools/tests/{assembly}/{assembly}.csproj"]
            if mode == "filtered":
                name, = [row[0] for row in expected["tests"].values()]
                expression = batch.get("filters", {}).get(project, "FullyQualifiedName=" + name)
                args.append("TEST_FILTER=" + expression)
            elif mode == "empty":
                args.append("TEST_FILTER=FullyQualifiedName=Documented.Missing.Scenario")
            result = subprocess.run(args, cwd=host, env=env | {"TEST_RESULTS_DIRECTORY": str(folder)},
                                    capture_output=True, text=True, timeout=900)
            folder.mkdir(parents=True, exist_ok=True)
            (folder / "stdout").write_text(result.stdout)
            (folder / "stderr").write_text(result.stderr)
            trx, = folder.glob("invocation.*/*.trx")
            doc = ElementTree.parse(trx)
            owners = {r.attrib["id"]: Path(r.find("{*}TestMethod").attrib["codeBase"])
                      for r in doc.findall(".//{*}UnitTest")}
            tests = {}
            failures = {}
            for r in doc.findall(".//{*}UnitTestResult"):
                key = r.attrib["testId"]
                assert key not in tests and owners[key].name == assembly + ".dll"
                assert owners[key].parent.parts[-2:] == ("project-tests", "assemblies")
                tests[key] = [r.attrib["testName"], r.attrib["outcome"]]
                if r.attrib["outcome"] == "Failed":
                    failures[r.attrib["testName"]] = r.findtext(".//{*}Message")
            markers = sorted(line for line in (result.stdout + "\n" + result.stderr).splitlines()
                             if line.startswith(("TEST_ASSEMBLY_EVIDENCE_ACCEPTED ", "TEST_EVIDENCE_FAILED ")))
            measured = dict(tests=tests, exit=result.returncode, failures=failures, markers=markers)
            (folder / "observed.json").write_text(json.dumps(measured, indent=2))
            assert measured == expected, (label, project, mode, result.returncode,
                {k:v for k,v in tests.items() if v != expected["tests"].get(k)}, failures, markers)
            counts[project + "/" + mode] = len(tests)
    return counts

git("apply", "--index", "--", str(fixture / batch["states"]["selected"]["patch"]))
assert git("write-tree") == batch["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Apply the Cache.Release cohort")
base = git("rev-parse","HEAD")
combined = json.loads((fixture/"joined-research.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == combined["previous_tree"]
research = __import__("runpy").run_path(str(fixture/"research-exercise.py"))
git("apply", "--index", "--", str(fixture / combined["states"]["selected"]["patch"]))
assert git("write-tree") == combined["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the measured Cache.Release and research tree")
base = git("rev-parse","HEAD")
full = json.loads((fixture/"joint-readers.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == full["previous_tree"]
import runpy
from tempfile import TemporaryDirectory
journals = runpy.run_path(str(fixture/"screening-read.py"))["exercise"]
fixture_readers = runpy.run_path(str(fixture/"research-fixture-read.py"))["exercise"]
git("apply","--index","--",str(fixture/full["states"]["selected"]["patch"]))
assert git("write-tree")==full["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Resume the verified research selection")
base=git("rev-parse","HEAD")
full=json.loads((fixture/"merged-playbook.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==full["previous_tree"]
research_parent_cases=set(batch["cases"])
batch.update(json.loads((fixture/"nine-projects.json").read_bytes()))
assert len(batch["projects"])==9
# Restore the selected project/reader tree and its shared helper successor from the accepted inputs.
def apply_state(state):
    if state['patch']:
        git('apply','--index','--',str(fixture/state['patch']))
        assert git('write-tree')==state['tree']
        git('-c','user.name=Qualification','-c','user.email=qualification@localhost','commit','-qm','Exercise the recorded host selection')
    assert git('rev-parse','HEAD^{tree}')==state['tree']

apply_state(full['states']['selected'])
apply_state(full['support']['state'])
base=git('rev-parse','HEAD')
next_group=json.loads((fixture/'next-projects.json').read_bytes())
assert git('rev-parse','HEAD^{tree}')==next_group['previous_tree']
batch['projects'].update(next_group['project_cases'])
for project,phases in next_group['project_cases'].items():
    for mode,proof in phases.items():
        batch['cases'][project+'/'+mode]={'rows':len(proof['tests'])}
native_spec=next_group
exec((fixture/'next-native.py').read_text(),globals())
select_native_reports()
research_inputs=full
old_projects=dict(batch['projects'])
all_cases={key:v['rows'] for key,v in batch['cases'].items()}
branch=json.loads((fixture/'combined-branches.json').read_bytes())
helpers=json.loads((fixture/'support-replay.json').read_bytes())
assert git('rev-parse','HEAD^{tree}')==branch['previous_tree']
system={'Linux':'ubuntu-24.04-arm','Darwin':'macos-26'}[platform.system()]
from hashlib import sha256
import hashlib
def check_helpers(expected_groups=8, result_name='eight-helpers.json'):
    # Locate the actual install selected by Make. The native command writes its DLL path in TRX.
    trx,=(out/'selected-HeaderScript-filtered').glob('invocation.*/*.trx')
    binary=Path(ElementTree.parse(trx).find('.//{*}TestMethod').get('codeBase')).resolve(strict=True).parent
    profile=json.loads((host/'Meta/admission-selftest/source.json').read_bytes())
    catalog=json.loads((binary.parents[1]/'selftest-sources'/profile['source']/'architecture.json').read_bytes())
    catalog_file='common-sources.json' if expected_groups==1 else 'observed-architecture-inputs.json'
    historic=json.loads((fixture/catalog_file).read_bytes())[profile['source']]
    assert len(historic)==expected_groups
    for files in historic.values():
        for path,digest in files.items():
            assert not (host/path).exists() and catalog[path]==digest
            assert sha256((binary.parents[1]/'architecture-sources'/digest).read_bytes()).hexdigest()==digest
    receipt={}
    for helper,entry in helpers['cases'].items():
        suite=entry['suite']
        wanted=entry['platforms'][system]
        library=binary/(helper+'.dll')
        assert sha256(library.read_bytes()).hexdigest()==wanted['helper']
        deps=json.loads((binary/(suite+'.deps.json')).read_bytes())
        targets=deps['targets'][deps['runtimeTarget']['name']]
        owner,=[v for k,v in targets.items() if k.startswith(suite+'/')]
        assert helper+'.dll' in targets[helper+'/'+owner['dependencies'][helper]]['runtime']
        backup=library.with_suffix('.withheld')
        checks={}
        def test(phase):
            folder=out/helper/phase
            folder.mkdir(parents=True)
            argv=['make','test-project',f'TEST_PROJECT=tools/tests/{suite}/{suite}.csproj','TEST_FILTER=FullyQualifiedName='+entry['method']]
            r=subprocess.run(argv,cwd=host,env=env|{'TEST_RESULTS_DIRECTORY':str(folder)},capture_output=True,timeout=300)
            (folder/'stdout').write_bytes(r.stdout)
            (folder/'stderr').write_bytes(r.stderr)
            trx,=folder.glob('invocation.*/*.trx')
            xml=ElementTree.parse(trx)
            rows={t.attrib['testId']:[t.attrib['testName'],t.attrib['outcome']] for t in xml.findall('.//{*}UnitTestResult')}
            assert rows and all(Path(t.attrib['codeBase']).resolve()==binary/(suite+'.dll') for t in xml.findall('.//{*}TestMethod'))
            if phase=='withdrawn':
                assert r.returncode!=0 and all(v[1]=='Failed' for v in rows.values()) and helper.encode() in (trx.read_bytes()+r.stdout+r.stderr)
            else:
                assert r.returncode==0 and rows==wanted['cases']
            return dict(exit=r.returncode,tests=rows,trx=sha256(trx.read_bytes()).hexdigest())
        checks['present']=test('present')
        assert not backup.exists()
        library.rename(backup)
        try: checks['withdrawn']=test('withdrawn')
        finally: backup.rename(library)
        assert sha256(library.read_bytes()).hexdigest()==wanted['helper']
        checks['restored']=test('restored')
        receipt[helper]=checks
    (out/result_name).write_text(json.dumps(receipt,indent=2))

apply_state(branch['states']['selected'])
base=git('rev-parse','HEAD')
branch=json.loads((fixture/'final-branches.json').read_bytes())
assert git('rev-parse','HEAD^{tree}')==branch['previous_tree']
apply_state(branch["states"]["selected"])
base=git("rev-parse","HEAD")
branch=json.loads((fixture/"inspector-plan.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==branch["previous_tree"]
apply_state(branch["states"]["selected"])
branch=json.loads((fixture/"journal-generality.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==branch["predecessor_tree"]
apply_state(dict(patch="journal-generality-install.patch",tree=branch["previous_tree"]))
base=git("rev-parse","HEAD")
apply_state(branch["states"]["selected"])
branch=json.loads((fixture/"prior-art-joined.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==branch["predecessor_tree"]
apply_state(dict(patch="prior-art-guides.patch",tree=branch["previous_tree"]))
base=git("rev-parse","HEAD")
apply_state(branch["states"]["selected"])
branch=json.loads((fixture/"joined-surface.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==branch["predecessor_tree"]
import base64
(fixture/"joined-surface-install.patch").write_bytes(base64.b64decode((fixture/"joined-surface-install.patch.b64").read_bytes(),validate=True))
apply_state(dict(patch="joined-surface-install.patch",tree=branch["previous_tree"]))
base=git("rev-parse","HEAD")
apply_state(branch["states"]["selected"])
branch=json.loads((fixture/"dispatch-joined.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==branch["predecessor_tree"]
import base64
(fixture/"dispatch-adoption.patch").write_bytes(base64.b64decode((fixture/"dispatch-adoption.patch.b64").read_bytes(),validate=True))
apply_state(dict(patch="dispatch-adoption.patch",tree=branch["previous_tree"]))
base=git("rev-parse","HEAD")
states = {}
for label, state in branch["states"].items():
    git("checkout", "--quiet", "--detach", base)
    apply_state(state)
    count = measure(label, state["diagnostics"])
    if label == "selected":
        script=fixture/"dispatch-selected.py"
        exec(compile(script.read_text(),str(script),"exec"),dict(globals()))
        script=fixture/"recheck-judge-surface.py"
        exec(compile(script.read_text(),str(script),"exec"),dict(globals()))
        for name in ("index","external","repository"):
            script=fixture/("recheck-prior-"+name+".py")
            exec(compile(script.read_text(),str(script),"exec"),dict(globals()))
        for name in ("journal","generality"):
            script=fixture/("retirement-"+name+".py")
            exec(compile(script.read_text(),str(script),"exec"),dict(globals()))
        import runpy
        runpy.run_path(str(fixture/"inspector-on-host.py"))["check_inspector"](host,fixture,out,env)
        projects = check_projects(label)
        assert projects == all_cases
        (out/"all-project-cases.json").write_text(json.dumps(projects, indent=2))
        exec((fixture/"next-research.py").read_text(), globals())
        exec((fixture/"next-gap.py").read_text(), globals())
        assert git("rev-parse","HEAD^{tree}")==branch["selected_tree"]
        subprocess.run([sys.executable,fixture/"frozen-business.py"],cwd=host.parent/"frozen-subject",env=env,check=True)
        check_helpers()
        exec((fixture/"shared-previous-helper.py").read_text(), globals())
        original_helpers = helpers
        helpers = json.loads((fixture/'common-support-replay.json').read_bytes())
        try:
            check_helpers(1,'common-support.json')
        finally:
            helpers = original_helpers

    assert not git("status", "--porcelain")
    states[label] = dict(tree=state["tree"],count=count,cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=states),indent=2))
