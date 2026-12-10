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
        assembly = project_assembly(project)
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
                if project=="Truth":
                    assert owners[key].resolve()==truth_assembly
                elif project=="Scribe":
                    assert owners[key].resolve()==scribe_assembly
                else:
                    assert owners[key].parent.parts[-2:] == ("project-tests", "assemblies")
                tests[key] = [r.attrib["testName"], r.attrib["outcome"]]
                if r.attrib["outcome"] == "Failed":
                    failures[r.attrib["testName"]] = r.findtext(".//{*}Message")
            markers = sorted(line for line in (result.stdout + "\n" + result.stderr).splitlines()
                             if line.startswith(("TEST_ASSEMBLY_EVIDENCE_ACCEPTED ", "TEST_EVIDENCE_FAILED ")))
            measured = dict(tests=tests, exit=result.returncode, failures=failures, markers=markers)
            (folder / "observed.json").write_text(json.dumps(measured, indent=2))
            # Historical WorktreeContract failures include disposable checkout paths.
            if project in ("WorktreeContract", "WorkflowScript", "ScriptTests", "CoreTests", "Lean") and mode == "full":
                assert set(measured["failures"])==set(expected["failures"]) and all(measured["failures"].values())
                measured_compare=measured | {"failures":sorted(measured["failures"])}
                expected_compare=expected | {"failures":sorted(expected["failures"])}
            else:
                measured_compare,expected_compare=measured,expected
            assert measured_compare == expected_compare, (label, project, mode, result.returncode,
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
apply_state(next_group['states']['selected'])
later = json.loads((fixture/'later-projects.json').read_bytes())
system = {'Darwin':'macos-26', 'Linux':'ubuntu-24.04-arm'}[platform.system()]
for predecessor in later['prior']:
    apply_state(predecessor)
base = git('rev-parse','HEAD')
assert git('rev-parse','HEAD^{tree}') == later['previous_tree']
batch.setdefault('filters',{})['Lean'] = 'DisplayName~source_and_policy_identity'
batch['filters']['WorktreeContract'] = 'DisplayName~test_stale_reuse_is_immediate'
for subject, proof in later['inputs'].items():
    phases = proof['platforms'][system]['cases']
    batch['projects'][subject] = phases
    for mode, expected in phases.items():
        batch['cases'][subject+'/'+mode] = {'rows':len(expected['tests'])}
all_cases = {k:v['rows'] for k,v in batch['cases'].items()}
installed_profile = host / 'Meta/admission-test-project/mise.toml'

def project_assembly(subject):
    return {'Truth':'Trureturing.Truth.Tests', 'ArchitectureTests':'StrataLint.ArchitectureTests',
            'ScriptTests':'StrataLint.ScriptTests', 'CoreTests':'StrataLint.Tests'}.get(subject,'StrataLint.'+subject+'.Tests')

def filtered(subject, phase, expression, expected):
    assembly=project_assembly(subject)
    folder=out/phase
    folder.mkdir()
    args=['make','test-project',f'TEST_PROJECT=tools/tests/{assembly}/{assembly}.csproj']
    if expression: args.append('TEST_FILTER='+expression)
    result=subprocess.run(args,cwd=host,env=env|{'TEST_RESULTS_DIRECTORY':str(folder)},capture_output=True)
    (folder/'stdout').write_bytes(result.stdout)
    (folder/'stderr').write_bytes(result.stderr)
    files=list(folder.glob('invocation.*/*.trx'))
    actual={}
    for file in files:
        for row in ElementTree.parse(file).findall('.//{*}UnitTestResult'):
            assert row.attrib['testId'] not in actual
            actual[row.attrib['testId']]=[row.attrib['testName'],row.attrib['outcome']]
    assert result.returncode==expected['exit'] and actual==expected['tests']
    if expected['tests']:assert len(files)==1
    else:
        assert not files
        marker={'scribe-withdrawn':b'truth-test-project','scribe-profile-withdrawn':b'scribe-test-project'}.get(phase,b'select a published canonical project')
        assert marker in result.stderr
    (folder/'observed.json').write_text(json.dumps(dict(exit=result.returncode,tests=actual)))

def control_subject(subject):
    proof=later['inputs'][subject]['platforms'][system]
    material=later['inputs'][subject].get('material')
    if material:
        from contextlib import ExitStack
        logical=material['logical']
        target=host/logical
        assert not target.exists() and not git('ls-files','--',logical)
        trx,=(out/('selected-'+subject+'-filtered')).glob('invocation.*/*.trx')
        dll=Path(ElementTree.parse(trx).find('.//{*}TestMethod').attrib['codeBase']).resolve(strict=True)
        issued=dll.parents[1]/material['category']/logical
        data=issued.read_bytes()
        assert hashlib.sha256(data).hexdigest()==material['sha256']
        assert bool(issued.stat().st_mode & 0o111)==material['executable']
        case,=proof['cases']['filtered']['tests'].values()
        expression=batch['filters'].get(subject,'FullyQualifiedName='+case[0])
        missing_dirs=[]
        for directory in target.parents:
            if directory.exists():break
            missing_dirs.append(directory)
        with ExitStack() as cleanup:
            target.parent.mkdir(parents=True,exist_ok=True)
            for directory in reversed(missing_dirs):cleanup.callback(directory.rmdir)
            cleanup.callback(target.unlink,missing_ok=True)
            target.write_bytes(data)
            target.chmod(issued.stat().st_mode & 0o777)
            git('add','-f','--',logical)
            cleanup.callback(git,'reset','--quiet','--',logical)
            for action in ('live-input','missing-input','restored-input'):
                if action=='missing-input':
                    target.unlink()
                elif action=='restored-input':
                    target.write_bytes(data)
                    target.chmod(issued.stat().st_mode & 0o777)
                phase=subject.lower()+'-'+action
                filtered(subject,phase,expression,proof['controls'][phase])
        return
    if subject=='Scribe':
        file=host/'Meta/scribe-test-project/mise.toml'
        saved=file.read_bytes()
        assert hashlib.sha256(saved).hexdigest()==later['inputs'][subject]['provider_profile']
        case,=proof['cases']['filtered']['tests'].values()
        expression='FullyQualifiedName='+case[0]
        file.unlink()
        try:
            filtered(subject,'scribe-profile-withdrawn',expression,proof['controls']['scribe-profile-withdrawn'])
        finally:
            file.write_bytes(saved)
        filtered(subject,'scribe-profile-restored',expression,proof['controls']['scribe-profile-restored'])
        return
    if subject in ('Truth','LeanCacheScript'):
        if subject=='Truth':
            file=host/'Meta/truth-test-project/mise.toml'
            assert hashlib.sha256(file.read_bytes()).hexdigest()==later['inputs'][subject]['truth_profile_sha256']
            phases=('scribe-withdrawn','scribe-restored')
            name,=proof['cases']['filtered']['tests'].values()
            expression='FullyQualifiedName='+name[0]
        else:
            file=host/'.config/mise/conf.d/reg-interface.toml'
            phases=('missing-interface','restored-interface')
            expression=None
        saved=file.read_bytes()
        file.unlink()
        try:
            filtered(subject,phases[0],expression,proof['controls'][phases[0]])
        finally:
            file.write_bytes(saved)
        filtered(subject,phases[1],expression,proof['controls'][phases[1]])
        return
    trx,=(out/('selected-'+subject+'-filtered')).glob('invocation.*/*.trx')
    dll=Path(ElementTree.parse(trx).find('.//{*}TestMethod').attrib['codeBase']).resolve(strict=True)
    if subject=='ArchitectureTests':
        install = dll.parents[2]
        profile = json.loads((host/'Meta/admission-selftest/source.json').read_bytes())
        catalog = install/'selftest-sources'/profile['source']
        assert hashlib.sha256((catalog/'inventory.json').read_bytes()).hexdigest()==profile['inventory_sha256']
        logical = 'tools/StrataLint.sln'
        digest = json.loads((catalog/'architecture.json').read_bytes())[logical]
        issued = (install/'architecture-sources'/digest).read_bytes()
        assert hashlib.sha256(issued).hexdigest()==digest
        test,=proof['cases']['filtered']['tests'].values()
        expression = 'FullyQualifiedName='+test[0]
        solution = host/logical
        assert not solution.exists() and not git('ls-files','--',logical)
        created_parent = not solution.parent.exists()
        solution.parent.mkdir(exist_ok=True)
        try:
            solution.write_text('invalid candidate solution\n')
            git('add','-f','--',logical)
            filtered(subject,'candidate-solution',expression,proof['controls']['candidate-solution'])
            solution.unlink()
            filtered(subject,'missing-solution',expression,proof['controls']['missing-solution'])
            solution.write_bytes(issued)
            filtered(subject,'restored-solution',expression,proof['controls']['restored-solution'])
        finally:
            git('reset','--quiet','--',logical)
            solution.unlink(missing_ok=True)
            if created_parent:
                solution.parent.rmdir()
        return
    cache=dll.parent.parent/'cache'
    if subject=='LeanReportScript':
        deps={'RecordsInvocationLocalBuildWork':cache/'tools/lean-inspector/build_work.py',
              'JudgeProducerReuseRequiresARunnableBundleAndPreservesFallback':cache/'tools/scripts/workflow/judge-lean-producer.sh'}
    else:
        deps={'toolchain':host/'lean-toolchain'}
        archive_names=proof['fixtures']
        actual={}
        for name,historical in archive_names.items():
            relative='project-tests/worktree/'+name.removeprefix('tools/')
            path=dll.parent.parent.parent/relative
            assert path.is_file()
            actual[name]=dict(historical=historical,installed=hashlib.sha256(path.read_bytes()).hexdigest(),path=relative)
        assert len(actual)==3
        expected_packages={'ubuntu-24.04-arm': {'project-tests/worktree/tests/StrataLint.WorktreeContract.Tests/Fixtures/stale_lifecycle_cases.py': '4d576c0449af3af66395bd59b919121c23da1505e0ef9762050639c1819e61af', 'project-tests/worktree/tests/StrataLint.WorktreeContract.Tests/Fixtures/agent_state_cases.py': '0dc2e583df97a1f93a6f7ac18fb4c899ebd6934243c762e13a516c4c41b9b191', 'project-tests/worktree/tests/StrataLint.WorktreeContract.Tests/Fixtures/agent_state_entrance_cases.py': '47c63bbb7e82667e54dc2803e74d976a0a9d99ffa4b25ac2d270d3e5cb59fb07'}, 'macos-26': {'project-tests/worktree/tests/StrataLint.WorktreeContract.Tests/Fixtures/stale_lifecycle_cases.py': '4d576c0449af3af66395bd59b919121c23da1505e0ef9762050639c1819e61af', 'project-tests/worktree/tests/StrataLint.WorktreeContract.Tests/Fixtures/agent_state_cases.py': '0dc2e583df97a1f93a6f7ac18fb4c899ebd6934243c762e13a516c4c41b9b191', 'project-tests/worktree/tests/StrataLint.WorktreeContract.Tests/Fixtures/agent_state_entrance_cases.py': '47c63bbb7e82667e54dc2803e74d976a0a9d99ffa4b25ac2d270d3e5cb59fb07'}}
        assert {v['path']:v['installed'] for v in actual.values()}==expected_packages[system]
        (out/'worktree-fixtures.json').write_text(json.dumps(actual,indent=2))
    for key,path in deps.items():
        missing=proof['controls']['missing-'+key]
        restored=proof['controls']['restored-'+key]
        test,=restored['tests'].values()
        expression='DisplayName~test_stale_reuse_is_immediate' if key=='toolchain' else 'FullyQualifiedName='+test[0]
        held=path.with_suffix(path.suffix+'.withdrawn')
        assert path.is_file() and not held.exists()
        original=hashlib.sha256(path.read_bytes()).hexdigest()
        path.rename(held)
        try:
            filtered(subject,'missing-'+key,expression,missing)
        finally:
            held.rename(path)
        assert hashlib.sha256(path.read_bytes()).hexdigest()==original
        filtered(subject,'restored-'+key,expression,restored)

states={}
for label,state in later['states'].items():
    git('checkout','--quiet','--detach',base)
    apply_state(state)
    number=measure(label,state['diagnostics'])
    if label=='selected':
        if 'Scribe' in later['inputs']:
            profile_dir=str(host/'Meta/scribe-test-project')
            tool='http:trureturing-scribe-tests'
            subprocess.run(['mise','--quiet','-C',profile_dir,'install',tool],env=env,check=True)
            scribe_assembly=(Path(subprocess.check_output(['mise','--quiet','-C',profile_dir,'where',tool],env=env,text=True).strip())/'StrataLint.Scribe.Tests.dll').resolve(strict=True)
        if 'Truth' in later['inputs']:
            profile_dir=str(host/'Meta/truth-test-project')
            subprocess.run(['mise','--quiet','-C',profile_dir,'install','http:trureturing-truth-tests'],env=env,check=True)
            truth_assembly=Path(subprocess.check_output(['mise','--quiet','-C',profile_dir,'where','http:trureturing-truth-tests'],env=env,text=True).strip()).resolve()/'Trureturing.Truth.Tests.dll'
            assert truth_assembly.is_file()
        projects=check_projects(label)
        assert projects==all_cases
        (out/'all-project-cases.json').write_text(json.dumps(projects,indent=2))
        exec((fixture/'next-research.py').read_text(),globals())
        exec((fixture/'later-support.py').read_text(),globals())
        exec((fixture/'next-gap.py').read_text(),globals())
        for subject in later['inputs']:
            control_subject(subject)
        subject=later['subject']
        phases=later['inputs'][subject]['platforms'][system]['cases']
        filtered_name,=phases['filtered']['tests'].values()
        expression=batch.get('filters',{}).get(subject,'FullyQualifiedName='+filtered_name[0])
        rollback_profile=installed_profile
        if subject=='ArchitectureTests':
            rollback_profile=host/'Meta/architecture-test-project/mise.toml'
        current=rollback_profile.read_bytes()
        old=(fixture/'later-previous.toml').read_bytes()
        assert hashlib.sha256(installed_profile.read_bytes()).hexdigest()==later['pins']['selected']
        if subject=='ArchitectureTests':
            assert hashlib.sha256(current).hexdigest()==later['inputs'][subject]['architecture_profile_sha256']
        assert hashlib.sha256(old).hexdigest()==later['pins']['old']
        try:
            rollback_profile.write_bytes(old)
            filtered(subject,'withdraw-project',expression,{'exit':2,'tests':{}})
            other={'LeanReportScript':'CliIntegration','WorktreeContract':'LeanReportScript','Truth':'WorktreeContract','LeanCacheScript':'Truth',
                   'ArchitectureTests':'LeanCacheScript','WorkflowScript':'ArchitectureTests','Scribe':'WorkflowScript',
                   'ScriptTests':'Scribe','CoreTests':'ScriptTests','Lean':'CoreTests'}[subject]
            original=batch['projects'][other]['filtered']
            name,=original['tests'].values()
            filtered(other,'previous-supported',batch.get('filters',{}).get(other,'FullyQualifiedName='+name[0]),original)
        finally:
            rollback_profile.write_bytes(current)
        filtered(subject,'restore-project',expression,phases['filtered'])
    assert not git('status','--porcelain')
    states[label]=dict(tree=state['tree'],count=number,cases={})
(out/'accepted.json').write_text(json.dumps(dict(arch=platform.machine(),states=states),indent=2))
