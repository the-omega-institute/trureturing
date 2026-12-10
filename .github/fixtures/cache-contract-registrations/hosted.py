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
states={}
for label, state in next_group['states'].items():
    git('checkout','--quiet','--detach',base)
    apply_state(state)
    number=measure(label,state['diagnostics'])
    if label=='selected':
        projects=check_projects(label)
        assert projects==all_cases
        (out/'all-project-cases.json').write_text(json.dumps(projects,indent=2))
        exec((fixture/'next-research.py').read_text(),globals())
        exec((fixture/'next-support.py').read_text(),globals())
        exec((fixture/'next-gap.py').read_text(),globals())
        # Both reversals use the actual predecessor profile. All commands enter through public Make.
        original_profile=host/'Meta/admission-test-project/mise.toml'
        issued=original_profile.read_bytes()
        assert hashlib.sha256(issued).hexdigest()==next_group['profile_hashes']['CliIntegration']
        def run_filtered(subject, phase, success):
            folder=out/phase
            folder.mkdir()
            assembly='StrataLint.'+subject+'.Tests'
            proof=next_group['project_cases'][subject]['filtered']['tests']
            accepted,=proof
            method=proof[accepted][0]
            proc=subprocess.run(['make','test-project','TEST_PROJECT=tools/tests/'+assembly+'/'+assembly+'.csproj','TEST_FILTER=FullyQualifiedName='+method],cwd=host,env=env|{'TEST_RESULTS_DIRECTORY':str(folder)},capture_output=True)
            (folder/'stdout').write_bytes(proc.stdout);(folder/'stderr').write_bytes(proc.stderr)
            paths=list(folder.glob('invocation.*/*.trx'))
            if success:
                path,=paths
                row,=ElementTree.parse(path).findall('.//{*}UnitTestResult')
                assert proc.returncode==0 and [row.get('testName'),row.get('outcome')]==proof[accepted] and row.get('testId')==accepted
            else:
                assert proc.returncode==2 and not paths and b'select a published canonical project' in proc.stderr
            (folder/'measured.json').write_text(json.dumps(dict(exit=proc.returncode,tests=proof if success else {})))
        try:
            for subject,pin in [('CliIntegration','DeclaredTemplate'),('DeclaredTemplate','PlaybookScript')]:
                predecessor=(fixture/('next-'+pin+'.toml')).read_bytes()
                assert hashlib.sha256(predecessor).hexdigest()==next_group['profile_hashes'][pin]
                original_profile.write_bytes(predecessor)
                run_filtered(subject,'pin-withdraw-'+subject,False)
                if subject=='CliIntegration':run_filtered('DeclaredTemplate','previous-still-supported',True)
                original_profile.write_bytes(issued)
                run_filtered(subject,'pin-restore-'+subject,True)
        finally:
            original_profile.write_bytes(issued)
    if label.startswith('restore-') and label.removeprefix('restore-') in old_projects:
        subject=label.removeprefix('restore-')
        batch['projects']={subject:old_projects[subject]}
        try:assert check_projects(label)=={k:v for k,v in all_cases.items() if k.startswith(subject+'/')}
        finally:batch['projects']=dict(old_projects)
    assert not git('status','--porcelain')
    states[label]=dict(tree=state['tree'],count=number,cases={})
(out/'accepted.json').write_text(json.dumps(dict(arch=platform.machine(),states=states),indent=2))
