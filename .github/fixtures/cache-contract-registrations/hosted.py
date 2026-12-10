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
import os
import shlex
import sys
from hashlib import sha256

def apply_surface_patch(patch, tree):
    if patch:
        git('apply','--index','--',str(fixture/patch))
        assert git('write-tree')==tree
        git('-c','user.name=Qualification','-c','user.email=qualification@localhost','commit','-qm','Reproduce the selected retirement tree')
    assert git('rev-parse','HEAD^{tree}')==tree

for predecessor in (full['states']['selected'],full['support']['state']):
    apply_surface_patch(predecessor['patch'],predecessor['tree'])
surface=json.loads((fixture/'surface-binding.json').read_bytes())
assert git('rev-parse','HEAD^{tree}')==surface['predecessor_tree']
import base64
(fixture/'surface-select.patch').write_bytes(base64.b64decode((fixture/'surface-select.patch.b64').read_bytes(),validate=True))
apply_surface_patch('surface-select.patch',surface['previous_tree'])
base=git('rev-parse','HEAD')
states={}
for label,state in surface['states'].items():
    git('checkout','--quiet','--detach',base)
    apply_surface_patch(state['patch'],state['tree'])
    n=measure(label,state['diagnostics'])
    if label=='selected':
        with TemporaryDirectory(prefix='surface retirement ') as tmp:
            scratch=Path(tmp)
            command=surface['command']
            assert chr(96)+command+' TREE'+chr(96) in (host/surface['guide']).read_text()
            settings=env|{'MISE_'+part+'_DIR':str(scratch/part) for part in ('DATA','CACHE','CONFIG','STATE')}
            settings.update(MISE_YES='1',MISE_QUIET='1')
            def read_command(name,argv):
                result=subprocess.run(argv,cwd=host,env=settings,capture_output=True)
                (out/('surface-'+name+'.stdout')).write_bytes(result.stdout)
                (out/('surface-'+name+'.stderr')).write_bytes(result.stderr)
                assert result.returncode==0,(name,result.returncode,result.stderr[-1800:])
                return result.stdout
            wrapper=scratch/'guide'
            wrapper.write_text('#!/bin/sh\ncd '+shlex.quote(str(host))+'\nexec '+command+' "$@"\n')
            wrapper.chmod(0o755)
            probe=fixture/'surface-probe'
            dest=host/'Meta/current-admission'
            read_command('install',['mise','-C',dest,'install','http:trureturing-admission'])
            ad=Path(read_command('engine',['mise','-C',dest,'which','--tool','http:trureturing-admission','trureturing-admission']).decode().strip())
            engine=ad.resolve().parent/'managed/StrataLint.Engine.dll'
            queries=['mise','-C',host/'Meta/judge-surface','which','--tool','http:trureturing-judge-surface','trureturing-judge-surface']
            def scan(label,argv):
                result=subprocess.run(argv,cwd=host,env=settings,capture_output=True)
                (out/(label+'.stdout')).write_bytes(result.stdout);(out/(label+'.stderr')).write_bytes(result.stderr)
                assert result.returncode in (0,1) and result.stdout.splitlines()[-1].startswith(b'REAL_SURFACE_RESULT files=')
                return result.returncode,result.stdout,result.stderr
            original=probe/'operator.sh'
            assert not (host/'tools').exists()
            actual=scan('standalone',[wrapper,host,'--engine',engine])
            cli=host/'tools/StrataLint.Cli/bin/Release';cli.mkdir(parents=True);(cli/'net10.0').symlink_to(engine.parent,target_is_directory=True)
            import shutil
            try:
                reference=scan('old-on-same-inventory',['bash',original,host])
                assert actual==reference
            finally:
                shutil.rmtree(host/'tools')
            binary=sha256(Path(read_command('which',queries).decode().strip()).read_bytes()).hexdigest()
            assert binary in surface['release']['binaries'].values()
            (out/'surface-reading.json').write_text(json.dumps(dict(binary=binary,engine=sha256(engine.read_bytes()).hexdigest(),exit=actual[0],stdout=sha256(actual[1]).hexdigest(),summary=actual[1].decode().splitlines()[-1]),indent=2))
            assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
    assert not git('status','--porcelain')
    states[label]=dict(tree=state['tree'],count=n,cases={})
(out/'accepted.json').write_text(json.dumps(dict(arch=platform.machine(),states=states),indent=2))
