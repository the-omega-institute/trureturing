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
# The preceding historical replay leaves the host on the admitted topology release.
batch = json.loads((fixture / "paired-projects.json").read_bytes())
base = git("rev-parse", "HEAD")
assert git("rev-parse", "HEAD^{tree}") == batch["previous_tree"]

from xml.etree import ElementTree
import hashlib

src=host.parent/'tools-source'
assert git('-C',str(src),'rev-parse','HEAD')=='6cfc3e7ef70865a8acbd67f76c5a9f569417865e'
assert git('rev-parse','HEAD^{tree}')==batch['previous_tree']
assert not (host/'Meta/tools-release.json').exists() and not (host/'tools').exists()
name='StrataLint.RepositoryFileMap.Tests'
project=src/'tools/tests'/name/(name+'.csproj')
products=out.parent/'compiled-scoped-tests'
subprocess.run(['dotnet','build',project,'-c','Release','--artifacts-path',out.parent/'scoped-objects',
                '-p:RestoreLockedMode=true','-p:UseAppHost=false',f'-p:OutDir={products}/','-nr:false'],cwd=src,check=True)
testenv=env|{'TRURETURING_FILEMAP_TEST_CHECKOUT':str(host),'MISE_YES':'1'}
scope='ScopedReportProgramsHaveCanonicalFileMapEntries'
verifier='RegLeanVerifiersRequireTheirRegisteredImplementation'
earlier=batch['projects']['RepositoryFileMap']['full']['tests']
original={value[0]:value[1] for value in earlier.values()}
def run_case(label,filtered,expected_failures):
    dest=out/label
    dest.mkdir()
    args=['dotnet','vstest',products/(name+'.dll'),'--ResultsDirectory:'+str(dest),'--logger:trx;LogFileName=actual.trx']
    if filtered:args+=['--TestCaseFilter:FullyQualifiedName~'+scope+'|FullyQualifiedName~'+verifier]
    with (dest/'test.log').open('wb') as log:
        result=subprocess.run(args,cwd=products,env=testenv,stdout=log,stderr=subprocess.STDOUT)
    doc=ElementTree.parse(dest/'actual.trx')
    rows={e.attrib['testName']:e.attrib['outcome'] for e in doc.findall('.//{*}UnitTestResult')}
    targets={test:state for test,state in original.items() if not filtered or scope in test or verifier in test}
    assert rows.keys()==targets.keys() and len(rows)==(5 if filtered else 50),(label,rows)
    expected={test:('Failed' if any(all(fragment in test for fragment in parts) for parts in expected_failures) else state) for test,state in targets.items()}
    assert rows==expected,(label,{k:(v,expected[k]) for k,v in rows.items() if v!=expected[k]})
    assert result.returncode==int('Failed' in rows.values())
    return dict(passed=list(rows.values()).count('Passed'),failed=sorted(k for k,v in rows.items() if v=='Failed'))
result={'original':run_case('original',False,[])}
registry=host/'Meta/FILEMAP.toml'
pin=host/'.config/mise/conf.d/lean-inspector.toml'
reg_case=(verifier,'lean-inspector')
program_case=(scope,'tools/scripts/report/lean-report-scoped.sh')
for label,path,transform,expected in [
    ('absent-workspace',host/'Meta/scoped-report-workspace/mise.toml',None,[program_case,reg_case]),
    ('inspector-transport',pin,lambda b:b.replace(b'0.1.0-alpha.1',b'0.1.0-alpha.404'),[reg_case]),
    ('unregistered-supervisor',registry,lambda b:b''.join(l for l in b.splitlines(keepends=True) if b'pattern = "tools/scripts/report/report-supervisor.sh"' not in l),[program_case,reg_case]),
    ('reg-without-inspector',registry,lambda b:b''.join(l.replace(b'"lean-build", "lean-inspector"',b'"lean-build"') if b'pattern = "Reg/D5/**/*.lean"' in l else l for l in b.splitlines(keepends=True)),[reg_case]),
]:
    saved=path.read_bytes()
    if transform:
        change=transform(saved)
        assert change!=saved
        path.write_bytes(change)
    else:path.unlink()
    try:result[label]=run_case(label,True,expected)
    finally:path.write_bytes(saved)
assert not git('status','--porcelain')
result['restored']=run_case('restored',True,[])
(out/'qualified.json').write_text(json.dumps(dict(source=git('-C',str(src),'rev-parse','HEAD'),tree=batch['previous_tree'],
    assembly=hashlib.sha256((products/(name+'.dll')).read_bytes()).hexdigest(),results=result),indent=2))
