"""Exercise the retired parent publication route and the current worker on the same checkout."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
import json
import os
import runpy
import shutil
import subprocess
import sys

fx=Path(__file__).resolve().parent
spec=json.loads((fx/'registration.json').read_bytes())
host=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'/'producer'
out.mkdir()
ref=spec['judge_producer']
env=os.environ | dict(PYTHONDONTWRITEBYTECODE='1',DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_NOLOGO='1',MISE_TRUSTED_CONFIG_PATHS=str(host))
def git(*args):
    return subprocess.check_output(['git',*args],cwd=host).decode().strip()
assert git('rev-parse','HEAD^{tree}')==spec['selected_tree']
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
records={}
def run(label, command, expected=0, extra=None):
    result=subprocess.run(command,cwd=host,env=env|(extra or {}),capture_output=True)
    for stream in ('stdout','stderr'):
        (out/(label+'.'+stream)).write_bytes(getattr(result,stream))
    records[label]=dict(exit=result.returncode,stdout=sha256(result.stdout).hexdigest(),stderr=sha256(result.stderr).hexdigest())
    assert result.returncode==expected,(label,result.returncode,result.stderr[-1800:],result.stdout[-900:])
    return result
def recipe(path, name):
    text=(host/path).read_text()
    marker='- name: '+name+'\n'
    assert text.count(marker)==1
    section=text.split(marker,1)[1].split('\n    - ',1)[0]
    lines=section.split('run: |\n',1)[1].splitlines()
    # Nested workflow jobs indent the following steps two further spaces.
    indent=len(lines[0])-len(lines[0].lstrip())
    body=[]
    for line in lines:
        if line and len(line)-len(line.lstrip())<indent:
            break
        body.append(line[indent:])
    return '\n'.join(body)
workflow='.github/workflows/ci-lean-generation-compile.yml'
parent=recipe('.github/actions/lean-publication-plan/action.yml','Build the shared compiler cache reader')
assert 'if [[ -f tools/scripts/workflow/judge-lean-producer.sh ]]; then' in parent
run('parent-no-archive',['bash','-euo','pipefail','-c',parent])
assert not (Path(env['RUNNER_TEMP'])/'compiler-producer').exists()
driver=host/'Meta/compiler-worker-selection/mise.toml'
selected=driver.read_bytes()
assert sha256(selected).hexdigest()==ref['driver_sha256']
witness=fx/'parent-witness'
# The historical test computes its repository root from its own path.
for path,digest in ref['legacy'].items():
    assert sha256((witness/path).read_bytes()).hexdigest()==digest
script=witness/'tools/scripts/workflow/judge-lean-producer.sh'
fixture=witness/'tools/tests/StrataLint.ScriptTests/Fixtures/judge_producer_contract.py'
author=run('author',['python3','-B',fixture,'-v'])
assert b'Ran 6 tests' in author.stderr
project='tools/tests/StrataLint.LeanReportScript.Tests/StrataLint.LeanReportScript.Tests.csproj'
testdir=out/'test-results'
run('original-xunit',['make','test-project','TEST_PROJECT='+project,'TEST_FILTER=FullyQualifiedName='+ref['test_name']],
    extra={'TEST_RESULTS_DIRECTORY':str(testdir)})
report,=testdir.rglob('*.trx')
row,=ElementTree.parse(report).findall('.//{*}UnitTestResult')
assert [row.get('testId'),row.get('testName'),row.get('outcome')]==[ref['test_id'],ref['test_name'],'Passed']
retired=recipe(workflow,'Select the published compiler producer for the retired source')
assert 'select-worker-managed' in retired and 'STRATALINT_LEAN_PRODUCER_DLL=' in retired
controller=host/'reg-interface-workflow'
controller.mkdir()
(controller/'Meta').symlink_to(host/'Meta',target_is_directory=True)
tuplets={}
source='D5/S0/Rewriting/TalmageListReversalRefutation.lean'
target=source.removesuffix('.lean').replace('/','.')
probe=['mise','--quiet','-C','Meta/compiler-producer','exec','http:trureturing-compiler-producer','--','/usr/bin/env','-C',str(host),'trureturing-compiler-publication','probe-producer']
try:
    for state,content in [('selected',selected),('rollback',(fx/'driver-previous.toml').read_bytes()),('restored',selected)]:
        driver.write_bytes(content)
        exported=out/(state+'.env')
        run(state+'-worker',['bash','-euo','pipefail','-c',retired],extra=dict(GITHUB_ENV=str(exported),GITHUB_WORKSPACE=str(host),
            MISE_OVERRIDE_CONFIG_FILENAMES='mise.toml',MISE_CEILING_PATHS=str(controller/'Meta'),MISE_TRUSTED_CONFIG_PATHS=str(controller/'Meta/compiler-worker-selection'),
            MISE_ACTIVATE_AGGRESSIVE='1',MISE_AUTO_INSTALL='1'))
        key,dll=exported.read_text().strip().split('=',1)
        dll=Path(dll)
        assert key=='STRATALINT_LEAN_PRODUCER_DLL' and dll.is_absolute() and dll.is_file() and dll.name=='StrataLint.Lean.dll'
        result=run(state+'-input',['dotnet',dll,'lean-utility-input','--targets',target])
        claim,=json.loads(result.stdout)
        assert claim['modulePath']==claim['claimSourcePath']==source and claim['claimSourceSha256']=='sha256:'+sha256((host/source).read_bytes()).hexdigest()
        tuplets[state]=dict(assembly=sha256(dll.read_bytes()).hexdigest(),claim=claim)
        if state=='selected':
            for case,bundle,code in [('real',dll.parent,0),('absent',out/'missing bundle',0),('incomplete',out,0),('argument',None,2)]:
                args=[bundle] if bundle else []
                old=run('shell-'+case,['bash',script,*args],code)
                new=run('probe-'+case,probe+args,code)
                assert (old.stdout,old.stderr)==(new.stdout,new.stderr)
finally:
    driver.write_bytes(selected)
    (controller/'Meta').unlink()
    controller.rmdir()
assert tuplets['selected']==tuplets['rollback']==tuplets['restored']
assert not git('status','--porcelain') and not (host/'Meta/tools-release.json').exists()
(out/'verified.json').write_text(json.dumps(dict(tree=spec['selected_tree'],records=records,routes=tuplets,test=ref['test_id']),indent=2))
