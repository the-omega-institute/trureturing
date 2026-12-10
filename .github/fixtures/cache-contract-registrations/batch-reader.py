"""Run the named installed xUnit reader against its own data file on the retirement tree."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
from xml.etree import ElementTree

host=Path.cwd()
settings=json.loads((Path(__file__).parent/'registration.json').read_text())
output=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'
profile=host/'Meta/admission-test-project'
selector='StrataLint.InstructionContract.Tests.FormalizationWorkflowInstructionTests.BatchDepositLaneDocumentsFourArtifacts'
project='tools/tests/StrataLint.InstructionContract.Tests/StrataLint.InstructionContract.Tests.csproj'
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_YES':'1'}
def mise(*args):
    return subprocess.check_output(['mise','--quiet','-C',profile,*args],env=env,text=True).strip()
def cold():
    assert not any(os.path.lexists(host/p) for p in ('tools','Meta/tools-release.json','build/tools-releases'))
cold()
mise('install','http:trureturing-admission')
driver=Path(mise('which','trureturing-admission','--tool','http:trureturing-admission')).resolve(strict=True)
fixture=driver.parent/'project-tests/instruction-tools/scripts/agent/batch_pr.sh'
original=fixture.read_bytes()
assert hashlib.sha256(original).hexdigest()==settings['fixture_digest']
marker='每条四件(Lean / scribe.cs / md / 冻结条目)'.encode()
assert original.count(marker)==1
records={}
def measure(phase,expected):
    cold()
    result=output/('batch-pr-'+phase)
    result.mkdir()
    command=['make','test-project','TEST_PROJECT='+project,'TEST_FILTER=FullyQualifiedName='+selector]
    proc=subprocess.run(command,capture_output=True,env=env|{'TEST_RESULTS_DIRECTORY':str(result)})
    (result/'stdout').write_bytes(proc.stdout)
    (result/'stderr').write_bytes(proc.stderr)
    trx,=result.rglob('*.trx')
    doc=ElementTree.parse(trx)
    row,=doc.findall('.//{*}UnitTestResult')
    assert row.get('testName')==selector and row.get('outcome')==expected
    assert (proc.returncode==0)==(expected=='Passed')
    if expected=='Failed':
        message=row.findtext('.//{*}Message','')
        assert ('每条四件' in message if phase=='changed' else 'batch_pr.sh' in message)
    records[phase]=dict(exit=proc.returncode,test_id=row.get('testId'),outcome=expected)
    cold()
measure('selected','Passed')
saved=fixture.with_name('batch-pr-original')
assert not saved.exists()
fixture.rename(saved)
try:
    measure('withdrawn','Failed')
    fixture.write_bytes(original.replace(marker,b'changed fixture text'))
    measure('changed','Failed')
finally:
    saved.replace(fixture)
measure('restored','Passed')
assert len({v['test_id'] for v in records.values()})==1
assert fixture.read_bytes()==original
(output/'batch-reader.json').write_text(json.dumps(records,indent=2)+'\n')
