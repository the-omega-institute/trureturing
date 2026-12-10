"""Exercise the contributor's update recipe and the selected host renderer test."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
import base64
import json
import os
import platform
import subprocess

fx=Path(__file__).resolve().parent
spec=json.loads((fx/'registration.json').read_bytes())
host=Path.cwd()
old=host.parent/'tools-history'
owner=host.parent/'scribe-source'
out=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'
out.mkdir(exist_ok=True)
env=os.environ|dict(DOTNET_NOLOGO='1',DOTNET_CLI_TELEMETRY_OPTOUT='1',MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_YES='1')
profile='Meta/scribe-test-project/mise.toml'
selector='FullyQualifiedName=StrataLint.Scribe.Tests.FormulaCorpusInventoryTests.FixedSyntheticCorpusFreezesRendererBehavior'
project='tools/tests/StrataLint.Scribe.Tests/StrataLint.Scribe.Tests.csproj'
source='tools/tests/StrataLint.Scribe.Tests/Projection/RendererCorpusContractTests.cs'
digest_file='tools/tests/StrataLint.Scribe.Tests/Projection/RendererCorpus.sha256'
wanted=spec['digest']
records={}

def git(where,*args,data=None):
    return subprocess.check_output(['git','-C',where,*args],input=data).decode().strip()
def run(label,where,argv,code,extra=None):
    p=subprocess.run(argv,cwd=where,env=env|(extra or {}),capture_output=True,timeout=2400)
    for suffix in ('stdout','stderr'):(out/(label+'.'+suffix)).write_bytes(getattr(p,suffix))
    records[label]=dict(exit=p.returncode,stdout=sha256(p.stdout).hexdigest(),stderr=sha256(p.stderr).hexdigest())
    assert p.returncode==code,(label,p.returncode,(p.stdout+p.stderr)[-3000:])
    return p.stdout+p.stderr
def cold():
    names=('tools','build/tools-releases','Meta/tools-release.json') if spec.get('retired') else ('tools','build/tools-releases')
    assert not any(os.path.lexists(host/name) for name in names)
def test(label,extra,mode):
    cold()
    place=out/(label+'-results')
    results=run(label,host,['make','test-project','TEST_PROJECT='+project,'TEST_FILTER='+selector],2 if mode=='print' else 0,
                {'TEST_RESULTS_DIRECTORY':str(place)}|extra)
    files=list(place.rglob('*.trx'))
    assert len(files)==1
    doc=ElementTree.parse(files[0])
    row,=doc.findall('.//{*}UnitTestResult')
    assert row.get('testId')==spec['test_id'] and row.get('testName')==selector.split('=',1)[1]
    assert row.get('outcome')==('Failed' if mode=='print' else 'Passed')
    if mode=='print':assert ('RENDERER_CONTRACT_SHA256='+wanted) in row.findtext('.//{*}Message','')
    cold()
def compare_source():
    assert git(old,'rev-parse','HEAD')==spec['historical']
    script=old/'tools/scripts/update-renderer-contract.sh'
    assert sha256(script.read_bytes()).hexdigest()==spec['script_sha256']
    code=old/source
    orig=code.read_bytes()
    assert orig.count(wanted.encode())==1
    code.write_bytes(orig.replace(wanted.encode(),b'0'*64))
    msg=run('historical-repair',old,['make','-C','tools','update-renderer-contract'],0)
    assert code.read_bytes()==orig and ('updated renderer behavior contract: '+wanted).encode() in msg
    assert git(owner,'rev-parse','HEAD')==spec['release']['source']
    digest=owner/digest_file
    assert digest.read_bytes()==(wanted+'\n').encode()
    digest.write_text('0'*64+'\n')
    failed=run('owner-failed-observation',owner,['make','-C','tools','update-renderer-contract'],2,
               {'STRATALINT_PRINT_RENDERER_CONTRACT':'1'})
    assert digest.read_text()=='0'*64+'\n'
    msg=run('owner-repair',owner,['make','-C','tools','update-renderer-contract'],0)
    assert digest.read_text()==wanted+'\n' and ('updated renderer behavior contract: '+wanted).encode() in msg
    assert not git(owner,'status','--porcelain','--untracked-files=no')

compare_source()
if spec.get('retired'):
    assert git(host,'rev-parse','HEAD^{tree}')==spec['selected_tree']
    original=(fx/'renderer-previous.toml').read_text()
else:
    assert git(host,'rev-parse','HEAD')==spec['base']
    patch=base64.b64decode((fx/'host.b64').read_bytes(),validate=True)
    git(host,'apply','--index','-',data=patch)
    assert git(host,'write-tree')==spec['selected_tree']
    oid=git(host,'hash-object','-t','commit','-w','--stdin',data=spec['commit'].encode())
    assert oid==spec['head']
    git(host,'checkout','-q','--detach',oid)
    original=git(host,'show',spec['base']+':'+profile)+'\n'
selected=(host/profile).read_bytes()
assert spec['release']['sha256'].encode() in selected and spec['previous']['sha256'] in original
capture=out/'host-observed.sha256'
test('host-selected',{},'ordinary')
test('host-capture',{'STRATALINT_CAPTURE_RENDERER_CONTRACT':str(capture)},'ordinary')
assert capture.read_text()==wanted+'\n'
capture.unlink()
test('host-print',{'STRATALINT_PRINT_RENDERER_CONTRACT':'1'},'print')
(host/profile).write_text(original)
test('rolled-test',{},'ordinary')
test('rolled-capture',{'STRATALINT_CAPTURE_RENDERER_CONTRACT':str(capture)},'ordinary')
assert not capture.exists()
git(owner,'fetch','--no-tags','--depth=1','origin',spec['previous']['source'])
git(owner,'checkout','--quiet','--detach',spec['previous']['source'])
assert git(owner,'rev-parse','HEAD')==spec['previous']['source'] and not (owner/'tools/Makefile').exists()
msg=run('rolled-source',owner,['make','-C','tools','update-renderer-contract'],2)
assert b'update-renderer-contract' in msg
(host/profile).write_bytes(selected)
git(owner,'checkout','--quiet','--detach',spec['release']['source'])
test('restored-capture',{'STRATALINT_CAPTURE_RENDERER_CONTRACT':str(capture)},'ordinary')
assert capture.read_text()==wanted+'\n'
run('restored-source',owner,['make','-C','tools','update-renderer-contract'],0)
assert not git(host,'status','--porcelain','--untracked-files=no') and (owner/digest_file).read_text()==wanted+'\n'
receipt='renderer.json' if spec.get('retired') else 'accepted.json'
(out/receipt).write_text(json.dumps(dict(states={},arch=platform.machine(),tree=spec['selected_tree'],
                                                  records=records,source=spec['release']['source'],digest=wanted)))
