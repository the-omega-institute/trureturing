"""Replay both issued Tools archives and the candidate's advertised project-test command."""
from pathlib import Path
from xml.etree import ElementTree as ET
import hashlib
import json
import os
import platform
import runpy
import subprocess
import tarfile
import tomllib
binding=runpy.run_path(str(Path(__file__).with_name('host_binding.py')))
command,guide,profile=(binding[key] for key in ('command','guide','profile'))

host=Path.cwd()
tmp=Path(os.environ['RUNNER_TEMP'])
out=tmp/'test-evidence-results'
out.mkdir(exist_ok=True)
meta=json.loads(Path(__file__).with_name('contract.json').read_bytes())
unit='StrataLint.Runtime.Tests.BoundedProcessRunnerTests.StreamingOutputDoesNotApplyStderrLimitToStdout'
unit_id='5766e384-4770-949a-9769-1fbdc451bccb'
source='tools/StrataLint.Engineering/EngineeringTestIdentity.cs'
driver='tools/scripts/dotnet-test.sh'
sha=lambda data:hashlib.sha256(data).hexdigest()

def capture(name,argv,env):
    p=subprocess.run(argv,cwd=host,env=env,capture_output=True)
    for ext,raw in [('stdout',p.stdout),('stderr',p.stderr)]:
        (out/(name+'.'+ext)).write_bytes(raw)
    return p

def inventory(archive):
    result={}
    for member in archive:
        assert member.isfile() and member.name not in result
        result[member.name]=(member.mode,sha(archive.extractfile(member).read()))
    return result

def save(record):
    (out/'result.json').write_text(json.dumps(record,indent=2)+'\n')

def main():
    assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==meta['host']
    assert not (host/'tools').exists()
    assert json.loads((host/'Meta/tools-release.json').read_bytes())==meta.get('checkout_pin',meta['new'])
    assert sha((host/guide).read_bytes())==meta['guide']
    assert sha((host/'Meta/engineering-projects.json').read_bytes())==meta['registry']
    cfg=host/profile/'mise.toml'
    assert sha(cfg.read_bytes())==meta['profile']
    assert tomllib.loads(cfg.read_text())['tools']['http:trureturing-admission']['version']==meta['version']
    archives={}
    for which in ('previous','new'):
        pin=meta[which]
        if 'checkout_pin' in meta:
            archive=Path(__file__).with_name(which+'.tar.gz')
        else:
            archive=tmp/(which+'.tar.gz')
            subprocess.run(['gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','--pattern','trureturing-tools.tar.gz','--output',archive],check=True)
        assert sha(archive.read_bytes())==pin['sha256']
        archives[which]=archive
    with tarfile.open(archives['previous']) as tar:
        old_inventory=inventory(tar)
        tar.extractall(host,filter='data')
    with tarfile.open(archives['new']) as tar:
        new_inventory=inventory(tar)
    assert old_inventory.keys()==new_inventory.keys() and len(new_inventory)==meta['members']
    assert sorted(k for k,v in old_inventory.items() if v!=new_inventory[k])==sorted(meta['changes'])
    env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),
                    'MISE_DATA_DIR':str(tmp/'evidence-data'),'MISE_STATE_DIR':str(tmp/'evidence-state'),'MISE_CACHE_DIR':str(tmp/'evidence-cache'),
                    'DOTNET_CLI_TELEMETRY_OPTOUT':'1','MSBUILDDISABLENODEREUSE':'1'}
    selection=command((host/guide).read_text(),'StrataLint.Runtime.Tests','FullyQualifiedName='+unit)
    record=dict(head=meta['host'],registry=meta['registry'],profile=meta['profile'],platform=platform.system(),
                machine=platform.machine(),before=meta['previous'],selected=meta['new'],documented=selection,phases={})
    initial=['make','-C','tools','test','TEST_PROJECT=tools/tests/StrataLint.Runtime.Tests/StrataLint.Runtime.Tests.csproj','TEST_FILTER=FullyQualifiedName='+unit]
    save(record)
    for phase in ('original','adopted','rollback','restored'):
        active=phase in ('adopted','restored')
        selected='new' if active else 'previous'
        with tarfile.open(archives[selected]) as tar:
            for path in meta['changes']:
                member=tar.getmember(path)
                (host/path).write_bytes(tar.extractfile(member).read())
                (host/path).chmod(member.mode)
        if phase=='adopted':
            (host/source).unlink()
        sandbox=env|{'TEST_RESULTS_DIRECTORY':str(out/(phase+'-results'))}
        p=capture(phase,['/bin/sh','-ec',selection] if active else initial,sandbox)
        trxs=list((out/(phase+'-results')).rglob('*.trx'))
        row=dict(exit=p.returncode,stdout=sha(p.stdout),stderr=sha(p.stderr),source_present=(host/source).exists(),driver=sha((host/driver).read_bytes()))
        record['phases'][phase]=row
        save(record)
        trx,=trxs
        case,=ET.fromstring(trx.read_bytes()).findall('.//{*}UnitTestResult')
        assert (case.get('testId'),case.get('testName'),case.get('outcome'))==(unit_id,unit,'Passed')
        row.update(trx=str(trx.relative_to(out)),trx_sha256=sha(trx.read_bytes()),id=unit_id,outcome=case.get('outcome'))
        save(record)
        if phase=='rollback':
            assert p.returncode==2 and b'CS0103' in p.stdout and b'EngineeringTestIdentity' in p.stdout
        else: p.check_returncode()
    which=capture('selected',['mise','--quiet','-C',str(cfg.parent),'which','trureturing-admission','--tool','http:trureturing-admission'],env)
    which.check_returncode()
    dll=Path(which.stdout.decode().strip()).parent/'managed/StrataLint.TestEvidence.dll'
    record['managed']=sha(dll.read_bytes())
    assert record['managed']==meta['managed']
    save(record)

if __name__=='__main__':
    main()
