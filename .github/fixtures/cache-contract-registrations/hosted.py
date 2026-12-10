"""Identify the installed CLI integration test inputs at their real public call sites."""
from pathlib import Path
from xml.etree import ElementTree
import hashlib, json, os, shutil, subprocess
temp=Path(os.environ['RUNNER_TEMP'])
out=temp/'cache-contract-registrations'
out.mkdir()
work=temp/'detached-cli-project'
work.mkdir()
host=Path.cwd()
producer=host.parent/'tools-source'
def rev(repo):
    return subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
assert rev(host)=='85857ce8e90e3141aac4f78b7af74303c9209a1c'
assert rev(producer)=='40753fc5fefdde5599ead2bf5a40db9d6e4ed706'
owner='StrataLint.CliIntegration.Tests'
assemblies=work/'package/assemblies'
subprocess.run(['dotnet','build',producer/f'tools/tests/{owner}/{owner}.csproj','-c','Release',
                '-p:RestoreLockedMode=true','-p:SatelliteResourceLanguages=en','-p:UseAppHost=true',f'-p:OutDir={assemblies}/','-nr:false'],cwd=producer,check=True)
assert (assemblies/'StrataLint').is_file() and (assemblies/'StrataLint.runtimeconfig.json').is_file()
def run(label,expression=None):
    folder=out/label;folder.mkdir()
    argv=['dotnet','vstest',assemblies/(owner+'.dll'),f'--ResultsDirectory:{folder}','--Logger:trx;LogFileName=project.trx']
    if expression:argv+=['--TestCaseFilter:'+expression]
    with (folder/'console').open('wb') as stream:
        command=subprocess.run(argv,cwd=host,stdout=stream,stderr=subprocess.STDOUT,timeout=900)
    doc=ElementTree.parse(folder/'project.trx')
    definitions={row.get('id'):Path(row.find('{*}TestMethod').get('codeBase')) for row in doc.findall('.//{*}UnitTest')}
    rows={}
    for row in doc.findall('.//{*}UnitTestResult'):
        key=row.get('testId')
        assert key not in rows and definitions[key]==assemblies/(owner+'.dll')
        rows[key]={'name':row.get('testName'),'outcome':row.get('outcome'),'message':row.findtext('.//{*}Message','')}
    result=dict(exit=command.returncode,tests=rows)
    (folder/'measured.json').write_text(json.dumps(result,indent=2)+'\n')
    return result
missing=run('no-checkout')
# The fixture's SDK policy is bound to the host and to the actual analyzer registrations.
materials={}
for logical in ('global.json','.editorconfig','Directory.Build.props','Directory.Packages.props',
                'tools/Architecture/BannedSymbols.txt','tools/Architecture/BannedSymbols.Determinism.txt','tools/Architecture/BannedSymbols.Guid.txt'):
    src=(producer if logical.startswith('tools/') else host)/logical
    dest=work/'package'/logical
    dest.parent.mkdir(exist_ok=True,parents=True)
    shutil.copy2(src,dest)
    materials[logical]=hashlib.sha256(src.read_bytes()).hexdigest()
selected=run('registered-inputs')
known=json.loads((host.parent/'controls/.github/fixtures/cache-contract-registrations/expected.json').read_bytes())
for sample in (selected,missing):
    assert {k:v[0] for k,v in known.items()}.items() <= {k:v['name'] for k,v in sample['tests'].items()}.items()
    assert sample['exit']==int(any(v['outcome']=='Failed' for v in sample['tests'].values()))
summary=dict(host=rev(host),source=rev(producer),materials=materials,
             stages={key:{'passed':sum(v['outcome']=='Passed' for v in trial['tests'].values()),
                          'failed':{k:v['message'] for k,v in trial['tests'].items() if v['outcome']=='Failed'}}
                     for key,trial in [('no-checkout',missing),('registered-inputs',selected)]})
(out/'measured.json').write_text(json.dumps(summary,indent=2)+'\n')
