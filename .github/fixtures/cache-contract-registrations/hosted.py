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
assert rev(producer)=='e7f0c0297cf6ebe32a6783cfe049549d744c3360'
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
controls = json.loads((host.parent/'controls/.github/fixtures/cache-contract-registrations/expected.json').read_bytes())
analyzers = work/'analyzers'
analyzers.mkdir()
for name in ('BannedSymbols.txt','BannedSymbols.Determinism.txt','BannedSymbols.Guid.txt'):
    shutil.copy2(producer/'tools/Architecture'/name, analyzers/name)
os.environ.update(TRURETURING_CLI_TEST_CHECKOUT=str(host),TRURETURING_CLI_TEST_ANALYZERS=str(analyzers))
full = run('installed-inputs')
def check(result, expected, outcome):
    assert set(result['tests'])==set(expected), result
    assert all(row['name']==controls[key] and row['outcome']==outcome for key,row in result['tests'].items()), result
    assert result['exit']==int(outcome=='Failed'), result
check(full,controls,'Passed')
selected = {key for key,name in controls.items() if name.endswith('.MaterializedCandidateReportsSdkDiagnosticBeforeExecutingDefinitions')}
case,=selected
expression='FullyQualifiedName='+controls[case]
check(run('selected',expression),selected,'Passed')
file=analyzers/'BannedSymbols.Guid.txt'
saved=file.read_bytes()
file.unlink()
damaged=run('missing',expression)
check(damaged,selected,'Failed')
assert file.name in damaged['tests'][case]['message']
file.write_bytes(saved)
check(run('restored',expression),selected,'Passed')
(out/'measured.json').write_text(json.dumps(dict(source=rev(producer),host=rev(host),passed=len(controls),selected=case,missing=damaged['tests'][case]['message'],restored=1),indent=2))
