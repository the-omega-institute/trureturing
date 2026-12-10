"""Identify the installed CLI integration test inputs at their real public call sites."""
from pathlib import Path
from xml.etree import ElementTree
import hashlib, json, os, shutil, subprocess
temp=Path(os.environ['RUNNER_TEMP'])
out=temp/'cache-contract-registrations'
out.mkdir()
work=temp/'detached-lean-report-project'
work.mkdir()
host=Path.cwd()
producer=host.parent/'tools-source'
def rev(repo):
    return subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
assert rev(host)=='85857ce8e90e3141aac4f78b7af74303c9209a1c'
assert rev(producer)=='887790b22ed014f2f1e86691ca44e523ed56b7b0'
owner='StrataLint.LeanReportScript.Tests'
assemblies=work/'package/assemblies'
subprocess.run(['dotnet','build',producer/f'tools/tests/{owner}/{owner}.csproj','-c','Release',
                '-p:RestoreLockedMode=true','-p:SatelliteResourceLanguages=en','-p:UseAppHost=false',f'-p:OutDir={assemblies}/','-nr:false'],cwd=producer,check=True)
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
import platform
import tarfile
config=host.parent/'controls/.github/fixtures/cache-contract-registrations'
known=json.loads((config/'expected.json').read_bytes())
selection=json.loads((config/'materials.json').read_bytes())
platform_key={'Linux':'linux-arm64','Darwin':'osx-arm64'}[platform.system()]
def released(repository,tag,name,digest):
    subprocess.run(['gh','release','download',tag,'-R','the-omega-institute/'+repository,'--dir',work,'--pattern',name],check=True)
    asset=work/name
    with asset.open('rb') as stream: assert hashlib.file_digest(stream,'sha256').hexdigest()==digest
    return tarfile.open(asset)
inputs=work/'report inputs'
contracts=work/'contracts'
pin=selection['runtimes'][platform_key]
with released('trureturing-harness-lean','compiled-judge-runtime-v0.1.0-beta.1.pr.289','trureturing-compiled-judge-runtime-'+pin['platform']+'.tar.gz',pin['runtime']) as arc:
    members={m.name.removeprefix('./'):m for m in arc}
    for name in selection['runtime_files']:
        member=members[name]
        assert member.isfile()
        dest=inputs/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(arc.extractfile(member).read())
with released('trureturing-tools','cache-publish-contracts-v0.1.0-alpha.8.pr.291','trureturing-cache-publish-contracts.tar.gz',selection['contracts']) as arc:
    for name in ('bin/trureturing-cache-publish-contracts','lib/build_work_contract.py','lib/judge_producer_contract.py'):
        arc.extract(name,contracts,filter='data')
judge=Path('tools/scripts/workflow/judge-lean-producer.sh')
(inputs/judge).parent.mkdir(parents=True,exist_ok=True)
shutil.copy2(producer/judge,inputs/judge)
command=contracts/'bin/trureturing-cache-publish-contracts'
os.environ.update(TRURETURING_LEAN_REPORT_TEST_INPUTS=str(inputs),TRURETURING_CACHE_TEST_CONTRACTS=str(command))
def compare(trial,expected,outcome):
    assert trial['exit']==int(outcome=='Failed') and set(trial['tests'])==set(expected),trial
    assert all(row['name']==known[k][0] and row['outcome']==outcome for k,row in trial['tests'].items()),trial
full=run('installed-inputs')
compare(full,known,'Passed')
results={}
for suffix,logical in [('JudgeProducerReuseRequiresARunnableBundleAndPreservesFallback',judge),
                       ('RecordsInvocationLocalBuildWork',Path('tools/lean-inspector/build_work.py'))]:
    key,=[k for k,v in known.items() if v[0].endswith('.'+suffix)]
    expression='FullyQualifiedName='+known[key][0]
    path=inputs/logical
    saved=path.with_suffix('.saved')
    path.rename(saved)
    try: compare(run('missing-'+suffix,expression),[key],'Failed')
    finally: saved.rename(path)
    compare(run('restored-'+suffix,expression),[key],'Passed')
    results[key]=known[key][0]
(out/'measured.json').write_text(json.dumps(dict(source=rev(producer),host=rev(host),passed=len(full['tests']),restored=results,assets=[selection['contracts'],pin['runtime']]),indent=2))
