"""Exercise protected report publication and restore controls through the public host commands."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
import sys
import tempfile

host = Path.cwd()
out = Path(os.environ['RUNNER_TEMP']) / 'test-scope-replay'
out.mkdir(exist_ok=True)
base, head, rollback = [os.environ[k] for k in ('TEST_HOST_BASE', 'TEST_HOST_CANDIDATE', 'TEST_HOST_ROLLBACK')]
target = 'D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena'
profile = 'Meta/protected-report-inspector/mise.toml'
lock = host / 'Meta/tools-release.json'
build = host / '.lake/build'
manifest = out / 'selected facts.json'
records = {}
env = os.environ | dict(STRATALINT_CACHE_WRITES='false', STRATALINT_REPORT_FACT_SELECTION=str(manifest))
for key in ('STRATALINT_LEAN_PRODUCER_DLL', 'STRATALINT_SCOPED_REPORT_DRIVER'):
    env.pop(key, None)

def git(*args):
    return subprocess.check_output(['git', *args], text=True).strip()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save():
    tmp = out / 'results.part'
    tmp.write_text(json.dumps(records, indent=2)+'\n')
    tmp.replace(out / 'results.json')

def make(case, revision, goal='lean-report-scoped', *, selected=True, driver=None):
    git('switch', '--quiet', '--detach', revision)
    folder = out / case
    folder.mkdir()
    dest = folder / 'report with spaces.json'
    mode = env | dict(LEAN_REPORT=str(dest), STRATALINT_LEAN_REPORT_LOG_DIR=str(folder/'logs'))
    if driver is not None:
        mode['STRATALINT_SCOPED_REPORT_DRIVER']=driver
    if not selected:
        mode.pop('STRATALINT_REPORT_FACT_SELECTION',None)
    args = [goal, 'LEAN_TARGETS='+target]
    plan = subprocess.check_output(['make', '-n', *args], env=mode, text=True)
    (folder/'plan.txt').write_text(plan)
    with (folder/'make.log').open('wb') as log:
        code = subprocess.run(['make', *args], env=mode, stdout=log, stderr=subprocess.STDOUT).returncode
    log = (folder/'make.log').read_text(errors='replace')
    record = dict(revision=revision, driver=driver, exit=code, aggregate=lock.exists(), installer='.github/scripts/install-tools.py' in plan,
                  protected='-C Meta/protected-report-inspector exec' in plan, log=sha(log.encode()),
                  markers=[line for line in log.splitlines() if 'selected hits cover' in line or 'named-archives' in line],
                  diagnostic=log.splitlines()[-8:], attested=Path(str(dest)+'.input.attestation').exists())
    if code==0 and goal=='lean-report-scoped':
        report=json.loads(dest.read_bytes())
        prov=json.loads(Path(str(dest)+'.provenance.json').read_bytes())
        assert prov['report_sha256']==sha(dest.read_bytes())
        raw=Path(str(dest)+'.input.attestation').read_bytes()
        assert ('report_sha256='+prov['report_sha256']).encode() in raw
        canonical=json.dumps(prov['inputs'], ensure_ascii=False, sort_keys=True).encode()+b'\n'
        assert ('input_sha256='+sha(canonical)).encode() in raw
        names=[r['module'] for r in report['modules']]
        assert set(names)==set(prov['module_origins']) and len(names)==7
        record.update(report=prov['report_sha256'], attestation=sha(raw), materials=sha(Path(str(dest)+'.materials.zip').read_bytes()),
                      origins=sha(json.dumps(prov['module_origins'],sort_keys=True).encode()), input_sha=sha(canonical),
                      declarations=sum(len(r['declarations']) for r in report['modules']), schema=report['schema'])
    records[case]=record
    save()
    print(case,code,record['markers'],flush=True)
    return record

def select(keys, rows):
    manifest.write_text(json.dumps(dict(schema='lean-report-fact-selection-v1',keys=keys,rows=rows)))

def require(code, case):
    row=records[case]
    assert row['exit']==code,(case,row['diagnostic'])
    return row

assert git('rev-parse','HEAD')==head and git('diff','--name-only',head,rollback)==profile
assert not git('status','--porcelain') and not (host/'tools').exists()
select({}, {})
make('historical-prepare',base,'lean-report-prepare',selected=False)
require(0,'historical-prepare')
make('historical-empty',base)
source=require(0,'historical-empty')
producer_binary = build / 'lean-inspector/producer/bin/reportInspector'
source['inspector_executable_sha256'] = sha(producer_binary.read_bytes())
save()
sys.path.insert(0,str(host/'tools/lean-inspector'))
import cached_roots as archived
report=out/'historical-empty/report with spaces.json'
rows=json.loads(report.read_bytes())['modules']
origins=json.loads(Path(str(report)+'.provenance.json').read_bytes())['module_origins']
facts={row['module']:archived.compact(row,origins[row['module']]) for row in rows}
addresses={name:item['report_sha256'] for name,item in origins.items()}
key=source['report']
bundle=archived.facts_path(build,target)
bundle.parent.mkdir(parents=True,exist_ok=True)
def seed(all_rows=True):
    select({target:key},addresses)
    bundle.write_bytes(gzip.compress(json.dumps(dict(schema=archived.SCHEMA,input=key,module=target,
                        facts=facts if all_rows else {target:facts[target]})).encode(),mtime=0))

def controls(prefix, revision):
    seed(False)
    make(prefix+'-partial',revision)
    seed()
    make(prefix+'-full',revision)
    select({target:key},addresses|{target:'0'*64})
    make(prefix+'-changed-digest',revision)
    seed()
    with tempfile.TemporaryDirectory(dir=out.parent) as work:
        for folder in ('modules','report-candidates'):
            item=build/'lean-inspector'/folder/(target+'.zip')
            if item.exists(): item.rename(Path(work)/folder)
        make(prefix+'-named-refill',revision)
    select({},{})

controls('historical',base)
# Exercise an ordinary checkout containing the already-installed historical archive.
seed()
make('coinstalled-full',head)

# The named-material refill exercises a real producer. Its new module archive
# identifies that producer, so compare explicit drivers with the same archives.
snapshot=out.parent/'explicit-driver-inputs'
snapshot.mkdir()
archived_inputs={}
for directory in ('modules','report-candidates'):
    stored=snapshot/directory
    stored.mkdir()
    for module in addresses:
        member=build/'lean-inspector'/directory/(module+'.zip')
        if member.is_file():
            shutil.copyfile(member,stored/member.name)
            archived_inputs[directory+'/'+member.name]=sha(member.read_bytes())
assert len(archived_inputs)>=len(addresses)

def drivers(prefix, revision):
    for label, value in (('direct','direct'),('lake','lake'),('empty',''),('invalid','unrecognized')):
        seed()
        for directory in ('modules','report-candidates'):
            for module in addresses:
                key=directory+'/'+module+'.zip'
                member=build/'lean-inspector'/key
                if key in archived_inputs:
                    member.parent.mkdir(parents=True,exist_ok=True)
                    shutil.copyfile(snapshot/key,member)
                    assert sha(member.read_bytes())==archived_inputs[key]
                else:member.unlink(missing_ok=True)
        make(prefix+'-driver-'+label,revision,driver=value)
        records[prefix+'-driver-'+label]['archive_inputs']=archived_inputs
        save()

drivers('historical',base)
drivers('coinstalled',head)
with tempfile.TemporaryDirectory(dir=out.parent) as parked:
    for name in ('Meta/tools-release.json','tools','build/tools-releases'):
        path=host/name
        if path.exists():path.rename(Path(parked)/path.name)
    make('historical-withdrawn',base)
    make('standalone-prepare',head,'lean-report-prepare',selected=False)
    require(0,'standalone-prepare')
    select({},{})
    make('standalone-empty',head)
    controls('standalone',head)
    seed()
    make('rollback-full',rollback)
    make('restored-full',head)
    make('ordinary-no-selection',head,selected=False)
    drivers('standalone',head)
    # Clear independently restored module products before the ordinary cold replay.
    with tempfile.TemporaryDirectory(dir=out.parent) as archive_store:
        for directory in ('modules','report-candidates','report-facts'):
            old=build/'lean-inspector'/directory
            if old.exists(): old.rename(Path(archive_store)/directory)
        select({},{})
        row=make('standalone-cold-owner',head)
        require(0,'standalone-cold-owner')
        row['inspector_executable_sha256'] = sha(producer_binary.read_bytes())
        save()
        work_file=out/'standalone-cold-owner/logs/work.json'
        work=json.loads(work_file.read_bytes())
        assert work['extracted_modules']==len(addresses)==7 and sorted(work['extracted_module_names'])==sorted(addresses)
        for field in ('report','materials','input_sha','attestation','declarations','schema'):
            assert row[field]==records['historical-empty'][field],('standalone-cold-owner',field,row[field],records['historical-empty'][field])
    assert not (host/'build/tools-releases').exists() or not list((host/'build/tools-releases').glob('*.tar.gz'))
    assert not (host/'tools/StrataLint.Cli/StrataLint.Cli.csproj').exists()

for case in ('partial','full','named-refill','empty'):
    old=require(0,'historical-'+case)
    new=require(0,'standalone-'+case)
    assert new['protected'] and not new['installer']
    assert new['declarations']==old['declarations']==401
    for field in ('schema','report','materials','input_sha','attestation','origins'):
        assert new[field]==old[field],(case,field,new[field],old[field])
for case in ('historical-changed-digest','standalone-changed-digest'):
    refused=require(2,case)
    assert not refused['attested'] and any('differs from protected module' in line for line in refused['diagnostic']),case
assert any('named-archives' in marker for marker in records['standalone-named-refill']['markers'])
assert any('Meta/tools-release.json' in line for line in require(2,'historical-withdrawn')['diagnostic'])
for case in ('coinstalled-full','restored-full'):
    row=require(0,case)
    assert row['report']==records['historical-full']['report'] and row['protected']
    assert row['installer']==(case=='coinstalled-full')
assert require(0,'ordinary-no-selection')['protected'] is False
# The previous Inspector ignores protected selection and yields its ordinary report.
assert require(0,'rollback-full')['report']==records['ordinary-no-selection']['report']!=records['restored-full']['report']
save()

for case in ('direct','lake','empty','invalid'):
    code=0 if case in ('direct','lake') else 2
    old=require(code,'historical-driver-'+case)
    for prefix in ('coinstalled','standalone'):
        current=require(code,prefix+'-driver-'+case)
        assert current['archive_inputs']==old['archive_inputs'] and len(old['archive_inputs'])>=7
        if code:
            assert not current['attested'] and not old['attested']
            for row in (current,old):
                log=(out/(prefix+'-driver-'+case if row is current else 'historical-driver-'+case)/'make.log').read_text(errors='replace')
                assert 'STRATALINT_SCOPED_REPORT_DRIVER must be lake or direct' in log
        else:
            for key in ('report','materials','attestation','origins','input_sha'):
                assert current[key]==old[key],(case,prefix,key)
assert records['historical-driver-direct']['report']==records['historical-full']['report']
assert records['historical-driver-lake']['report']==records['historical-empty']['report']
save()
