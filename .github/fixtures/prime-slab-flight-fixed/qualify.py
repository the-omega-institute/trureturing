"""Run the foreground pilot and completed-box resume on the installed host, then withdraw the aggregate."""
from datetime import datetime, timedelta, timezone
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
import json
import os
import shutil
import sqlite3
import subprocess
import sys

host, historical, fixtures, dataset, out = [Path(x).resolve() for x in sys.argv[1:]]
out.mkdir(parents=True,exist_ok=True)
spec=json.loads((fixtures/'binding.json').read_bytes())
pin=Path('Meta/tools-release.json')
profile=Path('Meta/prime-slab-flight/mise.toml')
program='trureturing-prime-slab-flight'
tool='http:'+program
module_name='_trureturing_prime_slab_flight.abi3.so'
def digest(path):
    with path.open('rb') as stream:
        import hashlib
        return hashlib.file_digest(stream,'sha256').hexdigest()
def dump(value):return json.dumps(value,sort_keys=True,separators=(',',':'))
def git(root,*args):return subprocess.check_output(['git','-C',root,*args],text=True).strip()
def run(stage,name,args,cwd,settings):
    place=out/stage
    place.mkdir(exist_ok=True)
    log=place/(name+'.stdout')
    err=place/(name+'.stderr')
    with log.open('wb') as stdout, err.open('wb') as stderr:
        response=subprocess.run(args,cwd=cwd,env=settings,stdout=stdout,stderr=stderr,timeout=2200)
    if response.returncode:
        raise RuntimeError((stage,name,response.returncode,err.read_bytes()[-2400:],log.read_bytes()[-1200:]))
    return log.read_text()
def env_for(stage):
    return env|{'MISE_'+key+'_DIR':str(scratch/'mise'/stage/key) for key in ('DATA','CACHE','STATE','CONFIG')}
def install(folder,stage,selected,asset,hashes):
    assert json.loads((folder/pin).read_bytes())==selected and not (folder/'tools').exists()
    package=scratch/(stage+'.tar.gz')
    with package.open('wb') as stream:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream','repos/the-omega-institute/trureturing-tools/releases/assets/'+str(asset)],stdout=stream,check=True)
    assert digest(package)==selected['sha256']
    run(stage,'install',[sys.executable,'-I','-B',folder/'.github/scripts/install-tools.py','--archive',package],folder,env)
    assert (folder/'tools/.release-sha256').read_text().strip()==selected['sha256']
    assert all(digest(folder/path)==expected for path,expected in hashes.items())
def positive():
    assert digest(dataset/'experiment.json')==spec['manifest_sha256']
    data=json.loads((dataset/'experiment.json').read_bytes())
    source=data['scientific_input'].copy()
    original_head=data['provenance']['source_repository_head']
    assert original_head=='031295a47d19b5ebfa33d2014ab7ad0c6d2c68d6'
    theory, evaluator=source['source_bindings']
    assert digest(host/evaluator['path'])==evaluator['sha256']
    target=theories/theory['path']
    target.parent.mkdir(parents=True)
    url='https://raw.githubusercontent.com/the-omega-institute/trureturing/'+original_head+'/'+theory['path']
    with urlopen(url,timeout=120) as remote, target.open('wb') as stream:
        shutil.copyfileobj(remote,stream)
    assert digest(target)==theory['sha256']
    records=[]
    for shard in data['representation']['shards']:
        assert digest(dataset/shard['path'])==shard['sha256']
        records.append({key:shard[key] for key in ('path','prime_support','sha256','reconstructed_jsonl_sha256')})
    source['corpus_bindings']={'repository':'the-omega-institute/trureturing-experiments','revision':spec['archive_revision'],'manifest_sha256':spec['manifest_sha256'],'shards':records}
    inputs.write_text(dump(source)+'\n')
    shutil.copyfile(inputs,out/'derived-input.json')
def grades(connection, records):
    math=sha256()
    for table,columns in [('boxes','id,document,complete,pilot,active'),('nodes','key,document,status,sign,pilot')]:
        rows=0
        for row in connection.execute(f'SELECT {columns} FROM {table} ORDER BY 1'):
            key,document,*extra=row
            doc=json.loads(document)
            if table=='nodes':
                assert extra==['completed','negative',1]
                assert len(doc['tiers'])==1
                tier=doc['tiers'][0]
                assert tier['precision']==128 and tier['domain_enclosed'] and tier['phase']=='pilot'
                assert tier['producer'] in records and tier['evaluation_ns']>=0
                # Wall costs and producer keys identify this invocation.
                del tier['producer'],tier['evaluation_ns']
            else:assert extra[0:2]==[1,1]
            math.update((dump([table,key,doc,*extra])+'\n').encode())
            rows+=1
        assert rows>0
    return math.hexdigest()
def exercise(folder,stage,selected,expected_digest=None):
    records=scratch/('pilot with spaces '+stage)
    database=records/'results.sqlite3'
    deadline=(datetime.now(timezone.utc)+timedelta(minutes=20)).isoformat()
    command=['make','-C',str(folder/'tools'),'prime-slab-cpu','CPU_SLAB_PHASE=pilot',
             'CPU_SLAB_BOXES=64','CPU_SLAB_INPUT='+str(inputs),'CPU_SLAB_SHA='+digest(inputs),
             'CPU_SLAB_OUTPUT='+str(records),'CPU_SLAB_DEADLINE='+deadline]
    settings=env_for(stage)
    reports=[]
    for index in range(2):
        printed=run(stage,'pilot' if index==0 else 'resume',command,folder,settings)
        row,=[json.loads(line) for line in printed.splitlines() if line.startswith('{')]
        saved=records/('result-'+row['producer']+'.json')
        assert row==json.loads(saved.read_bytes()) and digest(database)==row['database_sha256']
        assert row['exit_code']==0 and row['result']['reason']=='fixed-phase-complete'
        assert row['result']['boxes_processed']==(0 if index else 64)
        assert row['result']['boxes_skipped']==(64 if index else 0)
        assert row['coverage']==row['pilot'] and row['pilot']['boxes_complete']==64 and row['pilot']['raw_slots']==1600
        assert row['pilot']['exact_keys']==row['pilot']['completed_exact_keys']>0
        assert (row['measurement']['evaluation_ns']==0) == bool(index)
        shutil.copyfile(saved,out/stage/('resume.json' if index else 'pilot.json'))
        reports.append(row)
    assert reports[0]['coverage']==reports[1]['coverage']
    with sqlite3.connect(database) as conn:
        assert conn.execute('PRAGMA integrity_check').fetchone()==('ok',)
        producers={key:json.loads(doc) for key,doc in conn.execute('SELECT id,document FROM producers')}
        assert set(producers)=={x['producer'] for x in reports}
        for key,doc in producers.items():
            assert key==sha256(dump(doc).encode()).hexdigest() and doc['input_sha256']==digest(inputs)
            assert doc['inputs']==json.loads(inputs.read_bytes())
            for path,value in doc['program_sha256'].items():assert digest(folder/path)==digest(records/'producer-sources'/(value+'.py'))==value
            box=doc['exact_box_module_sha256']
            assert box in spec['boxes']['modules'].values() and digest(records/'producer-sources'/(box+'.so'))==box
            module=doc.get('flight_limits_sha256')
            if selected:
                assert module in spec['historical' if stage=='previous' else 'release']['binaries'].values() and digest(records/'producer-sources'/(module+'.so'))==module
            else:assert module is None
        scientific=grades(conn,producers)
        if expected_digest:assert scientific==expected_digest,(stage,expected_digest,scientific)
        (out/stage/'producers.json').write_text(dump(producers)+'\n')
    run(stage,'selftest',['make','-C',str(folder/'tools'),'prime-slab-cpu-test'],folder,settings)
    assert 'Ran 20 tests' in (out/stage/'selftest.stderr').read_text()
    return dict(scientific=scientific,module=module,keys=reports[0]['pilot']['exact_keys'],boxes=64,raw_slots=1600,
                first_cost_ns=reports[0]['measurement']['evaluation_ns'],resume_cost_ns=reports[1]['measurement']['evaluation_ns'])
assert git(host,'rev-parse','HEAD')==spec['head'] and git(historical,'rev-parse','HEAD')==spec['base']
with TemporaryDirectory(prefix='prime pilot ') as tmp:
    scratch=Path(tmp);theories=scratch/'theories';inputs=scratch/'scientific input.json'
    env=os.environ|dict(PYTHONDONTWRITEBYTECODE='1',MISE_YES='1',MISE_QUIET='1',MISE_TRUSTED_CONFIG_PATHS=str(host),
                        MISE_CEILING_PATHS=str(host.parent),SOURCE_THEORIES_DIR=str(theories),UV_CACHE_DIR=str(scratch/'uv'))
    install(historical,'original',spec['previous'],spec['old_asset'],spec['old_sources'])
    install(host,'ordinary',spec['selected'],spec['new_asset'],spec['new_sources'])
    positive()
    original=exercise(historical,'original',False)
    states={'original':original,'ordinary':exercise(host,'ordinary',True,original['scientific'])}
    active=host/profile
    selected_config=active.read_bytes();assert digest(active)==spec['profile']
    active.unlink()
    assert git(host,'diff','--name-only')==str(profile)
    states['withdrawn']=exercise(host,'withdrawn',False,original['scientific'])
    active.write_text(spec['historical_profile'])
    assert git(host,'diff','--name-only')==str(profile)
    states['previous']=exercise(host,'previous',True,original['scientific'])
    assert states['previous']['module']!=states['ordinary']['module']
    active.write_bytes(selected_config)
    states['restored']=exercise(host,'restored',True,original['scientific'])
    assert states['ordinary']['module']==states['restored']['module']
    cfg=env_for('independent');cfg['MISE_TRUSTED_CONFIG_PATHS']=str(host)
    base=['mise','--quiet','-C',str(active.parent)]
    run('independent','install',base+['install',tool],host,cfg)
    lib=Path(run('independent','where',base+['where',tool],host,cfg).strip())/module_name
    assert digest(lib)==states['ordinary']['module']
    for parent,name in ((host,'tools'),(host/'build','tools-releases')):
        path=parent/name
        if path.exists():path.rename(scratch/('detached-'+name))
    (host/pin).unlink()
    # The preceding operator already selected the issued exact-box module. The independent
    # reference is the separately checked-out original mathematical author, not this adapter.
    oracle=Path(os.environ['GITHUB_WORKSPACE'])/'original-math/tools/scripts/agent/prime_slab_cpu.py'
    transcript=run('independent','author',[sys.executable,'-IB',fixtures/'author.py',lib,oracle,dataset/'experiment.json'],host,cfg)
    assert '3444 full behavior and observation-order comparisons' in transcript
    assert not (host/'tools').is_dir() and git(host,'diff','--name-only')==str(pin)
    subprocess.run(['git','-C',host,'restore','--',str(pin)],check=True)
    assert not git(host,'status','--porcelain') and not git(historical,'status','--porcelain')
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states,independent=dict(trials=3444,module=digest(lib))),indent=2)+'\n')
