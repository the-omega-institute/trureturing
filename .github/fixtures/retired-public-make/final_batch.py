from pathlib import Path
from hashlib import sha256
import json,os,subprocess,time

output = Path(os.environ['RUNNER_TEMP'])/'retirement-results'
plan_path = output/'current-lean-plan.json'
data = json.loads(plan_path.read_bytes())
source = json.loads(os.environ['RETIREMENT_REFS'])
git = lambda *args: subprocess.check_output(['git',*args],text=True).strip()
assert git('rev-parse','HEAD') == source['retired'] and git('rev-parse','HEAD^{tree}') == source['tree']
assert sha256(plan_path.read_bytes()).hexdigest() == 'b5f992aa62af4cb177f97b76c1a113e9f195d01a2f684e38a1f6e024681ae1c7'
assert not data['paths'] and not data['definitions'] and len(set(data['targets']))==len(data['targets'])==7245
batches = [[]]
size = 0
for name in data['targets']:
    extra = len(name.encode()) + 1
    if size + extra > 60000:
        batches.append([])
        size = 0
    batches[-1].append(name)
    size += extra
counts = [len(batch) for batch in batches]
assert counts == [1061,1015,941,1040,958,985,884,361]
targets = sorted(batches[7])
seed = json.loads((output/'native-seed.json').read_bytes())
registered = seed['commands']['registered-restore']
assert seed['source']==source and seed['end_clean'] and registered['exit']==0 and '--version' not in registered['argv']
producer = Path(registered['argv'][registered['argv'].index('--utility-reader')+1])
assert producer.is_file()
directory = output/'final-batch'
directory.mkdir()
report = directory/'scoped-lean-report.json'
args = 'LEAN_TARGETS='+' '.join(targets)
env = os.environ | dict(LEAN_NUM_THREADS='1',FULL_BUILD='0',LEAN_REPORT=str(report),STRATALINT_LEAN_PRODUCER_DLL=str(producer))
record = dict(source=source,scope=seed['scope_sha256'],batch_counts=counts,targets=targets,commands={},report={})
def save():
    (directory/'batch.json').write_text(json.dumps(record,indent=2)+'\n')
def run(name,command):
    started=time.monotonic()
    with (directory/(name+'.stdout')).open('wb') as stdout,(directory/(name+'.stderr')).open('wb') as stderr:
        p=subprocess.run(command,env=env,stdout=stdout,stderr=stderr)
    row={'argv':command,'exit':p.returncode,'seconds':round(time.monotonic()-started,2)}
    record['commands'][name]=row
    save()
    print(name,p.returncode,row['seconds'],flush=True)
    return p.returncode
assert not git('status','--porcelain')
save()
status=run('prepare',['make','lean-report-prepare',args])
if status==0:
    status=run('report',['make','lean-report-scoped',args])
if status==0:
    roots=directory/'roots';roots.write_bytes(b''.join((x.replace('.','/')+'.lean').encode()+b'\0' for x in targets))
    docs=directory/'documents';docs.write_bytes(b'')
    record['report']={p.name:sha256(p.read_bytes()).hexdigest() for p in directory.glob('scoped-lean-report*') if p.is_file()}
    assert 'scoped-lean-report.json' in record['report']
    status=run('scribe',[env['TRURETURING_SCRIBE_CONTENT'],'content-check','--scoped','--report',str(report),'--targets-from',str(roots),'--paths-from',str(docs)])
record['end_clean']=not git('status','--porcelain')
save()
assert record['end_clean']
raise SystemExit(status)
