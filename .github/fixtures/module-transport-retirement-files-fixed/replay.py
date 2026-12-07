from contextlib import ExitStack
from pathlib import Path
import collections,fcntl,hashlib,json,os,subprocess,sys,tempfile
local=len(sys.argv)==2
if local:
 d=Path(__file__).resolve().parent;root=d.parents[2]/'root';stage=d/('host-'+sys.argv[1]);out=stage/'mac';host=d.parents[1]/'next-entry/host'
 source=json.loads(subprocess.check_output([sys.executable,d.parents[1]/'judge/wait-descendant.py',stage/'candidate.json']))
else:
 host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';source=json.loads(os.environ['FILEMAP_REPLAY'])
out.mkdir(exist_ok=True,parents=True)
def git(*args):return subprocess.check_output(['git',*args],cwd=host,text=True).strip()
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),'MISE_ACTIVATE_AGGRESSIVE':'1','PYTHONDONTWRITEBYTECODE':'1'}
if local:
 env['PATH']='/opt/homebrew/bin:'+env['PATH']
 for k,v in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:env[k]=str(root/'frozen-retirement'/v)
def run(label,args):
 result=subprocess.run(['make',*args],cwd=host,env=env,capture_output=True)
 (out/(label+'.stdout')).write_bytes(result.stdout);(out/(label+'.stderr')).write_bytes(result.stderr)
 diags=sorted(l for l in result.stdout.decode().splitlines() if l.startswith('FILEMAP-'))
 rec=dict(case=label,exit=result.returncode,findings=len(diags),digest=hashlib.sha256(('\n'.join(diags)+'\n').encode()).hexdigest(),target=[s for s in diags if any(' '+f+':' in s for f in set(source['names']+source['patterns']))])
 print(label,result.returncode,len(diags),rec['target'],flush=True);return rec,diags
data={};records=[]
with ExitStack() as stack,tempfile.TemporaryDirectory(dir=out.parent) as scratch:
 if local:
  lock=stack.enter_context((d.parent/'workspace.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
 initial=git('rev-parse','HEAD');assert not git('status','--porcelain');temporary=Path(scratch)
 with ExitStack() as restore:
  restore.callback(git,'switch','--quiet','--detach',initial)
  for path in [host/'tools',host/'build/tools-releases']:
   parked=temporary/path.name
   if path.exists():path.rename(parked)
   def recover(path=path,parked=parked):
    if path.exists():path.rename(parked.with_name(parked.name+'.new'))
    if parked.exists():parked.rename(path)
   restore.callback(recover)
  for mode in ('cold_original','cold_candidate','original','archive_only','candidate','rollback'):
   git('switch','--quiet','--detach',source['states'][mode])
   if mode.startswith('cold'):assert not any((host/p).exists() for p in ['tools','build/tools-releases','Meta/tools-release.json'])
   for label,args in [('make',['filemap-conform']),('unit',['ci-unit','UNIT=filemap'])]:
    rec,diags=run(mode+'-'+label,args);records.append(rec)
    if label=='make':data[mode]=diags
    else:assert diags==data[mode] and rec['exit']==records[-2]['exit']
   if mode.startswith('cold'):assert not (host/'tools').exists()
   else:
    expected=mode in ['original','rollback']
    for f in source['names']:assert (host/f).is_file()==expected
   if mode in ['original','candidate']:assert not diags and rec['exit']==0,(mode,records[-1])
   else:assert diags and rec['exit']!=0,(mode,records[-1])
   (out/'partial.json').write_text(json.dumps(records,indent=2)+'\n')
 old=collections.Counter(data['cold_original']);new=collections.Counter(data['cold_candidate'])
 removed=sorted((old-new).elements());assert not (new-old)
 assert len(removed)==len(source["patterns"]) and all(any(line.startswith('FILEMAP-PATTERN-EMPTY '+f+':') for line in removed) for f in source['patterns'])
 assert data['archive_only']==removed
 expected=sorted([line for name in source['names'] for line in (
     'FILEMAP-UNCLASSIFIED '+name+': tracked repository file matches no FILEMAP pattern',
     'FILEMAP-PATH-POLICY '+name+': path must match exactly one FILEMAP entry; matches=0')])
 assert data['rollback']==expected,(data['rollback'],expected)
result=dict(base=source['base'],head=source['head'],rollback=source['rollback'],rows=records,removed=removed,restored_archive=data['rollback'])
p=out/'results.part';p.write_text(json.dumps(result,indent=2)+'\n');p.replace(out/'results.json')
