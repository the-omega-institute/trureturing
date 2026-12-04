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
 infra=sorted(l for l in result.stderr.decode().splitlines() if 'host does not select the supported compiled-judge runtime' in l)
 rec=dict(infra=infra,case=label,exit=result.returncode,findings=len(diags),digest=hashlib.sha256(('\n'.join(diags)+'\n').encode()).hexdigest(),target=[s for s in diags if any(' '+f+':' in s for f in source['names'])])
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
  for mode in ('cold_original','cold_candidate','cold_rollback','original','candidate','rollback'):
   git('switch','--quiet','--detach',source['states'][mode])
   if mode.startswith('cold'):assert not any((host/p).exists() for p in ['tools','build/tools-releases','Meta/tools-release.json'])
   for label,args in [('make',['filemap-conform']),('unit',['ci-unit','UNIT=filemap'])]:
    rec,diags=run(mode+'-'+label,args);records.append(rec)
    if label=='make':data[mode]=diags
    else:assert diags==data[mode] and rec['exit']==records[-2]['exit']
   if mode.startswith('cold'):assert not (host/'tools').exists()
   if mode in ['original','candidate','rollback']:
    assert not diags and rec['exit']==0 and not rec['infra'],(mode,records[-1])
   elif mode=='cold_candidate':
    assert len(diags)>500 and rec['exit']!=0 and not rec['infra'],(mode,records[-1])
   else:assert not diags and rec['exit']==2 and len(rec['infra'])==1,(mode,rec)
   (out/'partial.json').write_text(json.dumps(records,indent=2)+'\n')
 assert data['cold_original']==data['cold_rollback']==[] and len(data['cold_candidate'])>500
result=dict(base=source['base'],head=source['head'],rollback=source['rollback'],rows=records)
p=out/'results.part';p.write_text(json.dumps(result,indent=2)+'\n');p.replace(out/'results.json')
