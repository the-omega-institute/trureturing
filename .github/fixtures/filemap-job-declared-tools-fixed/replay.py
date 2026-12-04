from contextlib import ExitStack
from pathlib import Path
import fcntl,hashlib,json,os,platform,subprocess,sys,tempfile
local=len(sys.argv)>1
if local:
 d=Path(__file__).resolve().parent;r=d.parent;out=d/('host-'+sys.argv[1])/'mac';host=d/'disposable'
 c=json.loads((out.parent/'candidate.json').read_bytes())
else:
 host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';c=json.loads(os.environ['BUILD_REVISIONS'])
out.mkdir(exist_ok=True,parents=True)
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_ACTIVATE_AGGRESSIVE='1',PYTHONDONTWRITEBYTECODE='1',CI='true',CI_DOTNET_PREPARED='0',DOTNET_CLI_UI_LANGUAGE='en-US',GITHUB_WORKSPACE=str(host))
if local:
 for k,v in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:env[k]=str(r/'frozen-retirement'/v)
 env['PATH']=str(r/'lean-workspace-runtime/aggregate-bin')+':'+env['PATH']
def git(*a):return subprocess.check_output(['git',*a],cwd=host,text=True).strip()
def park(stack,p,target):
 if p.exists() or p.is_symlink():p.rename(target)
 def restore():
  if p.exists() or p.is_symlink():p.rename(target.with_name(target.name+'.replay'))
  if target.exists() or target.is_symlink():target.rename(p)
 stack.callback(restore)
def shell(label,program,extra=None):
 e=env|{'GITHUB_OUTPUT':str(out/(label+'.output'))}|(extra or {})
 of=Path(e['GITHUB_OUTPUT']);of.unlink(missing_ok=True)
 p=subprocess.run(['bash','-e','-o','pipefail','-c',program],cwd=host,env=e,capture_output=True)
 for stream in ['stdout','stderr']:(out/(label+'.'+stream)).write_bytes(getattr(p,stream))
 return p,(of.read_text().strip() if of.exists() else '')
def sha(value):return hashlib.sha256(value).hexdigest()
def replay(name,key,variant):
 rev=c[key];git('switch','--quiet','--detach',rev)
 if 'origin' not in git('remote').splitlines():git('remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
 block=(host/'.github/workflows/ci-current.yml').read_text().split('\n  filemap:\n',1)[1].split('\n  chrono-filemap:\n',1)[0]
 installer='python3 .github/scripts/install-tools.py'
 guard="if: hashFiles('Meta/tools-release.json') != ''"
 assert block.count(installer)==1 and (guard in block)==(variant=='candidate')
 row=dict(case=name)
 pin=host/'Meta/tools-release.json'
 attempted=guard not in block or pin.is_file()
 row['install']=attempted
 if attempted:
  install,_=shell(name+'-install',installer)
  row['install_exit']=install.returncode
  if name.startswith(('retired-','bad-')):
   assert install.returncode!=0 and (b'Meta/tools-release.json' in install.stderr if name.startswith('retired-') else b'JSON' in install.stderr or b'Expecting' in install.stderr),(name,install.stderr[-1200:])
   row['terminal']='installer';rows.append(row);print(row,flush=True);return
  assert install.returncode==0,(name,install.stderr[-1200:])
 else:
  assert name=='retired-candidate' and not pin.exists()
 parent=git('rev-parse',rev+'^1')
 verify=block.split('        run: |\n',1)[1].split('      - id: definition',1)[0]
 result,verified=shell(name+'-verify',verify,dict(GITHUB_EVENT_NAME='push',GITHUB_SHA=rev,JOB_EVENT_REVISION=parent))
 assert result.returncode==0,(name,result.stderr[-1200:],verified)
 row['verified']=True
 definition,= [x.strip()[5:] for x in block.splitlines() if x.strip().startswith('run: ') and '--describe filemap' in x]
 p,desc=shell(name+'-describe',definition)
 assert p.returncode==0 and desc.startswith('definition='),(name,p.stderr[-1200:],desc)
 v=json.loads(desc.split('=',1)[1]);assert v['dotnet'] is False and v['command']=='make filemap-conform'
 row['definition']=v
 budget=out/(name+'-budget')
 rc,_=shell(name+'-budget','mise exec http:chrono-ci -- chrono-ci budget-seconds restore "$BUDGET" 7200 7200.0',dict(BUDGET=str(budget)))
 assert rc.returncode==0,(name,rc.stderr[-1200:])
 run,=[x.strip()[5:] for x in block.splitlines() if x.strip().startswith('run: ') and x.strip().endswith('trureturing-ci-check unit filemap')]
 unit,outputs=shell(name+'-unit',run,dict(STRATALINT_CI_COMPUTE_BUDGET=str(budget)))
 diags=[x for x in unit.stdout.splitlines() if x.startswith(b'FILEMAP-')]
 records=[json.loads(x[len(b'CI_CHECK '):]) for x in unit.stdout.splitlines() if x.startswith(b'CI_CHECK ')]
 result,=[x for x in records if x.get('check')=='filemap']
 assert result['exit']==unit.returncode and bool(outputs)==(unit.returncode==0),(name,result,unit.returncode,outputs)
 row.update(code=unit.returncode,unit=outputs,check=result,diagnostics=len(diags),diagnostics_sha=sha(b'\n'.join(diags)+b'\n'),terminal='unit')
 if name.startswith('retired-'):
  assert unit.returncode and diags and not any((host/p).exists() for p in ['tools','build/tools-releases','Meta/tools-release.json']),(name,unit.returncode,len(diags),unit.stderr[-1500:])
  direct,_=shell(name+'-direct','make filemap-conform')
  actual=[line for line in direct.stdout.splitlines() if line.startswith(b'FILEMAP-')]
  assert direct.returncode and actual==diags and not any((host/p).exists() for p in ['tools','build/tools-releases','Meta/tools-release.json'])
  row['direct_same']=True
 elif name=='unregistered':
  assert unit.returncode and any(b'unregistered-filemap-job' in x for x in diags),(name,diags[:5],unit.stderr[-600:])
 else:
  assert unit.returncode==0 and outputs=='unit=filemap',(name,unit.returncode,unit.stderr[-1000:],diags[:5])
 rows.append(row);print(row,flush=True)
rows=[]
with tempfile.TemporaryDirectory(dir=out.parent) as name,ExitStack() as restore:
 td=Path(name)
 if local:
  lock=restore.enter_context((host.parent/'make-host.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
 old=git('rev-parse','HEAD');assert not git('status','--porcelain')
 restore.callback(git,'switch','--quiet','--detach',old)
 for x in ['tools','build/tools-releases']:park(restore,host/x,td/('work-'+Path(x).name))
 for label,key,variant in [('original','base','original'),('candidate','head','candidate'),('rollback','rollback','rollback'),('unregistered','unregistered','candidate')]:replay(label,key,variant)
 with ExitStack() as no:
  for x in ['tools','build/tools-releases']:park(no,host/x,td/('pinned-'+Path(x).name))
  for group in ['retired','bad']:
   for variant in ['original','candidate','rollback']:replay(group+'-'+variant,group+'_'+variant,variant)
 assert len(rows)==10
 part=out/'results.part';part.write_text(json.dumps(rows,indent=2)+'\n');part.replace(out/'results.json')
