"""Replay the installed check-current command and the real make test caller."""
from contextlib import ExitStack
from pathlib import Path
import collections,fcntl,hashlib,json,os,subprocess,sys
local=len(sys.argv)>1
if local:
 d=Path(__file__).resolve().parent;r=d.parents[1]/'root';side=d/('host-'+sys.argv[1]);out=side/'mac'
 host=r/'clean-admission-2d62e49d/host'
 subprocess.run(['node',r/'wait-dir-file.cjs',side/'candidate.json'],check=True)
 record=json.loads((side/'candidate.json').read_bytes());states=record['clean']
else:
 host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
 states=json.loads(os.environ['INSPECTOR_STATES'])
out.mkdir(exist_ok=True,parents=True)
empty=out/'empty.paths';reports=out/'reports';empty.write_bytes(b'');reports.write_bytes(b'')
def git(*args):return subprocess.check_output(['git',*args],cwd=host,text=True).strip()
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_ACTIVATE_AGGRESSIVE='1',DOTNET_EnableDiagnostics='0',DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1',STRATALINT_CACHE_WRITES='false',FULL_BUILD='0')
if local:
 for name,p in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:
  env[name]=str(r/'frozen-retirement'/p)
def call(*args,child=None):
 return subprocess.check_output(args,cwd=host,env=child or env,text=True).strip()
def which(location,tool,binary,child=None):
 return call('mise','-q','-C',host/location,'exec','http:'+tool,'--','sh','-c','command -v "$1"','sh',binary,child=child)
def summary(raw):
 text=raw.decode()
 for ix,ch in enumerate(text):
  if ch!='{':continue
  try:obj,_=json.JSONDecoder().raw_decode(text[ix:])
  except ValueError:continue
  if isinstance(obj,dict) and 'diagnostics' in obj:return obj['diagnostics']
 raise AssertionError('missing admission result: '+text[-1000:])
def replay(label,cmd):
 run=subprocess.run(cmd,cwd=host,env=env,capture_output=True)
 (out/(label+'.stdout')).write_bytes(run.stdout);(out/(label+'.stderr')).write_bytes(run.stderr)
 if not run.stdout:print(label,'exit',run.returncode,run.stderr[-1600:],flush=True)
 diags=summary(run.stdout)
 blocking=[item for item in diags if item['AdmissionEffect']!=0]
 canonical=json.dumps(sorted(json.dumps(item,ensure_ascii=False,sort_keys=True) for item in diags),ensure_ascii=False)
 counts=dict(sorted(collections.Counter(item['RuleId']['Value'] for item in diags).items()))
 result=dict(case=label,exit=run.returncode,total=len(diags),blocking=blocking,counts=counts,digest=hashlib.sha256(canonical.encode()).hexdigest())
 print(label,run.returncode,len(diags),len(blocking),flush=True)
 return result
rows=[]
with ExitStack() as st:
 if local:lock=st.enter_context((host.parent/'probe.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
 old=git('rev-parse','HEAD');assert not git('status','--porcelain')
 st.callback(git,'switch','--quiet','--detach',old)
 for mode in ['original','only-five','candidate','rollback']:
  git('switch','--quiet','--detach',states[mode]);assert not (host/'Meta/tools-release.json').exists() and not (host/'tools').exists()
  call('make','install-inspector-manifests')
  location='.config/mise/conf.d'
  child=env|dict(MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml',MISE_CEILING_PATHS=str((host/location).parent))
  call('mise','-C',host/location,'install','http:trureturing-interface-inventory',child=child)
  env['TRURETURING_REG_MANIFEST']=which(location,'trureturing-interface-inventory','trureturing-reg-manifest',child)
  env['TRURETURING_INTERFACE_INVENTORY']=which(location,'trureturing-interface-inventory','trureturing-interface-inventory',child)
  env['TRURETURING_REG_CONFIG_DIR']=str(host/location)
  env['TRURETURING_SCRIBE_PROJECTION']=which('Meta/local-gate','trureturing-scribe-lean-inputs','trureturing-scribe')
  runner=which('Meta/current-admission','trureturing-admission','trureturing-admission')
  direct=replay(mode+'-check-current',[runner,'check-current','--changed-paths-from',empty,'--scoped-reports-from',reports])
  through_make=replay(mode+'-make-test',['make','test','BASE=HEAD'])
  rows.extend([direct,through_make])
  (out/'partial.json').write_text(json.dumps(rows,indent=2)+'\n')
  for key in ['digest','blocking','counts','total']:
   assert direct[key]==through_make[key],(mode,key)
  errors=direct['blocking']
  if mode=='candidate':
   assert direct['exit']==through_make['exit']==0 and not errors,rows[-2:]
  else:
   assert direct['exit']==1 and through_make['exit']==2,rows[-2:]
   expected=['SL-015'] if mode=='only-five' else ['SL-003','SL-015']
   name='tools/TOWER.yaml' if mode=='only-five' else 'tools/StrataLint.Cli/packages.lock.json'
   assert [v['RuleId']['Value'] for v in errors]==expected and all(v['Path']=='Meta/ci-checks.json' and v['Message'].endswith('registered input is absent: '+v['RuleId']['Value']+': '+name) for v in errors), (mode,errors)
 assert len(rows)==8 and rows[0]['digest']==rows[6]['digest']
 assert not (host/'Meta/tools-release.json').exists() and not (host/'tools').exists()
(out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
