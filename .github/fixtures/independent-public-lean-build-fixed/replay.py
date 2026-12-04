from contextlib import ExitStack
from pathlib import Path
import fcntl,hashlib,json,os,shutil,subprocess,sys,tempfile
local=len(sys.argv)>1
if local:
 d=Path(__file__).resolve().parent;r=d.parent;stage=d/('host-'+sys.argv[1]);stage.mkdir(exist_ok=True)
 subprocess.run(['node',r/'wait-dir-file.cjs',stage/'candidate.json'],check=True)
 c=json.loads((stage/'candidate.json').read_bytes());host=r/'cache-prepare-workspace/mac-host';out=stage/'mac'
else:
 host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';c=json.loads(os.environ['BUILD_REVISIONS'])
out.mkdir(parents=True,exist_ok=True)
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),STRATALINT_CACHE_WRITES='false',STRATALINT_ACTIONS_CACHE_SEEDED='1',STRATALINT_ACCEPT_COLD_BUILD='1',MSBUILDDISABLENODEREUSE='1',UseSharedCompilation='false',PYTHONDONTWRITEBYTECODE='1')
if local:
 for k,p in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:env[k]=str(r/'frozen-retirement'/p)
 env['PATH']=str(r/'lean-workspace-runtime/aggregate-bin')+':'+env['PATH']
for k in ['STRATALINT_LEAN_PRODUCER_DLL','TRURETURING_LAKE_BUILD_PLAN','TRURETURING_COMPILED_JUDGE_RUNTIME','LEAN_SKIP_LOCK','FULL_BUILD']:env.pop(k,None)
def git(*aa):return subprocess.check_output(['git',*aa],cwd=host,text=True).strip()
def park(st,p,b):
 if p.exists() or p.is_symlink():p.rename(b)
 def restore():
  if p.exists() or p.is_symlink():p.rename(b.with_name(b.name+'.generated'))
  if b.exists() or b.is_symlink():b.rename(p)
 st.callback(restore)
rows=[];target='D5.S0.Carrier.Ring';product=host/'.lake/build/lib/lean/D5/S0/Carrier/Ring.olean'
def run(label,args,ok,needle='',extra=None):
 log=out/(label+'.log');effective=env|(extra or {})
 with log.open('wb') as stream:rc=subprocess.run(args,cwd=host,env=effective,stdout=stream,stderr=subprocess.STDOUT).returncode
 msg=log.read_text(errors='replace');print(label,rc,msg[-210:],flush=True)
 assert (rc==0)==ok and needle in msg,(label,rc,msg[-1300:])
 row=dict(case=label,exit=rc)
 if ok and args[0]=='make' and '-n' not in args:
  subprocess.run(['lake','--no-build','build',target],cwd=host,env=effective,check=True,capture_output=True);row['sha256']=hashlib.sha256(product.read_bytes()).hexdigest()
 rows.append(row);(out/'partial.json').write_text(json.dumps(rows,indent=2)+'\n')
 return msg
def plan(label,goal,independent):
 text=run(label,['make','-n',goal,'LEAN_TARGETS='+target],True)
 assert ('python3 -I -B .github/scripts/install-tools.py' in text)!=independent and (' -C Meta/lean-build-workspace exec' in text)==independent
with tempfile.TemporaryDirectory(dir=out.parent) as td,ExitStack() as restore:
 td=Path(td)
 if local:
  lock=restore.enter_context((host.parent/'make-host.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
 old=git('rev-parse','HEAD');assert not git('status','--porcelain')
 restore.callback(git,'switch','--quiet','--detach',old);git('switch','--quiet','--detach',c['base'])
 for p in ['tools','build/tools-releases']:park(restore,host/p,td/Path(p).name)
 # A single target's previous olean is removed. Everything else belongs to the existing dependency cache.
 if product.exists():park(restore,product,td/'Ring.olean')
 plan('original-plan','lean',False)
 run('original-build',['make','build','LEAN_TARGETS='+target],True,'LEAN_CACHE')
 orig=rows[-1]['sha256'];stamp=host/'tools/.release-sha256';lockdir=host/'build/tools-releases'
 assert stamp.is_file();stamp_value=stamp.read_bytes();legacy=host/'tools/scripts/worktree/lean-cache-run.sh';pre=(legacy.stat().st_ino,legacy.read_bytes())
 git('switch','--quiet','--detach',c['head']);plan('candidate-lean-plan','lean',True);plan('candidate-build-plan','build',True)
 run('installed-aggregate-build',['make','lean','LEAN_TARGETS='+target],True,'LEAN_CACHE')
 assert stamp.read_bytes()==stamp_value and (legacy.stat().st_ino,legacy.read_bytes())==pre
 with ExitStack() as fresh:
  for p in ['tools','build/tools-releases']:park(fresh,host/p,td/('installed-'+Path(p).name))
  run('pin-declared-clean',['make','build','LEAN_TARGETS='+target],True,'LEAN_CACHE')
  assert not stamp.exists() and not list(lockdir.glob('*.tar.gz'))
  launcher=host/'tools/scripts/worktree/lean-cache-public-build.sh';inode=launcher.stat().st_ino
  run('warm-scoped',['make','lean','LEAN_TARGETS='+target],True,'LEAN_CACHE')
  assert inode==launcher.stat().st_ino
  run('bad-target',['make','build','LEAN_TARGETS=D5.NonexistentPublicBuildProbe'],False,'build failed')
  run('full-guard',['make','lean'],False,'full build requires explicit FULL_BUILD=1')
  run('approved-full-preflight',['make','build','FULL_BUILD=1'],False,'candidate producer DLL is absent',{'STRATALINT_LEAN_PRODUCER_DLL':str(td/'not-installed.dll')})
  before=launcher.read_bytes();launcher.write_bytes(b'modified for collision check\n')
  run('local-modification',['make','lean','LEAN_TARGETS='+target],False,'runtime file collision')
  assert launcher.read_bytes()==b'modified for collision check\n';launcher.write_bytes(before)
  git('switch','--quiet','--detach',c['nopin']);run('aggregate-retired',['make','lean','LEAN_TARGETS='+target],True,'LEAN_CACHE')
  assert not stamp.exists() and not list(lockdir.glob('*.tar.gz'))
 git('switch','--quiet','--detach',c['rollback']);plan('rollback-plan','build',False)
 run('rollback-build',['make','build','LEAN_TARGETS='+target],True,'LEAN_CACHE')
 assert all(x.get('sha256',orig)==orig for x in rows)
 result=out/'results.json';tmp=result.with_suffix('.part');tmp.write_text(json.dumps(rows,indent=2)+'\n');tmp.replace(result)
