"""Replay the public preparation shell and compare actual root/Reg compiler outputs."""
from contextlib import ExitStack
from pathlib import Path
import fcntl,hashlib,json,os,shutil,subprocess,sys,tempfile
local=len(sys.argv)>1
if local:
 host=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();revs=json.loads(Path(sys.argv[3]).read_bytes())['measured']
 lock=(host.parent/'make-host.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX)
else:
 host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';revs=json.loads(os.environ['MEASURED_REVISIONS'])
out.mkdir(parents=True,exist_ok=True)
def git(*cmd):return subprocess.check_output(['git',*cmd],cwd=host,text=True).strip()
def move(p,s):
 if p.exists() or p.is_symlink():p.rename(s)
def restore(p,s):
 move(p,s.with_name(s.name+'.made'));move(s,p)
def park(st,p,s):
 move(p,s);st.callback(restore,p,s)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),STRATALINT_CACHE_WRITES='false',STRATALINT_ACTIONS_CACHE_SEEDED='1',MSBUILDDISABLENODEREUSE='1',UseSharedCompilation='false',RUNNER_TEMP=str(out),PYTHONDONTWRITEBYTECODE='1',STRATALINT_ACCEPT_COLD_BUILD='1')
if local:
 r=host.parent.parent
 for k,v in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:env[k]=str(r/'frozen-retirement'/v)
 env['PATH']=str(r/'lean-workspace-runtime/aggregate-bin')+':'+env['PATH']
for k in ['STRATALINT_LEAN_PRODUCER_DLL','STRATALINT_LEAN_CACHE_DONOR_REPOSITORY','LEAN_CACHE_SPARSE_PLAN','LEAN_CACHE_RELEASE_VOLUMES','GITHUB_ENV','GITHUB_OUTPUT']:env.pop(k,None)
action=['bash','.github/actions/lean-cache-release-seed/prepare-compiler.sh'];rows=[]
def save(file,data):
 p=out/file;t=p.with_suffix('.part');t.write_text(json.dumps(data,indent=2)+'\n');t.replace(p)
def run(case,code,needle,opts=None,args=None,cwd=None,use_api=True):
 path=out/(case+'.log');actual=env|{'GITHUB_SHA':git('rev-parse','HEAD')}|(opts or {})
 if use_api:actual['PATH']=str(binpath)+':'+actual['PATH']
 count=len(api.read_text().splitlines()) if api.exists() else 0
 with path.open('wb') as log:rc=subprocess.run(args or action,cwd=cwd or host,env=actual,stdout=log,stderr=subprocess.STDOUT).returncode
 msg=path.read_text(errors='replace');print(case,rc,msg[-420:],flush=True)
 assert rc==code and needle in msg,(case,rc,needle,msg[-1700:])
 phases=[json.loads(x.split(' ',1)[1]) for x in msg.splitlines() if x.startswith('LEAN_CACHE_RELEASE_PROGRESS ')]
 calls=api.read_text().splitlines()[count:] if api.exists() else []
 rows.append(dict(case=case,exit=rc,revision=git('rev-parse','HEAD'),phases=phases,calls=calls))
 save('partial.json',rows)
 return rows[-1]
def check_products(row,expected=None):
 assert [p['phase'] for p in row['phases']]==['compile_started','compile_ready'] and len(row['calls'])==3,row
 products=[host/'.lake/build/lib/lean/D5/S0/Carrier/Ring.olean',host/'.lake/build/reg/lib/lean/Reg/Support/SourceSelection.olean']
 result={p.relative_to(host).as_posix():digest(p) for p in products};row['products']=result
 assert not expected or result==expected,(result,expected)
 return result,[(p.stat().st_ino,p.stat().st_mtime_ns) for p in products]
orig=git('rev-parse','HEAD');assert not git('status','--porcelain')
with tempfile.TemporaryDirectory(dir=out.parent,prefix='verify-compiler-') as td,ExitStack() as st:
 tmp=Path(td);binpath=tmp/'fixture-api';binpath.mkdir();api=tmp/'api.jsonl';shim=binpath/'gh'
 shim.write_text("""#!/usr/bin/env python3
import json,os,sys
from pathlib import Path
a=sys.argv[1:];root='repos/fixture/private/';branch='integration-ci-compiler-prepare-tests';sha=os.environ['GITHUB_SHA']
if len(a)!=2 or a[0]!='api' or not a[1].startswith(root):raise SystemExit('read-only fixture transport rejected '+repr(a))
key=a[1][len(root):]
with Path(os.environ['TEST_API_CALLS']).open('a') as f:print(key,file=f)
if key=='branches/'+branch:r={'name':branch,'protected':os.environ.get('TEST_UNPROTECTED')!='1','commit':{'sha':sha}}
elif key=='compare/'+sha+'...'+sha:r={'status':'identical','merge_base_commit':{'sha':sha}}
elif key=='actions/runs/272/attempts/1':r={'id':272,'run_attempt':1,'event':'workflow_dispatch','head_sha':sha,'path':'.github/workflows/ci-publication-verify.yml','head_branch':branch,'repository':{'full_name':'fixture/private'}}
else:raise SystemExit('unexpected read '+repr(key))
print(json.dumps(r))
""");shim.chmod(0o755)
 branch='refs/heads/integration-ci-compiler-prepare-tests'
 env.update(STRATALINT_CACHE_REPO='fixture/private',GITHUB_REPOSITORY='fixture/private',GITHUB_REF=branch,GITHUB_WORKFLOW_REF='fixture/private/.github/workflows/ci-publication-verify.yml@'+branch,GITHUB_RUN_ID='272',GITHUB_RUN_ATTEMPT='1',GITHUB_EVENT_NAME='workflow_dispatch',GITHUB_ACTIONS='true',GITHUB_REF_PROTECTED='true',LEAN_CACHE_MODE='verification',LEAN_CACHE_INDEXED='1',TEST_API_CALLS=str(api),TRURETURING_MAINTENANCE_LOG_DIR=str(tmp/'maintenance'))
 st.callback(git,'switch','--quiet','--detach',orig)
 for name,tag in [('tools','tools'),('build/tools-releases','archives')]:park(st,host/name,tmp/tag)
 git('switch','--quiet','--detach',revs['original'])
 run('aggregate-install',0,'Installed tools',args=['python3','.github/scripts/install-tools.py'],use_api=False)
 expected=None
 for key in ['original','candidate','rollback']:
  git('switch','--quiet','--detach',revs[key])
  if key=='candidate':
   # Prove the prepared-host route executes package-owned Release logic.
   body=host/'tools/scripts/worktree/lean-cache-publish.sh';move(body,tmp/'old-driver')
  row=run(key+'-prepare',0,'compile_ready');expected,before=check_products(row,expected)
  if key=='candidate':
   warm=run('candidate-warm',0,'compile_ready');_,after=check_products(warm,expected);assert before==after
   reg=host/'.lake/build/reg/lib/lean/Reg/Support/SourceSelection.olean';reg.unlink();reg.with_suffix('.trace').unlink(missing_ok=True)
   check_products(run('candidate-partial',0,'compile_ready'),expected)
   run('bad-reader',2,'producer DLL',{'STRATALINT_LEAN_PRODUCER_DLL':str(tmp/'missing.dll')})
   run('wrong-run',2,'verification requires',{'GITHUB_EVENT_NAME':'pull_request'})
   run('unprotected',2,'source branch is not protected',{'TEST_UNPROTECTED':'1'})
   run('missing-ref',1,'GITHUB_REF',{'GITHUB_REF':''})
   mode=host/'lakefile.toml';saved=mode.read_bytes();mode.write_bytes(saved+b'\n')
   try:run('dirty-source',2,'clean fixed source checkout')
   finally:mode.write_bytes(saved)
   fallback=[('production',{'LEAN_CACHE_MODE':'production'}),('candidate-mode',{'LEAN_CACHE_MODE':'candidate'}),('unindexed',{'LEAN_CACHE_INDEXED':'0'}),('explicit-sparse',{'LEAN_CACHE_SPARSE_PLAN':str(tmp/'plan')})]
   for case,opts in fallback:run(case+'-fallback',127,'lean-cache-publish.sh',opts)
   sparse=host/'.lake/lean-release-sparse-plan.json';assert not sparse.exists() and not sparse.is_symlink();sparse.symlink_to(tmp/'dangling')
   try:run('dangling-sparse-fallback',127,'lean-cache-publish.sh')
   finally:sparse.unlink()
   move(tmp/'old-driver',body)
 git('switch','--quiet','--detach',revs['nopin'])
 move(host/'tools',tmp/'old-tools');move(host/'build/tools-releases',tmp/'old-archives')
 check_products(run('independent-only',0,'compile_ready'),expected)
 assert not (host/'Meta/tools-release.json').exists()
 lock_dir=host/'build/tools-releases';assert {p.name for p in lock_dir.iterdir()}=={'install.lock'} and (lock_dir/'install.lock').is_file()
 git('switch','--quiet','--detach',revs['rollback_noaggregate']);move(host/'tools',tmp/'independent-tools')
 run('rollback-without-tools',127,'lean-cache-publish.sh')
assert git('rev-parse','HEAD')==orig and not git('status','--porcelain')
save('results.json',rows)
