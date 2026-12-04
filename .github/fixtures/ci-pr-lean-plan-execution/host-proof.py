"""Exercise the actual Make and local gate entries with the released adapter and genuine tool inputs."""
from pathlib import Path
import hashlib,io,json,os,shutil,subprocess,sys,tarfile
fixture,w,out,archive=map(lambda x:Path(x).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True)
c=json.loads((fixture/'host-candidate.json').read_bytes());lock='Meta/tools-release.json';entry='tools/scripts/workflow/ci_pr_lean.py'
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs';pin='Meta/local-gate/mise.toml'
env={**os.environ,'MISE_TRUSTED_CONFIG_PATHS':str(w),'MISE_CEILING_PATHS':str(w.parent),'MISE_ACTIVATE_AGGRESSIVE':'1','DOTNET_CLI_USE_MSBUILD_SERVER':'0','MSBUILDDISABLENODEREUSE':'1','SCRIBE_DOTNET':str(Path(shutil.which('dotnet')).resolve())}
if sys.platform=='darwin':env['PATH']='/opt/homebrew/bin:'+env['PATH']
for k in ['TRURETURING_ADMISSION','CI_BASE','GITHUB_EVENT_NAME']:env.pop(k,None)
def git(*args):return subprocess.check_output(['git',*args],cwd=w,text=True).strip()
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(label,args,extra=None):
 with (out/(label+'.stdout')).open('wb') as so,(out/(label+'.stderr')).open('wb') as se:
  res=subprocess.run(args,cwd=w,env=env|(extra or {}),stdout=so,stderr=se)
 return res.returncode,(out/(label+'.stdout')).read_text(errors='replace'),(out/(label+'.stderr')).read_text(errors='replace')
original=git('rev-parse','HEAD');assert not git('status','--porcelain');parked=[];rows=[]
missing=out/'without-python.tar.gz'
with tarfile.open(archive) as a,tarfile.open(missing,'w:gz',compresslevel=4) as b:
 members=[m for m in a if m.isfile()];assert sum(m.name==entry for m in members)==1
 for m in members:
  if m.name!=entry:b.addfile(m,a.extractfile(m))
file_count=len(members);assert file_count>=1467
try:
 for path in (w/'tools',w/'build/tools-releases'):
  if path.exists():
   dest=out/('original-'+path.name);assert not dest.exists();path.rename(dest);parked.append((path,dest))
 cache=w/'build/tools-releases';cache.mkdir(parents=True,exist_ok=True)
 for f in (archive,missing):shutil.copy2(f,cache/(sha(f)+'.tar.gz'))
 for label,rev,material in [('original',c['base'],archive),('installed',c['head'],archive),('original-minus-one',c['base'],missing),('installed-minus-one',c['head'],missing),('rollback-minus-one',c['base'],missing)]:
  git('checkout','--quiet','--detach',rev);f=w/lock;orig=json.loads(f.read_bytes());assert orig['sha256']==sha(archive)
  if material==missing:
   orig['sha256']=sha(missing);f.write_text(json.dumps(orig,indent=2)+'\n');git('add','--',lock);git('commit','-qm','Exercise the historical aggregate without its single Python plan executor')
  rc,a,b=run(label+'-prepare',[sys.executable,'.github/scripts/install-tools.py','--archive',material])
  assert rc==0,(label,b[-1000:]);assert (w/entry).is_file()==(material==archive)
  rc,so,se=run(label+'-make-test',['make','test','BASE=HEAD'])
  called='CI_PR_LEAN report_targets=0 program_targets=0' in so
  absent="ci_pr_lean.py': [Errno 2]" in se
  rows.append(dict(case=label+'-make-test',exit=rc,entered=called,missing=absent))
  print(rows[-1],flush=True)
  if material==missing and rev==c['base']:assert not called and absent,(label,so[-800:],se[-1200:])
  else:assert called and not absent,(label,so[-800:],se[-1200:])
  assert (w/entry).is_file()==(material==archive)
  assert not git('status','--porcelain')
 # Keep unrelated managed binaries and prepared materials outside the clean native Fourier gate.
 for path in (w/'tools',cache):
  if path.exists():
   dest=out/('prepared-'+path.name);path.rename(dest)
 for label,rev in [('original',c['base']),('installed',c['head']),('rollback',c['base'])]:
  git('checkout','--quiet','--detach',rev);git('rm','-q','--',lock);git('commit','-qm','Exercise the local gate without aggregate bootstrap')
  before=git('rev-parse','HEAD');f=w/blue;f.write_bytes(f.read_bytes()+b'\n');git('add','--',blue);git('commit','-qm','Select the Fourier Blueprint input in the local gate')
  rc,plan,err=run(label+'-gate-plan',['make','gate-plan','BASE='+before,'PURPOSE=pull-request'])
  msg,=[json.loads(line[9:]) for line in plan.splitlines() if line.startswith('CI_LOCAL ')]
  assert rc==0 and msg['report'] and msg['hits']['current'];rows.append(dict(case=label+'-gate-plan',exit=rc,report=msg['report'],current=msg['hits']['current']))
  rc,so,se=run(label+'-gate',['make','gate','BASE='+before,'PURPOSE=pull-request'])
  checks=[json.loads(line[9:]) for line in so.splitlines() if line.startswith('CI_CHECK ')]
  argv=[json.loads(line[11:])['argv'] for line in so.splitlines() if line.startswith('CI_COMMAND ') and json.loads(line[11:])['check']=='pr-lean']
  lean=next(row for row in checks if row['check']=='lean-plan');stage=next((row for row in checks if row['check']=='pr-lean'),None)
  if c['phase']=='rehearsal':
   assert lean['raw_exit']==0 and stage and len(argv)==1,(label,checks,se[-600:])
   cmd=argv[0];is_new='read-lean-plan' in cmd;assert is_new==(label=='installed')
   assert ('CI_PR_LEAN report_targets=' in so)==is_new and (("ci_pr_lean.py': [Errno 2]" in se)==(not is_new)),(label,so[-500:],se[-700:])
  else:
   is_new=any('read-lean-plan' in v for v in argv)
  invoked=next((line for line in so.splitlines() if line.startswith('CI_PR_LEAN ')),None)
  rows.append(dict(case=label+'-gate',exit=rc,planner=lean['raw_exit'],pr_lean=stage['raw_exit'] if stage else None,installed_reader=is_new,invoked=invoked))
  print(rows[-1],flush=True)
  assert all(not (w/path).exists() for path in ('tools',lock,'build/tools-releases'))
 assert rows[0]['exit']==rows[1]['exit']
finally:
 if not git('status','--porcelain'):git('checkout','--quiet','--detach',original)
 for path,backup in reversed(parked):
  if path.exists():path.rename(out/('interrupted-'+path.name))
  backup.rename(path)
(out/'results.json').write_text(json.dumps(dict(rows=rows,members=file_count,archive=sha(archive),head=c['head']),indent=2)+'\n')
