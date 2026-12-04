from contextlib import contextmanager
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tarfile
fixture,host,out,archive_dir=map(lambda v:Path(v).resolve(),sys.argv[1:])
out.mkdir(exist_ok=True)
stage=json.loads((fixture/'host-candidate.json').read_bytes())
policy='lean-report-inputs.json';lock='Meta/tools-release.json'
prior='54600497c5a998de506a626581d30b0cd70681af';profile='Meta/local-gate'
env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_ACTIVATE_AGGRESSIVE='1',SCRIBE_DOTNET=str(Path(shutil.which('dotnet')).resolve()),DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1')
if sys.platform=='darwin':env['PATH']='/opt/homebrew/bin:'+env['PATH']
def exec(*args,**kw):return subprocess.run(args,cwd=host,env=env,**kw)
def git(*args):return exec('git',*args,check=True,capture_output=True,text=True).stdout.strip()
def sha(raw):return hashlib.sha256(raw).hexdigest()
assert git('rev-parse','HEAD')==stage['head'] and not git('status','--porcelain')
pins={};contents={};installed=host/'build/tools-releases';installed.mkdir(parents=True,exist_ok=True)
for key in ['previous','current']:
 pin=json.loads((fixture/(key+'.json')).read_bytes());pins[key]=pin
 archived=archive_dir/(pin['sha256']+'.tar.gz')
 if not archived.exists():
  tmp=out/(key+'-download');tmp.mkdir(exist_ok=True)
  exec('gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','-p','trureturing-tools.tar.gz','-D',tmp,check=True)
  archived=tmp/'trureturing-tools.tar.gz'
 assert sha(archived.read_bytes())==pin['sha256']
 dest=installed/(pin['sha256']+'.tar.gz')
 if not dest.exists():shutil.copyfile(archived,dest)
 assert sha(dest.read_bytes())==pin['sha256']
 with tarfile.open(archived) as t:
  contents[key]={m.name:(bool(m.mode&0o111),sha(t.extractfile(m).read())) for m in t if m.isfile()}
paths=sorted(k for k in contents['previous'].keys()|contents['current'].keys() if contents['previous'].get(k)!=contents['current'].get(k))
assert len(paths)>20 and 'tools/lean-inspector/native.py' in paths
(out/'member-changes.json').write_text(json.dumps(paths,indent=2)+'\n')
if exec('git','cat-file','-e',prior+'^{commit}',capture_output=True).returncode:git('fetch','--no-tags','--depth=1','--filter=blob:none','origin',prior)
assert git('rev-parse',prior+':'+lock)=='534fc8712e54747f08254be99b02c9cac7779ebf'
native=host/'tools/scripts/report/lean-report-selection.py'
if not native.exists():
 installed_pin=json.loads((host/lock).read_bytes())
 args=[sys.executable,'.github/scripts/install-tools.py']
 existing=archive_dir/(installed_pin['sha256']+'.tar.gz')
 if existing.exists():args+=['--archive',existing]
 exec(*args,check=True)
engine=host/'tools/StrataLint.Engine/packages.lock.json'
rows=[];old_policy=None
def run(key,args,expected,substring='',stdin=b''):
 proc=exec(*args,input=stdin,capture_output=True)
 (out/(key+'.stdout')).write_bytes(proc.stdout);(out/(key+'.stderr')).write_bytes(proc.stderr)
 assert proc.returncode==expected and substring.encode() in proc.stderr,(key,proc.returncode,proc.stderr[-1000:])
 rows.append(dict(case=key,exit=proc.returncode,diagnostic=substring,output=sha(proc.stdout)))
 print(key,proc.returncode,flush=True);return proc.stdout
def native_run(key,cmd,expected=0,msg='',path=''):
 return run(key,[sys.executable,native,cmd,'--repository',host],expected,msg,path.encode())
def plan(key,paths,rev,rc=0,msg=''):
 f=out/'changed.paths';f.write_bytes(b''.join(p.encode()+b'\0' for p in paths))
 args=[scribe,'lean-inputs','--affected','--paths-from',f]
 if rev:args+=['--base',rev]
 z=run(key,args,rc,msg)
 return json.loads(z) if not rc else None
archive=installed/(pins['previous']['sha256']+'.tar.gz');parked=out/'previous-intact.tar.gz'
assert not parked.exists()
historical=out/'materialized-historical'
historical.mkdir(exist_ok=True)
with tarfile.open(installed/(pins['current']['sha256']+'.tar.gz')) as archived:
 archived.extractall(historical,filter='data')
@contextmanager
def historical_tools():
 live=host/'tools';saved=out/'current-host-tools';original=historical/'tools'
 assert not saved.exists() and live.exists() and original.is_dir()
 live.rename(saved)
 try:
  original.rename(live)
  try:yield
  finally:live.rename(original)
 finally:saved.rename(live)
try:
 baseline=None;expected_plan=None
 for mode,commit in [('old',stage['base']),('candidate',stage['head']),('rollback',stage['base'])]:
  git('checkout','--quiet','--detach',commit)
  scribe=exec('mise','-q','-C',host/profile,'exec','http:trureturing-scribe-lean-inputs','--','/bin/sh','-c','command -v trureturing-scribe',check=True,capture_output=True,text=True).stdout.strip()
  actual=(host/lock).read_bytes()
  inclusive=native_run(mode+'-locked-paths','producer-paths')
  if baseline is None:baseline=inclusive
  else:assert baseline==inclusive
  assert lock.encode() in inclusive.splitlines()
  path=host/lock;path.unlink()
  if mode=='candidate':
   absent=native_run('candidate-unlocked-paths','producer-paths')
   assert set(inclusive.splitlines())-set(absent.splitlines())=={lock.encode()} and set(absent.splitlines())<=set(inclusive.splitlines())
   assert native_run('deleted-pin-still-selected','scribe-affected',path=lock+'\0')==b'true\n'
   assert native_run('ordinary-readme','scribe-affected',path='README.md\0')==b'false\n'
   kept=out/'untouched-engine-lock';engine.rename(kept)
   try:native_run('unrelated-required-input','producer-paths',2,'tools/StrataLint.Engine/packages.lock.json')
   finally:kept.rename(engine)
  else:native_run(mode+'-unlocked-paths','producer-paths',2,'Meta/tools-release.json: required registration has no files')
  path.write_bytes((fixture/'current.json').read_bytes())
  with historical_tools():
   by_pin=plan(mode+'-historical-archives',[lock],prior)
   by_members=plan(mode+'-computed-members',paths,prior)
   assert by_pin==by_members and len(by_pin['targets'])>=18
   if expected_plan is None:expected_plan=by_pin
   else:assert by_pin==expected_plan
   if mode=='candidate':
    plan('reject-absent-base',[lock],None,2,'requires a base commit')
    archive.rename(parked)
    try:
     plan('reject-missing-historical-archive',[lock],prior,2,pins['previous']['sha256'])
     archive.write_bytes(parked.read_bytes()+b'incorrect')
     plan('reject-corrupt-historical-archive',[lock],prior,2,'tools release digest mismatch')
    finally:
     archive.unlink(missing_ok=True);parked.rename(archive)
    assert plan('restored-historical-archive',[lock],prior)==expected_plan
  path.write_bytes(actual)
finally:
 git('restore','--source=HEAD','--staged','--worktree','--',lock,policy)
 git('checkout','--quiet','--detach',stage['head'])
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,locked=len(baseline.splitlines()),unlocked=len(absent.splitlines()),targets=len(expected_plan['targets']),members=len(paths),prior=prior,pins=pins),indent=2)+'\n')
