from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tarfile,tempfile
fixture,w,out=map(lambda s:Path(s).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True)
candidate=json.loads((fixture/'host-candidate.json').read_bytes())
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs'
lock='Meta/tools-release.json'
env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_CEILING_PATHS=str(w.parent),MISE_ACTIVATE_AGGRESSIVE='1',MSBUILDDISABLENODEREUSE='1',DOTNET_CLI_USE_MSBUILD_SERVER='0',SCRIBE_DOTNET=str(Path(shutil.which('dotnet')).resolve()))
if sys.platform=='darwin':
 env['PATH']='/opt/homebrew/bin:'+env['PATH']
 env['UseSharedCompilation']='false'
def git(*args):return subprocess.check_output(['git',*args],cwd=w,text=True).strip()
def inspect_workspace(case):
 # Some native downstream executors create an ignored Lake workspace. Check
 # its actual contents against the pinned aggregate before classifying it.
 former=w/'tools';cached=w/'build/tools-releases'
 if not any(os.path.lexists(path) for path in (former,cached,w/lock)): return
 assert not os.path.lexists(w/lock), (case,lock)
 leaves=lambda top: sorted(q for q in top.rglob('*') if q.is_symlink() or not q.is_dir())
 files=leaves(former);archives=leaves(cached)
 paths=[str(q.relative_to(w)) for q in files]
 fact=dict(case=case,tools=former.exists(),archives=[str(q.relative_to(w)) for q in archives],
           files=paths,directories=[str(q.relative_to(w)) for q in former.rglob('*') if q.is_dir() and not q.is_symlink()])
 proof=out/(case+'-workspace.json')
 proof.write_text(json.dumps(fact,indent=2)+'\n')
 print('Retired workspace after',case,'file count',len(files),'first paths',paths[:30],flush=True)
 assert not archives and not former.is_symlink() and not cached.is_symlink(), fact
 assert not (former/'.release-sha256').exists() and not any(q.is_symlink() for q in files),paths[:30]
 if files:
  pin=json.loads(git('show',candidate['base']+':'+lock))
  with tempfile.TemporaryDirectory(prefix='scribe-original-member-inventory-') as scratch:
   archive=Path(scratch)/'trureturing-tools.tar.gz'
   subprocess.run(['gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','-p',archive.name,'-D',scratch],check=True)
   assert hashlib.sha256(archive.read_bytes()).hexdigest()==pin['sha256']
   with tarfile.open(archive) as bundle: historical={item.name for item in bundle if not item.isdir()}
  overlap=sorted(historical.intersection(paths))
  unclassified=[s for s in paths if '/.lake/' not in s]
  fact.update(archive_sha256=pin['sha256'],historical_members=len(historical),historical_overlap=overlap,other_outputs=unclassified)
  proof.write_text(json.dumps(fact,indent=2)+'\n')
  assert not overlap and not unclassified,(case,overlap[:15],unclassified[:15])
 for q in (former,cached):
  if q.exists():q.rename(out.parent/('generated-'+case+'-'+q.name))
initial=git('rev-parse','HEAD');assert initial==candidate['head'] and not git('status','--porcelain')
moved=[];rows=[];old=None
try:
 for path in [w/'tools',w/'build/tools-releases']:
  if path.exists():
   parked=out/('prior-'+path.name);assert not parked.exists();path.rename(parked);moved.append((path,parked))
 for mode,rev in [('old',candidate['base']),('candidate',initial),('rollback',candidate['base'])]:
  git('checkout','--quiet','--detach',rev)
  git('rm','--',lock);git('commit','-qm','Run the selected Blueprint gate on a clean host without the aggregate')
  before=git('rev-parse','HEAD');f=w/blue
  f.write_bytes(f.read_bytes()+b'\n');git('add','--',blue);git('commit','-qm','Select the real Fourier Blueprint gate input')
  for target in ['gate-plan','gate']:
   res=subprocess.run(['make',target,'BASE='+before,'PURPOSE=pull-request'],cwd=w,env=env,capture_output=True)
   key=mode+'-'+target
   (out/(key+'.stdout')).write_bytes(res.stdout);(out/(key+'.stderr')).write_bytes(res.stderr)
   entries=[json.loads(line.removeprefix(b'CI_CHECK ')) for line in res.stdout.splitlines() if line.startswith(b'CI_CHECK ')]
   cmds=[json.loads(line.removeprefix(b'CI_COMMAND '))['check'] for line in res.stdout.splitlines() if line.startswith(b'CI_COMMAND ')]
   if target=='gate-plan':
    scope,=[json.loads(line.removeprefix(b'CI_LOCAL ')) for line in res.stdout.splitlines() if line.startswith(b'CI_LOCAL ')]
    assert res.returncode==0 and scope['hits']['current'] and scope['report'],(key,res.stderr[-500:])
    rows.append(dict(case=key,exit=0,current=scope['hits']['current'],report=scope['report']))
   else:
    selected=next((z for z in entries if z['check']=='lean-plan'),None)
    assert selected and 'lean-plan' in cmds,(key,entries,cmds,res.stderr[-800:])
    old_error=('registered engineering project is absent: tools/StrataLint.Cli/StrataLint.Cli.csproj').encode()
    if mode=='candidate':
     assert old_error not in res.stderr,(key,res.stderr[-1600:])
     if selected['raw_exit']==0:
      other=[e['check'] for e in entries if e['status']=='failure' and e['check']!='lean-plan']
      diagnostic='lean-plan passed; '+('other failed checks: '+', '.join(other) if other else 'all reported checks passed')
     else:
      errors=[s for s in res.stderr.decode(errors='replace').splitlines() if any(x in s for x in
              ('required registration has no files after exclusions:', 'registered engineering project is absent:', 'references absent input:', 'unregistered engineering project:', 'registered Compile input is absent:', 'missing ', 'cannot read the installed'))]
      assert selected['raw_exit']==2 and errors,(key,entries,res.stderr[-2300:]);diagnostic=errors[0]
    else:
     assert selected['raw_exit']==2 and old_error in res.stderr,(key,entries,res.stderr[-1400:]);diagnostic=old_error.decode()
    rows.append(dict(case=key,exit=res.returncode,lean_plan=selected,diagnostic=diagnostic))
   inspect_workspace(key)
   print(rows[-1],flush=True)
finally:
 git('checkout','--quiet','--detach',initial)
 for a,b in reversed(moved):b.rename(a)
 assert not git('status','--porcelain'),git('status','--porcelain')
(out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
