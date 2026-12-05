from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys,tarfile,tempfile,tomllib
fixture,w,out=map(lambda s:Path(s).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True)
candidate=json.loads((fixture/'host-candidate.json').read_bytes())
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs'
lock='Meta/tools-release.json'
env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_CEILING_PATHS=str(w.parent),MISE_ACTIVATE_AGGRESSIVE='1',MSBUILDDISABLENODEREUSE='1',DOTNET_CLI_USE_MSBUILD_SERVER='0',SCRIBE_DOTNET=str(Path(shutil.which('dotnet')).resolve()))
if sys.platform=='darwin':
 env['PATH']='/opt/homebrew/bin:'+env['PATH']
 env['UseSharedCompilation']='false'
def git(*args):return subprocess.check_output(['git',*args],cwd=w,text=True).strip()
def package_members():
 platform='macos-arm64' if sys.platform=='darwin' else 'linux-arm64'
 expected={}
 pins={}
 for profile in ['report-prepare-workspace','scoped-report-workspace']:
  doc=tomllib.loads((w/'Meta'/profile/'mise.toml').read_text())
  config=doc['tools']['http:trureturing-compiled-judge-runtime']['platforms'][platform]
  url=config['url']
  prefix='https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/'
  assert url.startswith(prefix),url
  tag,name=url[len(prefix):].split('/')
  with tempfile.TemporaryDirectory() as scratch:
   archive=Path(scratch)/name
   subprocess.run(['gh','release','download',tag,'-R','the-omega-institute/trureturing-harness-lean','-p',name,'-D',scratch],check=True)
   digest=hashlib.sha256(archive.read_bytes()).hexdigest()
   assert config['checksum']=='sha256:'+digest
   pins[profile]=digest
   with tarfile.open(archive) as bundle:
    for item in bundle:
     if not item.name.startswith('tools/') or item.isdir():continue
     assert item.isfile()
     value=(hashlib.sha256(bundle.extractfile(item).read()).hexdigest(),item.mode&0o111)
     assert expected.setdefault(item.name,value)==value, item.name
 return expected,pins
def inspect_workspace(case):
 former=w/'tools';cached=w/'build/tools-releases'
 if not any(os.path.lexists(path) for path in (former,cached,w/lock)):return
 assert not os.path.lexists(w/lock) and not git('ls-files','--','tools')
 assert not former.is_symlink() and not cached.is_symlink()
 if cached.exists():
  files=sorted(x.name for x in cached.iterdir())
  assert files==['install.lock'], (case,files)
  guard=cached/'install.lock'
  assert not guard.is_symlink() and guard.is_file() and guard.stat().st_size==0
 expected,pins=package_members()
 contents={}
 generated={}
 extra=re.compile(r'tools/lean-inspector(?:-reg|-interface)?/\.lake/(?:package-overrides\.json|config/[0-9]+/lakefile\.olean(?:\.trace)?)')
 for path in former.rglob('*'):
  assert not path.is_symlink(),path
  if path.is_dir():continue
  assert path.is_file(),path
  name=str(path.relative_to(w))
  digest=hashlib.sha256(path.read_bytes()).hexdigest()
  permission=path.stat().st_mode&0o111
  if name in expected:
   assert (digest,permission)==expected[name],name
   contents[name]=dict(sha256=digest,execute=permission)
  else:
   assert extra.fullmatch(name) and path.stat().st_size>0,name
   generated[name]=digest
 assert set(contents)==set(expected),(set(expected)-set(contents))
 fact=dict(case=case,packages=pins,standalone_members=contents,lake_outputs=generated,
           empty_install_lock=cached.exists(),aggregate_pin=False)
 (out/(case+'-workspace.json')).write_text(json.dumps(fact,indent=2,sort_keys=True)+'\n')
 print('Verified standalone report workspace',case,len(contents),'package members and',len(generated),'Lake outputs',flush=True)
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
   assert not any(os.path.lexists(path) for path in (w/'tools',w/lock,w/'build/tools-releases'))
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
   if target=='gate' and mode=='candidate':
    checks={e['check']:e['status'] for e in entries}
    assert checks.get('pr-lean')!='timeout', (key,checks)
    assert b'LEAN_INSPECTOR_AGGREGATE modules=' in res.stdout, res.stderr[-1400:]
   inspect_workspace(key)
   print(rows[-1],flush=True)
finally:
 git('checkout','--quiet','--detach',initial)
 for a,b in reversed(moved):b.rename(a)
 assert not git('status','--porcelain'),git('status','--porcelain')
(out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
