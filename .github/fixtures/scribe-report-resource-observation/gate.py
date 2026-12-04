from pathlib import Path
import json,os,shutil,subprocess,sys
fixture,w,out=map(lambda s:Path(s).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True)
candidate=json.loads((fixture/'host-candidate.json').read_bytes())
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs'
lock='Meta/tools-release.json'
env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_CEILING_PATHS=str(w.parent),MISE_ACTIVATE_AGGRESSIVE='1',MSBUILDDISABLENODEREUSE='1',DOTNET_CLI_USE_MSBUILD_SERVER='0',SCRIBE_DOTNET=str(Path(shutil.which('dotnet')).resolve()))
if sys.platform=='darwin':
 env['PATH']='/opt/homebrew/bin:'+env['PATH']
 env['UseSharedCompilation']='false'
def git(*args):return subprocess.check_output(['git',*args],cwd=w,text=True).strip()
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
    old_error=('lean-report-inputs.json: required registration has no files after exclusions: '+candidate['first']).encode()
    if mode=='candidate':
     assert old_error not in res.stderr,(key,res.stderr[-1600:])
     if candidate['after']:
      wanted='lean-report-inputs.json: required registration has no files after exclusions: '+candidate['after']
      assert selected['raw_exit']==2 and wanted.encode() in res.stderr,(key,entries,res.stderr[-1900:])
      diagnostic=wanted
     elif selected['raw_exit']==0:
      diagnostic='lean-plan passed'
     else:
      # Record a genuinely new native diagnostic after the last registered scripts.
      reasons=[s for s in res.stderr.decode(errors='replace').splitlines() if 'required registration has no files after exclusions:' in s
              or 'absent input:' in s or 'has no files:' in s]
      assert selected['raw_exit']==2 and reasons,(key,entries,res.stderr[-2300:]);diagnostic=reasons[0]
    else:
     assert selected['raw_exit']==2 and old_error in res.stderr,(key,entries,res.stderr[-1400:]);diagnostic=old_error.decode()
    rows.append(dict(case=key,exit=res.returncode,lean_plan=selected,diagnostic=diagnostic))
   assert all(not (w/x).exists() for x in ['tools',lock,'build/tools-releases'])
   print(rows[-1],flush=True)
finally:
 git('checkout','--quiet','--detach',initial)
 for a,b in reversed(moved):b.rename(a)
 assert not git('status','--porcelain'),git('status','--porcelain')
(out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
