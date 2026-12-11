from pathlib import Path
import json,os,subprocess,sys,tempfile
from observe import prepare,put,digest,case_run
from select_recovery import entry
from host_projection import PROFILE,TOOL,profile
def call(*args,cwd=None,env=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def main():
 host=Path(sys.argv[1]).resolve();assets=Path(sys.argv[2]).resolve();mode=sys.argv[3];out=Path(sys.argv[4]).resolve()
 bind=json.loads((assets/'binding.json').read_bytes())
 assert call('git','rev-parse','HEAD',cwd=host).decode().strip()==bind[mode]
 chosen=(host/PROFILE).read_bytes();assert digest(chosen)==bind['profile_sha256']
 out.mkdir(exist_ok=True,parents=True);state={}
 with tempfile.TemporaryDirectory() as td:
  temp=Path(td);repo=temp/'host';repo.mkdir();work=temp/'research';work.mkdir();fixtures=temp/'inputs';helpers=temp/'helpers'
  call('git','init','-q',repo)
  for name,expected in bind['inputs'].items():
   data=(assets/name).read_bytes();assert digest(data)==expected;put(fixtures/name,data)
  prepare(repo,helpers,seed=False)
  f=repo/PROFILE;put(f,chosen)
  env=os.environ|dict(MISE_DATA_DIR=str(temp/'mise'),MISE_STATE_DIR=str(temp/'state'),MISE_CACHE_DIR=str(temp/'cache'),
       MISE_CEILING_PATHS=str(temp),MISE_TRUSTED_CONFIG_PATHS=str(repo),MISE_QUIET='1',NO_COLOR='1',DOTNET_NOLOGO='1')
  install_env=env.copy();env['PATH']=str(helpers)+os.pathsep+env['PATH'];env['LC_ALL']='C'
  phases=['selected','rollback','restored']
  installer='.github/scripts/install-tools.py';lock='Meta/tools-release.json'
  if mode=='normal':
   assert not (host/entry).exists()
   put(repo/installer,(host/installer).read_bytes());phases.insert(0,'historical')
  else:assert not (host/entry).exists() and not (host/lock).exists()
  for phase in phases:
   if mode=='normal' and phase in ('historical','selected'):
    if phase=='historical':
     f.unlink();put(repo/lock,json.dumps(bind['historical_aggregate']))
    else:put(repo/lock,(host/lock).read_bytes())
    call(sys.executable,'-I','-B',repo/installer,'--archive-only',cwd=repo)
    assert digest((repo/entry).read_bytes())==(bind['original_operator'] if phase=='historical' else bind['aggregate']['entry_sha256'])
   if phase!='historical':
    put(f,(assets/'rollback.toml').read_bytes() if phase=='rollback' else chosen)
    call('mise','-C',f.parent,'install',TOOL,cwd=repo,env=install_env)
   if mode=='normal':
    folder=temp/phase;folder.mkdir()
    rows=case_run(repo,helpers,work,fixtures,phase,env,folder)
    if phase in ('selected','restored'):assert rows==state['historical']['cases']
    if phase=='rollback':
     for k,row in rows.items():
      if k in ('first','missing-input','missing-tree'):assert row==state['historical']['cases'][k]
      else:assert row['code']==3 and not row['launched']
   else:
    rows={}
    for n in bind['inputs']:
     inputs=fixtures/n
     args=['seat-recovery-brief',inputs,'2026-09-06T12:13:14Z','2','f'*24,'$WORKTREE']
     p=subprocess.run(['mise','-C',f.parent,'exec',TOOL,'--','trureturing-scribe',*args],env=install_env,cwd=repo,capture_output=True,timeout=40)
     if phase=='rollback':assert p.returncode==2 and not p.stdout,(n,p.stdout,p.stderr)
     else:assert p.returncode==0 and digest(p.stdout)==bind['stable'][n]
     rows[n]=dict(code=p.returncode,sha256=digest(p.stdout))
    assert not (repo/entry).exists() and not (repo/lock).exists()
   state[phase]=dict(cases=rows)
  assert f.read_bytes()==chosen
  (out/'result.json').write_text(json.dumps(dict(mode=mode,revision=bind[mode],profile_sha256=digest(chosen),results=state),indent=2)+'\n')
if __name__=='__main__':main()
