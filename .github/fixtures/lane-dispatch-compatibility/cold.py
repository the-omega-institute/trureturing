"""Run the historical installation and the selected attempt selector against the real runner namespace."""
import json,os,subprocess,sys,tempfile
from pathlib import Path
from compare import matrix
from observe import test_tools,install,digest
from choose import entry
from host_projection import PROFILE,TOOL
from runner_profile import component as runtime_tool
runtime_profile='Meta/research-seat-runner/mise.toml'
def call(*args,cwd=None,env=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def main():
 host=Path(sys.argv[1]).resolve();assets=Path(sys.argv[2]).resolve();mode=sys.argv[3];out=Path(sys.argv[4]).resolve()
 bind=json.loads((assets/'binding.json').read_bytes());assert call('git','rev-parse','HEAD',cwd=host).decode().strip()==bind[mode]
 config=(host/PROFILE).read_bytes();assert digest(config)==bind['profile_sha256']
 runtime=(assets/"runtime.toml").read_bytes();assert digest(runtime)==bind['runtime_sha256']
 brief=assets/'architecture.md';assert digest(brief.read_bytes())==bind['brief_sha256']
 rows={};out.mkdir(parents=True,exist_ok=True)
 with tempfile.TemporaryDirectory() as td:
  top=Path(td).resolve();repo=top/'host';repo.mkdir();work=top/'work tree';work.mkdir();tools=top/'test-tools'
  call('git','init','-q',repo)
  rt=repo/runtime_profile;install(rt,runtime)
  env=os.environ|dict(MISE_DATA_DIR=str(top/'mise'),MISE_CACHE_DIR=str(top/'cache'),MISE_STATE_DIR=str(top/'state'),MISE_CEILING_PATHS=str(top),MISE_TRUSTED_CONFIG_PATHS=str(repo),MISE_QUIET='1',NO_COLOR='1',SSHX_PLUGIN_ROOT='')
  call('mise','-C',rt.parent,'install',runtime_tool,cwd=repo,env=env)
  tree=Path(call('mise','-C',rt.parent,'where',runtime_tool,cwd=repo,env=env).decode().strip())
  runner=tree/'skills/sshx/scripts/run-codex-worker.sh';test_tools(tools,tree)
  env['PATH']=str(tools)+os.pathsep+env['PATH']
  profile=repo/PROFILE
  installer='.github/scripts/install-tools.py';lock='Meta/tools-release.json'
  phases=['selected','rollback','restored']
  if mode=='normal':
   install(repo/installer,(host/installer).read_bytes());assert not (host/entry).exists()
   phases.insert(0,'historical')
  else:assert not (host/lock).exists() and not (host/entry).exists()
  for phase in phases:
   if mode=='normal' and phase in ('historical','selected'):
    install(repo/lock,json.dumps(bind['historical_aggregate']).encode() if phase=='historical' else (assets/"selected-tools.json").read_bytes())
    call(sys.executable,'-I','-B',repo/installer,'--archive-only',cwd=repo)
    assert phase=='historical' or digest((repo/entry).read_bytes())==bind['aggregate']['entry_sha256']
   if phase!='historical':
    install(profile,(assets/'rollback.toml').read_bytes() if phase=='rollback' else config)
    call('mise','-C',profile.parent,'install',TOOL,cwd=repo,env=env)
   direct=['mise','-C',profile.parent,'exec',TOOL,'--','trureturing-seat-attempt',runner] if mode=='joint' else None
   phase_env=env
   if phase=='historical':
    plugin=top/'historical-plugins';plugin.mkdir();(plugin/'1.0.0-beta.58').symlink_to(tree,target_is_directory=True)
    phase_env=env|{'SSHX_PLUGIN_ROOT':str(plugin)}
   cases=matrix(repo,work,tools,phase,phase_env,brief,direct)
   if mode=='normal' and phase!='rollback':assert cases==bind['baseline' if phase=='historical' else 'selected'],(phase,cases)
   if mode=='joint':assert not (repo/entry).exists() and not (repo/lock).exists()
   rows[phase]=cases
  assert profile.read_bytes()==config and rt.read_bytes()==runtime
  (out/'result.json').write_text(json.dumps(dict(revision=bind[mode],profile_sha256=digest(config),runtime_sha256=digest(runtime),results=rows),indent=2)+'\n')
if __name__=='__main__':main()
