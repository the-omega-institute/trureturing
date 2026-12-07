"""Exercise the checked-in named-removal command on disposable Git registrations."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import tomllib

import runpy

names = runpy.run_path(str(Path(__file__).with_name("names.py")))
git, state, trial = (names[key] for key in ("git", "state", "trial"))

def command(host,env,*args):
    return subprocess.check_output(list(map(str,args)),cwd=host,env=env,text=True).strip()

def exercise(repo,config,temp,edition,rev):
    root=temp.resolve()
    caller = config.get('caller', 'ordinary')
    assert caller in ('ordinary', 'explicit')
    host=root/'main';host.mkdir()
    for path in config['files']:
        dest=host/path
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(git(repo,'show',rev+':'+path))
    git(host,'init','-qb','dev')
    git(host,'config','user.name','Fixture')
    git(host,'config','user.email','fixture@example.org')
    git(host,'add','-f','.');git(host,'commit','-qm','Named removal caller')
    env=os.environ.copy()
    for k in ('FORCE','NAMES','WORKTREE_CLEANUP','MAKEFLAGS','MFLAGS','WORKTREE_PROTOCOL'):
        env.pop(k,None)
    env.update(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root),WORKTREE_AGENT_ID='codex:named-removal')
    pair=(platform.system(),platform.machine())
    platform_key={('Darwin','arm64'):'macos-arm64',('Linux','x86_64'):'linux-x64'}.get(pair)
    directory='Meta/worktree-remove' if platform_key else 'Meta/worktree-remove/source'
    tool='http:chrono-worktree' if platform_key else 'cargo:chrono-harness/chrono-harness-worktree'
    pin=tomllib.loads((host/directory/'mise.toml').read_text())['tools'][tool]
    subprocess.run(['mise','-C',directory,'install',tool],cwd=host,env=env,check=True)
    exe=Path(command(host,env,'mise','-C',directory,'which','chrono-worktree','--tool',tool))
    binary=hashlib.sha256(exe.read_bytes()).hexdigest()
    if platform_key:assert pin['platforms'][platform_key]['checksum']=='sha256:'+binary
    else:assert pin['version']=='rev:'+config['sources'][edition] and pin['locked']=='true'
    for name,branch in [('first/ambiguous','first'),('second/ambiguous','second'),('dirty','dirty'),('locked','locked'),('clean','clean')]:
        path=root/name;path.parent.mkdir(exist_ok=True)
        git(host,'worktree','add','-qb',branch,path,'HEAD')
    content=root/'dirty/local-work';content.write_bytes(b'Uncommitted fixture data\n')
    git(host,'worktree','lock','--reason','active fixture writer',root/'locked')
    actions={}
    for name in ('dirty','locked'):
        for force in (False,True):
            argv=['make','--no-print-directory','worktree-remove','NAMES='+name]
            if caller == 'explicit':
                argv.append('WORKTREE_CLEANUP=legacy')
            if force:argv.append('FORCE=1')
            before=state(host)
            p=subprocess.run(argv,cwd=host,env=env,capture_output=True,timeout=300)
            assert p.returncode==2 and state(host)==before and content.read_bytes()==b'Uncommitted fixture data\n'
            assert b'locked active fixture writer' in before[0]
            lines=p.stdout.decode().splitlines()
            item,=[v for line in lines if line.startswith('{') and 'outcome' in (v:=json.loads(line))]
            assert item['name']==name and item['outcome']=='retained' and item['reason'] and (root/'locked').is_dir()
            summary,=[line for line in lines if line.startswith('WORKTREE_REMOVE_RESULT')]
            assert summary=='WORKTREE_REMOVE_RESULT exit=73 removed=0 failed=0 refused=1'
            actions[name+('-force' if force else '')]=dict(argv=argv,exit=p.returncode,reason=item['reason'],summary=summary)
    for key,names in config['names']:
        actions[key]=trial(host,root,env,config['expected'][edition][key],names,caller)
    return dict(revision=rev,binary=binary,version=pin['version'],actions=actions)

def main():
    config=json.loads(Path(__file__).with_name('cases.json').read_bytes())
    repo=Path(os.environ.get('NAMED_REMOVAL_REPO',os.getcwd()))
    result={}
    for edition,field in [('released','head'),('rollback','withdrawal'),('restored','restored')]:
        with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP')) as temp:
            result[edition]=exercise(repo,config,Path(temp),edition,config[field])
    assert result['released']['binary']==result['restored']['binary']!=result['rollback']['binary']
    Path(sys.argv[1]).write_text(json.dumps(dict(platform=platform.system(),machine=platform.machine(),trials=result),indent=2)+'\n')

if __name__=='__main__':main()
