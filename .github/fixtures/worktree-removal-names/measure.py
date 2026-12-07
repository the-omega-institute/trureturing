"""Exercise the issued protective behavior on disposable dirty and Git-locked registrations."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import tomllib

def git(repo,*args,**kwargs):
    return subprocess.check_output(['git','-C',repo,*args],**kwargs)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def registered(host):
    return git(host,'worktree','list','--porcelain'),git(host,'for-each-ref','--format=%(refname) %(objectname)')

def measure(folder,config,source,caller):
    host=folder/'main'
    host.mkdir()
    for key,expected in config['files'].items():
        f=host/key
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes((source/key).read_bytes())
        assert digest(f)==expected
    git(host,'init','-qb','dev')
    git(host,'config','user.name','Fixture')
    git(host,'config','user.email','fixture@example.org')
    if caller=='explicit':
        git(host,'apply','-',input=config['patch'].encode())
        assert digest(host/'Makefile')==config['explicit_makefile_sha256']
    git(host,'add','-f','.')
    git(host,'commit','-qm','Previous worktree pin')
    profile=host/'.config/mise/conf.d/chrono-worktree.toml'
    previous=git(host,'rev-parse','HEAD').decode().strip()
    profile.write_text(config['candidate_pin'])
    git(host,'add',str(profile))
    git(host,'commit','-qm','Select issued worktree release')
    selected=git(host,'rev-parse','HEAD').decode().strip()
    assert git(host,'diff','--name-only',previous,selected).decode().splitlines()==['.config/mise/conf.d/chrono-worktree.toml']
    dirty=folder/'dirty'
    locked=folder/'locked'
    for dest in (dirty,locked):
        git(host,'worktree','add','-qb',dest.name,dest,selected)
    pending=dirty/'keep-source'
    pending.write_bytes(b'Uncommitted fixture data\n')
    git(host,'worktree','lock','--reason','active fixture writer',locked)
    env={k:v for k,v in os.environ.items() if k not in ('FORCE','NAMES','WORKTREE_CLEANUP','MAKEFLAGS','MFLAGS','WORKTREE_PROTOCOL')}
    env.update(MISE_TRUSTED_CONFIG_PATHS=str(folder),MISE_CEILING_PATHS=str(folder),WORKTREE_AGENT_ID='codex:named-removal')
    system='macos-arm64' if platform.system()=='Darwin' else 'linux-x64'
    rows=[]
    for edition,ref in [('released',selected),('rollback',previous),('restored',selected)]:
        git(host,'checkout','--quiet','--detach',ref)
        subprocess.run(['mise','install','http:chrono-worktree'],cwd=host,env=env,check=True)
        exe=Path(subprocess.check_output(['mise','which','chrono-worktree','--tool','http:chrono-worktree'],cwd=host,env=env,text=True).strip())
        declaration=tomllib.loads(profile.read_text())['tools']['http:chrono-worktree']
        sha=digest(exe)
        assert declaration['platforms'][system]['checksum']=='sha256:'+sha
        for name in ('dirty','locked'):
            for force in (False,True):
                args=['make','--no-print-directory','worktree-remove','NAMES='+name]
                if caller=='explicit':args.append('WORKTREE_CLEANUP=legacy')
                if force:args.append('FORCE=1')
                before=registered(host)
                data=pending.read_bytes()
                assert b'locked active fixture writer' in before[0] and data==b'Uncommitted fixture data\n'
                p=subprocess.run(args,cwd=host,env=env,capture_output=True,timeout=300)
                lines=p.stdout.decode().splitlines()
                summary,=[line for line in lines if line.startswith('WORKTREE_REMOVE_RESULT')]
                entries=[r for line in lines if line.startswith('{') and 'outcome' in (r:=json.loads(line))]
                item,=entries
                assert p.returncode==2 and summary=='WORKTREE_REMOVE_RESULT exit=73 removed=0 failed=0 refused=1',(args,p.returncode,lines,p.stderr)
                assert item['name']==name and item['outcome']=='retained' and item['reason']
                assert registered(host)==before and pending.read_bytes()==data and locked.is_dir()
                assert all(not (host/key).exists() for key in ('Meta/tools-release.json','tools/.release-sha256','build/tools-releases'))
                rows.append(dict(caller=caller,edition=edition,source=ref,version=declaration['version'],sha256=sha,
                                 name=name,force=force,exit=p.returncode,summary=summary,reason=item['reason'],registration_and_source_preserved=True))
    return rows

if __name__=='__main__':
    source=Path.cwd()
    config=json.loads(Path(__file__).with_name('cases.json').read_bytes())
    rows=[]
    for caller in ('ordinary','explicit'):
        with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as temp:
            rows+=measure(Path(temp).resolve(),config,source,caller)
    Path(sys.argv[1]).write_text(json.dumps(dict(platform=platform.platform(),rows=rows),indent=2)+'\n')
