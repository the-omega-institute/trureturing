"""Run the public Make query on one Git registration across archive, independent release, rollback and restore."""
import hashlib
import json
import os
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

NATIVE = 'Meta/worktree-pending/legacy/mise.toml'
SOURCE = 'Meta/worktree-pending/legacy/source/mise.toml'
CARGO = 'cargo:chrono-harness/chrono-harness-worktree'
COMMON = ['Makefile', '.gitignore', '.chrono-harness/worktree.json', 'Meta/worktree-pending/mise.toml']
ARCHIVED = ['Meta/tools-release.json', '.github/scripts/install-tools.py', '.config/mise/conf.d/chrono-pr.toml',
            '.config/mise/conf.d/distribution.toml', '.config/mise/conf.d/reg-workspace.toml', 'Reg/lakefile.toml',
            'Reg/lake-manifest.json', 'lean-toolchain', 'lake-manifest.json']
IDS = ('WORKTREE_AGENT_ID','CODEX_THREAD_ID','CODEX_SESSION_ID','CLAUDE_CODE_SESSION_ID')
MODES = ('historical','head','rollback','restored')

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def measure(selection, archive, output):
    assert digest(archive)==selection['aggregate']['sha256']
    system, arch=platform.system(),platform.machine()
    binary=(system,arch) in {('Darwin','arm64'),('Linux','x86_64')}
    project=Path.cwd()
    def blob(rev,path):
        return subprocess.check_output(['git','show',rev+':'+path],cwd=project)
    result=dict(system=system,arch=arch,refs={},cases={},installs={})
    def save():
        output.write_text(json.dumps(result,indent=2)+'\n')
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP')) as scratch:
        tmp=Path(scratch).resolve()
        primary=tmp/'primary'; primary.mkdir()
        linked=tmp/"linked 'literal {name} {path}"
        bindir=tmp/'bin'
        bindir.mkdir()
        (bindir/'python3').symlink_to(sys.executable)
        env=dict(os.environ,PATH=str(bindir)+os.pathsep+os.environ['PATH'],
                 MISE_CEILING_PATHS=str(tmp),MISE_TRUSTED_CONFIG_PATHS=str(tmp))
        for key in (*IDS,'MAKEFLAGS','WORKTREE_PROTOCOL'):
            env.pop(key,None)
        def run(*args,cwd=primary):
            return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env,text=True).strip()
        def git(*args,cwd=primary):
            return run('git',*args,cwd=cwd)
        def fill(rev,paths):
            for name in paths:
                dest=primary/name
                dest.parent.mkdir(parents=True,exist_ok=True)
                dest.write_bytes(blob(rev,name))
        fill(selection['base'],COMMON+ARCHIVED)
        git('init','-qb','dev')
        git('add','.')
        git('-c','user.name=Fixture','-c','user.email=fixture@example.com','commit','-qm','Original public commands')
        git('worktree','add','-qb','task',linked,'HEAD')
        admin=Path(git('rev-parse','--absolute-git-dir',cwd=linked))
        state=admin/'agent-state.json'
        registration=admin.stat()
        agent='codex:fixture-a'
        record={'version':1,'registration':[registration.st_dev,registration.st_ino],'creator':agent,
                'allocation':{'agent':agent,'branch':'refs/heads/task'}}
        known={'WORKTREE_AGENT_ID':agent}
        commit=git('rev-parse','HEAD')
        stale='branch.task.worktreeStaleHead'
        cases=[
            ('absent',{},None,None),('malformed',{'WORKTREE_AGENT_ID':'bad','CODEX_THREAD_ID':'fixture-a'},None,None),
            ('missing',known,None,None),('owned',known,record,None),
            ('creator-only',{'CODEX_SESSION_ID':'fixture-a'},record|{'allocation':None},None),
            ('allocation-only',known,record|{'creator':None},None),
            ('other',{'CLAUDE_CODE_SESSION_ID':'fixture-a'},record,None),
            ('released',known,record,commit),('switched',known,record|{'allocation':{'agent':agent,'branch':'refs/heads/old'}},None),
            ('invalid',known,{'version':99},None),('detached',known,record,None)]
        command=['make','--no-print-directory','worktree-pending','WORKTREE_PROTOCOL=legacy']
        for mode in MODES:
            rev=selection['base' if mode=='historical' else mode]
            result['refs'][mode]=rev
            fill(rev, COMMON if mode=='historical' else COMMON+[NATIVE,SOURCE])
            if mode=='historical':
                cache=primary/'build/tools-releases'
                cache.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(archive,cache/(selection['aggregate']['sha256']+'.tar.gz'))
            else:
                profile = NATIVE if binary else SOURCE
                tool='http:chrono-worktree' if binary else CARGO
                config=tomllib.loads((primary/profile).read_text())['tools'][tool]
                cmd=['mise','-C',str(Path(profile).parent)]
                run(*cmd,'install',tool)
                exe=Path(run(*cmd,'which','chrono-worktree','--tool',tool))
                sha=digest(exe)
                item=dict(profile=profile,tool=tool,version=config['version'],sha256=sha)
                if binary:
                    coord='macos-arm64' if system=='Darwin' else 'linux-x64'
                    assert config['platforms'][coord]['checksum']=='sha256:'+sha
                else:
                    metadata=tomllib.loads((exe.parent.parent/'.crates.toml').read_text())['v1']
                    pkg,=[k for k,v in metadata.items() if k.startswith('chrono-worktree ') and 'chrono-worktree' in v]
                    assert config['version'].startswith('rev:') and ('#'+config['version'][4:]+')') in pkg
                    item['package']=pkg
                result['installs'][mode]=item
                assert not (primary/'Meta/tools-release.json').exists() and not (primary/'tools').exists() and not (primary/'build/tools-releases').exists()
            observations={}
            result['cases'][mode]=observations
            for name,identity,saved,marker in cases:
                if mode=='rollback' and name!='owned':
                    continue
                git('switch','-q','--detach' if name=='detached' else 'task',cwd=linked)
                git('config',stale,marker or '')
                state.unlink(missing_ok=True)
                if saved is not None:
                    state.write_text(json.dumps(saved))
                # Hold the old inode open so an atomic replacement can be distinguished from mutation.
                previous=state.open('rb') if state.exists() else None
                try:
                    proc=subprocess.run(command,cwd=primary,env=env|identity,capture_output=True,text=True,timeout=240)
                    replaced=previous is not None and state.exists() and os.fstat(previous.fileno()).st_ino!=state.stat().st_ino
                finally:
                    if previous: previous.close()
                if mode=='rollback':
                    observations[name]={'exit':proc.returncode,'stderr':proc.stderr,'record':json.loads(state.read_bytes())}
                    save()
                    assert proc.returncode==2 and 'WORKTREE_AGENT_PENDING ' not in proc.stderr and json.loads(state.read_bytes())==saved
                    assert 'argument' in proc.stderr or 'option' in proc.stderr or 'usage' in proc.stderr.lower(),proc.stderr
                    continue
                assert proc.returncode==0,(mode,name,proc.stdout[-2200:],proc.stderr[-3500:])
                data=json.loads(proc.stdout.splitlines()[-1])
                advisory=[]
                for line in proc.stderr.splitlines():
                    prefix,_,payload=line.partition(' ')
                    if prefix in ('WORKTREE_AGENT_PENDING','WORKTREE_AGENT_TREE'):
                        advisory.append([prefix,json.loads(payload)])
                    elif line.startswith('  '):
                        advisory.append(['hint',line])
                after=json.loads(state.read_bytes()) if state.exists() else None
                obs={'exit':proc.returncode,'stdout':data,'advisory':advisory,'after':after,'atomic_replacement':replaced}
                observations[name]=obs
                save()
                assert not list(admin.glob('.agent-state-*'))
                if mode!='historical':
                    assert obs==result['cases']['historical'][name],(mode,name,obs,result['cases']['historical'][name])
                assert replaced==(name in ('switched','detached')),(mode,name,obs)
                if replaced:
                    assert after==saved|{'allocation':None}
                if name in ('owned','creator-only','allocation-only'):
                    expected={'owned':['creator','allocation'],'creator-only':['creator'],'allocation-only':['allocation']}[name]
                    row,=data['pending']
                    assert row['matched_by']==expected and row['path']==str(linked)
                    hint='  maintain: cd '+shlex.quote(str(linked))+'; make worktree-checkpoint MESSAGE=FILE; release: make worktree-stale WORKTREE_PATH='+shlex.quote(str(linked))+'; remove: make worktree-remove NAMES='+shlex.quote(linked.name)
                    assert advisory[2]==['hint',hint]
                if name=='allocation-only':
                    assert not data['complete'] and advisory[3][0]=='hint' and advisory[3][1].startswith('  incomplete view:')
                if name=='released':
                    assert data['complete'] and not data['pending']
            if mode=='historical':
                shutil.rmtree(primary/'tools')
                shutil.rmtree(primary/'build/tools-releases')
                (primary/'Meta/tools-release.json').unlink()
                proc=subprocess.run(command,cwd=primary,env=env|known,capture_output=True,text=True,timeout=120)
                result['removed_archive']={'exit':proc.returncode,'stderr':proc.stderr}
                save()
                assert proc.returncode==2 and 'Meta/tools-release.json' in proc.stderr
        assert result['installs']['head']==result['installs']['restored'] and result['installs']['head']['sha256']!=result['installs']['rollback']['sha256']
        save()

if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()), Path(sys.argv[2]), Path(sys.argv[3]))
