"""Replay the two public checkpoint modes on isolated real linked worktrees."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

import platform
import shutil
import tomllib

project = Path.cwd()
profile_base='Meta/worktree-publish/legacy'
supported={('Linux','x86_64'):'linux-x64',('Darwin','arm64'):'macos-arm64'}

def digest(file):
    with file.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()
paths = ['Makefile', '.gitignore', '.chrono-harness/worktree.json', 'Meta/worktree-pending/mise.toml',
         'Meta/tools-release.json', '.github/scripts/install-tools.py', '.config/mise/conf.d/chrono-worktree.toml',
         '.config/mise/conf.d/reg-workspace.toml', '.config/mise/conf.d/distribution.toml', '.config/mise/conf.d/chrono-pr.toml',
         'Reg/lakefile.toml', 'Reg/lake-manifest.json', 'lean-toolchain', 'lake-manifest.json']

def measure(mode, selection, archive):
    base=selection['base' if mode=='historical' else mode]
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP')) as scratch:
        tmp=Path(scratch).resolve()
        main, task = tmp / 'main', tmp / 'task worktree'
        main.mkdir()
        bin_dir = tmp / 'bin'
        bin_dir.mkdir()
        (bin_dir / 'python3').symlink_to(sys.executable)
        env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ['PATH'], MISE_TRUSTED_CONFIG_PATHS=str(tmp),
                   MISE_CEILING_PATHS=str(tmp), WORKTREE_AGENT_ID='codex:publisher-fixture')
        for key in ['WORKTREE_PROTOCOL','MAKEFLAGS','MFLAGS','MAKEFILES','GIT_INDEX_FILE']:
            env.pop(key,None)
        def git(*args, cwd=main, check=True):
            cp=subprocess.run(['git', *map(str,args)], cwd=cwd, env=env, capture_output=True, text=True, check=check)
            return cp.stdout.strip()
        git('init','-qb','dev')
        git('config','user.name','Checkpoint fixture')
        git('config','user.email','fixture@invalid')
        git('config','commit.gpgsign','false')
        tracked=['Makefile','.gitignore','.chrono-harness/worktree.json',
                 'Meta/worktree-pending/legacy/mise.toml','Meta/worktree-pending/legacy/source/mise.toml',
                 profile_base+'/mise.toml',profile_base+'/source/mise.toml']
        for name in paths if mode=='historical' else tracked:
            target=main/name
            target.parent.mkdir(exist_ok=True,parents=True)
            target.write_bytes(subprocess.check_output(['git','show',base+':'+name],cwd=project))
        for name in ('tracked','deleted','conflict'):
            (main/name).write_text('original\n')
        git('add','.')
        git('commit','-qm','Initial content')
        git('worktree','add','-qb','task/fixture',task,'HEAD')
        install={}
        if mode=='historical':
            cache=task/'build/tools-releases'
            cache.mkdir(parents=True)
            shutil.copyfile(archive,cache/(selection['aggregate']['sha256']+'.tar.gz'))
        else:
            coordinate=supported.get((platform.system(),platform.machine()))
            tool='http:chrono-worktree' if coordinate else 'cargo:chrono-harness/chrono-harness-worktree'
            directory=task/(profile_base if coordinate else profile_base+'/source')
            cmd=['mise','-C',str(directory)]
            subprocess.run([*cmd,'install',tool],cwd=task,env=env,check=True)
            exe=Path(subprocess.check_output([*cmd,'which','chrono-worktree','--tool',tool],cwd=task,env=env,text=True).strip())
            config=tomllib.loads((directory/'mise.toml').read_text())['tools'][tool]
            install=dict(version=config['version'],sha256=digest(exe))
            if coordinate:
                assert config['platforms'][coordinate]['checksum']=='sha256:'+install['sha256']
            else:
                metadata=tomllib.loads((exe.parent.parent/'.crates.toml').read_text())['v1']
                package,=[key for key,value in metadata.items() if key.startswith('chrono-worktree ') and 'chrono-worktree' in value]
                assert ('#'+config['version'].removeprefix('rev:')+')') in package
                install['package']=package
        remote=tmp/'remote.git'
        git('init','--bare','-q',str(remote))
        git('remote','add','origin',str(remote),cwd=task)
        ref='refs/heads/task/fixture'
        observations={}
        def tip(name=ref):
            return git('rev-parse','--verify',name,cwd=remote,check=False)
        def publish(label, branch='task/fixture', rev='HEAD', ok=True, relation=None):
            before=tip()
            local=git('rev-parse','HEAD',cwd=task)
            cmd=['make','--no-print-directory','worktree-publish','HEAD='+branch,'COMMIT='+rev]
            cmd.append('WORKTREE_PROTOCOL=legacy')
            cp=subprocess.run(cmd,cwd=task,env=env,capture_output=True,text=True,timeout=150)
            assert cp.returncode==(0 if ok else 2),(label,mode,cp.returncode,cp.stderr[-900:],cp.stdout[-300:])
            out=[json.loads(line) for line in cp.stdout.splitlines() if line.startswith('{')]
            if mode=='historical':
                installer={'installed','path','program','sha256','size','version'}
                out=[item for item in out if not (set(item)==installer and item['program']=='chrono-pr' and len(item['sha256'])==64)]
            row=out[-1] if out else {}
            after=tip()
            assert git('rev-parse','HEAD',cwd=task)==local
            if ok:
                assert len(row)==8 and set(row)=={'event','status','remote','endpoint','branch','required_commit','observed_tip','relation'},row.keys()
                assert row['event']=='worktree_publication' and row['status']=='confirmed'
                assert row['required_commit']==git('rev-parse',rev+'^{commit}',cwd=task) and row['observed_tip']==after and row['relation']==relation
                assert row['branch']==branch and row['remote']=='origin' and row['endpoint']==str(remote)
            else:
                assert before==after
                if mode!='rollback':
                    assert not out and 'WORKTREE_RETAINED ' in cp.stderr
                    if label=='outside':assert 'WORKTREE_RETAINED publication_commit_outside_branch' in cp.stderr
                    if label=='wrong-branch':assert 'WORKTREE_RETAINED publication_branch_mismatch' in cp.stderr
            assert 'WORKTREE_AGENT_PENDING' in cp.stderr
            observations[label]=dict(exit=cp.returncode,keys=sorted(row),relation=row.get('relation'),status=row.get('status'),advanced=before!=after,
                reason=next((line.replace(str(tmp),'$FIXTURE')[:550] for line in cp.stderr.splitlines() if line.startswith('WORKTREE_RETAINED')),row.get('error','')[:550]))
        first=git('rev-parse','HEAD',cwd=task)
        if mode=='rollback':
            publish('withdrawn',ok=False)
            assert not tip()
            return dict(cases=observations,install=install)
        publish('first',relation='equal')
        publish('same',relation='equal')
        (task/'tracked').write_text('second\n')
        git('commit','-qam','Second',cwd=task)
        publish('fast-forward',relation='equal')
        publish('retained-ancestor',rev=first,relation='ancestor')
        publish('wrong-branch',branch='wrong',ok=False)
        (main/'tracked').write_text('independent history\n')
        git('commit','-qam','Outside',cwd=main)
        outside=git('rev-parse','HEAD',cwd=main)
        publish('outside',rev=outside,ok=False)
        # Arrange a divergent ref only inside the disposable bare remote.
        git('push',str(remote),'HEAD:refs/heads/divergent',cwd=main)
        git('update-ref',ref,outside,tip(),cwd=remote)
        publish('divergent',ok=False)
        if mode!='historical':
            assert not (task/'tools').exists() and not (task/'build/tools-releases').exists()
        return dict(cases=observations,install=install)
if __name__=='__main__':
    selected,archive,output=map(Path,sys.argv[1:])
    selection=json.loads(selected.read_bytes())
    assert digest(archive)==selection['aggregate']['sha256']
    result=dict(system=platform.system(),arch=platform.machine(),refs={},observations={})
    for mode in ('historical','head','rollback','restored'):
        result['refs'][mode]=selection['base' if mode=='historical' else mode]
        result['observations'][mode]=measure(mode,selection,archive)
        output.write_text(json.dumps(result,indent=2)+'\n')
