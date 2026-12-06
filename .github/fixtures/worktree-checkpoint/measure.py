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
profile_base='Meta/worktree-checkpoint/legacy'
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
                   MISE_CEILING_PATHS=str(tmp), WORKTREE_AGENT_ID='codex:checkpoint-fixture')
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
        message=tmp/'snapshot message'
        message.write_text('Fixture checkpoint\n\nWith a body.\n')
        observations={}
        def make(case, *args, success):
            prev=git('rev-parse','HEAD',cwd=task)
            unmerged=git('ls-files','-u',cwd=task)
            cp=subprocess.run(['make','--no-print-directory','worktree-checkpoint','WORKTREE_PROTOCOL=legacy',*map(str,args)],cwd=task,env=env,capture_output=True,text=True,timeout=150)
            assert cp.returncode==(0 if success else 2),(case,mode,cp.returncode,cp.stderr[-1300:])
            out=[json.loads(line) for line in cp.stdout.splitlines() if line.startswith('{')]
            if mode=='historical':
                installer={'installed','path','program','sha256','size','version'}
                out=[item for item in out if not (set(item)==installer and item['program']=='chrono-pr' and len(item['sha256'])==64)]
            row=out[-1] if out else {}
            after=git('rev-parse','HEAD',cwd=task)
            observations[case]=dict(exit=cp.returncode, reported={k:row[k] for k in ('status','checkpoint','branch','commit','parent','event','error') if k in row},
                receipt_keys=sorted(row),advanced=after!=prev,pending_advisory='WORKTREE_AGENT_PENDING' in cp.stderr,
                diagnostics=[line.replace(str(tmp),'$FIXTURE')[:360] for line in cp.stderr.splitlines() if 'WORKTREE_RETAINED ' in line or line.startswith('WORKTREE_AGENT_')][:6])
            value=observations[case]
            if success:
                assert set(row)=={'event','branch','parent','commit','status'},(mode,case,sorted(row))
                assert row=={'event':'worktree_checkpoint','branch':'refs/heads/task/fixture',
                             'parent':prev,'commit':after,'status':'committed' if after!=prev else 'unchanged'}
            else:
                assert not out or mode=='rollback',(mode,case,out[-1].get('status'))
                if mode!='rollback':
                    assert 'WORKTREE_RETAINED ' in cp.stderr
                    if case=='unmerged':assert 'WORKTREE_RETAINED unmerged_index' in cp.stderr
                    if case=='detached':assert 'WORKTREE_RETAINED checkpoint_current_branch_required' in cp.stderr
                    if case=='missing-message':assert str(tmp/'absent') in cp.stderr
            assert value['pending_advisory'],(case,mode,cp.stderr[-1000:])
            if not success:
                assert after==prev and git('ls-files','-u',cwd=task)==unmerged
            return prev,after
        (task/'tracked').write_text('modified\n')
        (task/'deleted').unlink()
        (task/'new source').write_text('new\n')
        if mode!='historical':
            assert not (task/'Meta/tools-release.json').exists()
            before=git('rev-parse','HEAD',cwd=task)
            dry=subprocess.run(['make','-n','worktree-checkpoint','WORKTREE_PROTOCOL=legacy','MESSAGE='+str(message)],
                               cwd=task,env=env,capture_output=True,text=True,check=True)
            assert '--summary' in dry.stdout and 'install-tools' not in dry.stdout
            assert git('rev-parse','HEAD',cwd=task)==before and (task/'new source').is_file()
        if mode=='rollback':
            make('withdrawn','MESSAGE='+str(message),success=False)
            assert (task/'new source').read_text()=='new\n'
            return dict(cases=observations,install=install)
        prev,after=make('changed','MESSAGE='+str(message),success=True)
        assert prev!=after and git('log','-1','--format=%B',cwd=task)==message.read_text().strip()
        assert git('diff-tree','--no-commit-id','--name-only','-r','HEAD',cwd=task).splitlines()==['deleted','new source','tracked']
        prev,after=make('unchanged','MESSAGE='+str(message),success=True)
        assert prev==after
        make('missing-message','MESSAGE='+str(tmp/'absent'),success=False)
        git('switch','--detach','-q','HEAD',cwd=task)
        make('detached',success=False)
        git('switch','-q','task/fixture',cwd=task)
        git('switch','-qc','collision',cwd=main)
        (main/'conflict').write_text('from other\n')
        git('commit','-qam','Other',cwd=main)
        (task/'conflict').write_text('from task\n')
        git('commit','-qam','Task',cwd=task)
        git('merge','collision',cwd=task,check=False)
        assert git('ls-files','-u',cwd=task)
        before=(task/'conflict').read_bytes()
        make('unmerged',success=False)
        assert (task/'conflict').read_bytes()==before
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
