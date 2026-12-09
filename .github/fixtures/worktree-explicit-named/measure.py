"""Exercise each installed pin through the consumer Makefile in a fresh Git repository."""
import fcntl
import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

def git(repo, *args, **kw):
    return subprocess.check_output(['git', '-C', repo, *args], **kw)

def exercise(repo, mode, revision, edition, expected_source):
    env = {k:v for k,v in os.environ.items() if k not in {'MAKEFLAGS','MFLAGS','NAMES','FORCE','BASE','WORKTREE_CLEANUP','WORKTREE_PROTOCOL'}}
    with tempfile.TemporaryDirectory(dir=env.get('RUNNER_TEMP')) as temporary:
        root = Path(temporary).resolve()
        main = root/'primary'
        main.mkdir()
        env.update(MISE_TRUSTED_CONFIG_PATHS=str(root), MISE_CEILING_PATHS=str(root), WORKTREE_AGENT_ID='codex:explicit-cleanup')
        profile = 'Meta/worktree-'+ ('remove' if mode=='named' else 'sweep') + '/legacy'
        paths = ['Makefile','.gitignore','.chrono-harness/worktree.json','.chrono-harness/worktree-maintenance.json',
                 '.config/mise/conf.d/chrono-worktree.toml','Meta/worktree-pending',profile]
        for rawname in git(repo,'ls-tree','--name-only','-r','-z',revision,'--',*paths).split(b'\0'):
            if not rawname:continue
            name = os.fsdecode(rawname)
            target = main/name
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(git(repo,'show',revision+':'+name))
        assert not (main/'Meta/tools-release.json').exists()
        git(main,'init','-qb','dev')
        for key,value in [('core.hooksPath','/dev/null'),('user.name','Fixture'),('user.email','fixture@example.org')]:
            git(main,'config',key,value)
        git(main,'add','-f','.')
        old_date='2001-01-01T00:00:00Z'
        git(main,'commit','-qm','Old checkout',env=env|dict(GIT_AUTHOR_DATE=old_date,GIT_COMMITTER_DATE=old_date))
        old=git(main,'rev-parse','HEAD').decode().strip()
        git(main,'commit','--allow-empty','-qm','Current checkout')
        anchor='refs/remotes/origin/dev'
        key={('Darwin','arm64'):'macos-arm64',('Linux','x86_64'):'linux-x64'}.get((platform.system(),platform.machine()))
        pin_dir=main/profile if key else main/profile/'source'
        tool='http:chrono-worktree' if key else 'cargo:chrono-harness/chrono-harness-worktree'
        prefix=['mise','-C',str(pin_dir)]
        subprocess.run([*prefix,'install',tool],env=env,cwd=main,check=True)
        exe=Path(subprocess.check_output([*prefix,'which','chrono-worktree','--tool',tool],env=env,cwd=main,text=True).strip())
        pin=tomllib.loads((pin_dir/'mise.toml').read_text())['tools'][tool]
        binary=hashlib.sha256(exe.read_bytes()).hexdigest()
        if key:
            assert pin['platforms'][key]['checksum']=='sha256:'+binary
        else:
            assert pin['locked']=='true' and pin['version']=='rev:'+expected_source
        config=json.loads((main/'.chrono-harness/worktree.json').read_text())
        status_dir=main/'.git'/Path(config['allocation']['maintenance_lock']).parent
        (status_dir/'requests').mkdir(parents=True)
        marker=status_dir/'requests'/'ac23bba290944b6bb5e8d5e4b1bd1807'
        marker.write_bytes(b'')
        def add(name,aged=False):
            p=root/name
            p.parent.mkdir(parents=True,exist_ok=True)
            git(main,'worktree','add','-qb','lane/governance/'+name.replace('/','-'),p,old if aged else 'HEAD')
            return p
        def refs():return git(main,'for-each-ref','--format=%(refname) %(objectname)')
        def inventory():return git(main,'worktree','list','--porcelain','-z')
        observations={}
        def run(case,caller,inputs,exit_code):
            command=['make','--no-print-directory','worktree-remove' if mode=='named' else 'worktree-clean','WORKTREE_CLEANUP=legacy',*inputs]
            child=subprocess.run(command,cwd=caller,env=env,capture_output=True,text=True,timeout=400)
            lines=child.stdout.replace(str(root),'$FIXTURE').splitlines()
            stderr=child.stderr.replace(str(root),'$FIXTURE')
            assert child.returncode==exit_code,(case,command,lines,stderr)
            assert 'WORKTREE_AGENT_PENDING' in stderr,(case,stderr)
            assert marker.is_file() and not (status_dir/'status.json').exists() and not (main/'tools/.release-sha256').exists()
            result=[json.loads(l) for l in lines if l.startswith('{')]
            summary=next((l for l in lines if l.startswith('WORKTREE_REMOVE_RESULT ')),None)
            observations[case]=dict(argv=command,exit=child.returncode,rows=result,summary=summary,pending=True)
            return result,summary
        withdrawn=edition=='withdrawn'
        if mode=='named':
            names=['clean','dirty','locked','dirty-force','locked-force','invoker','one/same','two/same']
            trees={n:add(n) for n in names}
            for n in ('dirty','dirty-force'): (trees[n]/'local').write_text('uncommitted')
            for n in ('locked','locked-force'): git(main,'worktree','lock','--reason','fixture writer',trees[n])
            original=refs()
            for name,code,count in [('',64,0),('clean missing',65,2),('same',66,1),('primary',67,1)]:
                before=inventory()
                rows,summary=run('preflight-'+name,main,['NAMES='+name],2)
                wanted=69 if withdrawn else code
                wanted_items=0 if withdrawn else count
                assert summary==f'WORKTREE_REMOVE_RESULT exit={wanted} removed=0 failed=0 refused={wanted_items}',(name,summary)
                assert before==inventory() and all(p.is_dir() for p in trees.values())
            for name in names[:6]:
                args=['NAMES='+('clean clean' if name=='clean' else name)]
                if name.endswith('-force'):args.append('FORCE=1')
                caller=trees[name] if name=='invoker' else main
                before=inventory()
                rows,summary=run(name,caller,args,2 if withdrawn else 0)
                if withdrawn:
                    assert summary=='WORKTREE_REMOVE_RESULT exit=69 removed=0 failed=0 refused=0' and before==inventory()
                else:
                    assert summary=='WORKTREE_REMOVE_RESULT exit=0 removed=1 failed=0 refused=0'
                    assert rows==[dict(name=name,path='$FIXTURE/'+name,outcome='removed',error=None)]
                assert trees[name].is_dir()==withdrawn
                assert (b'worktree '+os.fsencode(trees[name])+b'\0' in inventory())==withdrawn
                assert refs()==original
        else:
            names=['recent','clean','dirty','locked','invoker','interrupted','displaced','lease']
            trees={n:add(n,n!='recent') for n in names}
            (trees['dirty']/'local').write_text('uncommitted')
            git(main,'worktree','lock','--reason','fixture writer',trees['locked'])
            (trees['interrupted']/'.git').unlink()
            moved=trees['displaced']
            (moved/'note').write_text('index-only')
            git(moved,'add','note')
            (moved/'note').write_text('working-only')
            moved.rename(root/'relocated')
            before=inventory()
            run('missing-anchor',main,['BASE=HEAD'],2)
            assert inventory()==before
            git(main,'update-ref',anchor,'HEAD')
            run('empty-label',main,['BASE='],2)
            assert inventory()==before
            original=refs()
            lockkey=hashlib.sha256(os.fsencode(trees['lease'])).hexdigest()+'.lock'
            lockfile=main/'.git'/config['allocation']['initialization_locks']/lockkey
            lockfile.parent.mkdir(exist_ok=True,parents=True)
            with lockfile.open('wb') as lock:
                fcntl.flock(lock,fcntl.LOCK_EX)
                rows,_=run('aged',trees['invoker'],['BASE=missing-display-label'],2 if withdrawn else 0)
            if withdrawn:
                assert before==inventory()
            else:
                result={Path(i['path']).name:(i['action'],i['reason']) for i in rows[:-1]}
                assert rows[-1]==dict(event='clean_lanes_summary',status='succeeded',mode='force',scope='lanes_only',item_count=len(names),base_revision='missing-display-label')
                for n in names:
                    expect=('skipped','head_not_older_than_6h') if n=='recent' else (('skipped','initialization_in_progress') if n=='lease' else ('removed','head_older_than_6h'))
                    assert result[n]==expect and trees[n].is_dir()==(n in ['recent','lease'])
                    assert (b'worktree '+os.fsencode(trees[n])+b'\0' in inventory())==(n in ['recent','lease'])
            assert (root/'relocated'/'note').read_text()=='working-only'
            assert refs()==original
        return dict(revision=revision,binary=binary,pin=pin['version'],cases=observations)
def main():
    config=json.loads(Path(sys.argv[1]).read_text())
    repo=Path(sys.argv[2]).resolve()
    data={}
    for key in ['head','withdrawn','restored']:
        data[key]=exercise(repo,config['mode'],config[key],key,config['sources'][key])
    assert data['head']['binary']==data['restored']['binary']!=data['withdrawn']['binary']
    Path(sys.argv[3]).write_text(json.dumps(dict(platform=platform.system(),machine=platform.machine(),trials=data),indent=2)+'\n')
if __name__=='__main__':main()
