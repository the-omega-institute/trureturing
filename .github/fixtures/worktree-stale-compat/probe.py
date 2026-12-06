"""Run both public Make entries on disposable, linked Git worktrees with the original caller's configuration."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,tempfile,tomllib
here=Path(__file__).resolve().parent
def run(*cmd,cwd=None,env=None,check=True):
    result=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    if check and result.returncode: raise RuntimeError((cmd,result.returncode,result.stdout[-1500:],result.stderr[-2600:]))
    return result
def git(path,*args,check=True):return run('git','-C',path,*args,check=check).stdout.strip()
def write(path,data):path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
def main(fixture, previous, receipt):
    results=[]
    for release in ('selected','withdrawn','restored'):
        with tempfile.TemporaryDirectory(prefix='stale-probe-',dir=receipt.parent) as tmp:
            root=Path(tmp).resolve();src=root/'source';tree=root/'linked tree';detached=root/'detached tree'
            src.mkdir()
            for name in ['Makefile','.chrono-harness/worktree.json','.config/mise/conf.d/chrono-worktree.toml','Meta/worktree-pending/mise.toml']:
                write(src/name,(fixture/name).read_bytes())
            profile=src/'.config/mise/conf.d/chrono-worktree.toml'
            if release=='withdrawn': profile.write_bytes(previous.read_bytes())
            env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(root),'MISE_CEILING_PATHS':str(root),'MISE_OVERRIDE_CONFIG_FILENAMES':'chrono-worktree.toml','MISE_COLOR':'0','GIT_TERMINAL_PROMPT':'0'}
            # The production shell's global mise resolves its .config/mise/conf.d profiles.
            env.pop('MISE_OVERRIDE_CONFIG_FILENAMES')
            git(src,'init','-b','dev')
            git(src,'config','user.email','fixture@invalid');git(src,'config','user.name','Worktree probe')
            git(src,'add','.');git(src,'commit','-m','Commit the production host profile and Makefile')
            git(src,'worktree','add','-b','task/alias',tree);git(src,'worktree','add','--detach',detached,'HEAD')
            key='branch.task/alias.worktreeStaleHead';head=git(tree,'rev-parse','HEAD')
            (tree/'untracked example').write_bytes(b'preserve me\n')
            config=tomllib.loads(profile.read_text())['tools']['http:chrono-worktree']
            arch='macos-arm64' if sys.platform=='darwin' else 'linux-x64'
            selected=run('mise','exec','http:chrono-worktree','--','which','chrono-worktree',cwd=src,env=env).stdout.strip()
            digest=hashlib.sha256(Path(selected).read_bytes()).hexdigest()
            assert config['platforms'][arch]['checksum']=='sha256:'+digest,(selected,digest)
            print(release,config['version'],digest,flush=True)
            obs=[]
            def make(cwd,goal,*args,ok=True):
                res=run('make','--no-print-directory',goal,*args,cwd=cwd,env=env,check=False)
                assert (res.returncode==0)==ok,(goal,args,res.stdout[-1200:],res.stderr[-1900:])
                value=[json.loads(s) for s in res.stdout.splitlines() if s.startswith('{')]
                if ok:
                    assert value and value[-1]['status']=='stale' and value[-1]['event']=='worktree_stale',value
                    assert value[-1]['branch']=='task/alias' and value[-1]['head']==git(tree,'rev-parse','HEAD')
                    assert Path(value[-1]['path']).resolve()==tree and git(src,'config','--get',key)==value[-1]['head']
                obs.append(dict(goal=goal,options=[str(a).replace(str(root),'$CASE') for a in args],cwd=cwd.name,exit=res.returncode,json=value,stderr=res.stderr[-1800:]))
            if release=='withdrawn':
                # The former official stale release predates the current host policy schema.
                for goal in ('worktree-return','worktree-stale'):
                    make(tree,goal,'WORKTREE_PROTOCOL=legacy',ok=False)
                    assert 'index_observation_limit_bytes' in obs[-1]['stderr'] or 'unknown field' in obs[-1]['stderr'],obs[-1]
                    assert not git(src,'config','--get',key,check=False)
                results.append(dict(lane=release,source=profile.read_text().splitlines()[0],version=config['version'],binary_sha256=digest,observations=obs))
                continue
            for goal in ('worktree-return','worktree-stale'):
                make(tree,goal,'WORKTREE_PROTOCOL=legacy')
                git(src,'config','--unset-all',key)
                make(src,goal,'WORKTREE_PROTOCOL=legacy','WORKTREE_PATH='+str(tree))
                make(src,goal,'WORKTREE_PROTOCOL=legacy',ok=False)
                make(src,goal,'WORKTREE_PROTOCOL=legacy','WORKTREE_PATH='+str(detached),ok=False)
                assert git(src,'config','--get',key)==head and (tree/'untracked example').read_bytes()==b'preserve me\n'
                git(src,'config','--unset-all',key)
            make(tree,'worktree-stale')
            git(tree,'commit','--allow-empty','-m','Advance the marked task')
            advanced=git(tree,'rev-parse','HEAD');assert advanced!=head and git(src,'config','--get',key)==head
            make(tree,'worktree-return','WORKTREE_PROTOCOL=legacy')
            assert git(src,'config','--get',key)==advanced and (tree/'untracked example').is_file() and not (tree/'tools').exists()
            for other in ('worktree-checkpoint','worktree-finalize','worktree-publish'):
                dry=run('make','-np',other,'WORKTREE_PROTOCOL=legacy',cwd=src,env=env,check=False)
                assert any(l.startswith(other+':') and 'install-tools' in l for l in dry.stdout.splitlines())
            results.append(dict(lane=release,source=profile.read_text().splitlines()[0],version=config['version'],binary_sha256=digest,old_head=head,new_head=advanced,observations=obs))
    receipt.write_text(json.dumps(results,indent=2)+'\n')
    print('WORKTREE_STALE_ACCEPTED',[(r['lane'],r['version'],len(r['observations'])) for r in results],flush=True)
if __name__=='__main__':main(*map(lambda x:Path(x).resolve(),sys.argv[1:]))
