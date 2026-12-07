"""Compare the existing public age-based worktree cleanup on isolated, registered worktrees."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

FILES = ['Makefile','global.json','.gitignore','.editorconfig','.chrono-harness/config.json','.chrono-harness/worktree.json',
         '.chrono-harness/worktree-maintenance.json','.github/scripts/install-tools.py','.config/mise/conf.d/chrono-worktree.toml',
         '.config/mise/conf.d/reg-interface.toml','.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/distribution.toml',
         '.config/mise/conf.d/chrono-pr.toml','Meta/worktree-pending/mise.toml','Meta/tools-release.json','Directory.Build.props',
         'Directory.Packages.props','lean-toolchain','lake-manifest.json','Reg/lake-manifest.json','Reg/lakefile.toml']

def git(repo,*args,env=None):
    return subprocess.check_output(['git','-C',repo,*args],env=env)

def snapshot(host,root):
    registry=git(host,'worktree','list','--porcelain').decode().replace(str(root),'$FIXTURE')
    refs=git(host,'for-each-ref','--format=%(refname) %(objectname)').decode().splitlines()
    dirty=root/'stale-dirty'/'local-work'
    return dict(registry=registry,refs=refs,dirty=dirty.read_text() if dirty.is_file() else None)

def exercise(source,rev,out,mode):
    keys=git(source,'ls-tree','-r','--name-only',rev,'--',*FILES).decode().splitlines()
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP')) as folder:
        root=Path(folder).resolve();host=root/'main';host.mkdir()
        for name in keys:
            if name=='Meta/tools-release.json' and mode!='historical':continue
            dst=host/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(git(source,'show',rev+':'+name))
        git(host,'init','-qb','dev');git(host,'config','core.hooksPath','/dev/null')
        git(host,'config','user.name','Fixture');git(host,'config','user.email','fixture@example.org')
        git(host,'add','-f','.')
        old_env=os.environ|dict(GIT_AUTHOR_DATE='2001-01-01T00:00:00Z',GIT_COMMITTER_DATE='2001-01-01T00:00:00Z')
        git(host,'commit','-qm','Old source',env=old_env);old=git(host,'rev-parse','HEAD').decode().strip()
        git(host,'commit','--allow-empty','-qm','Current source');new=git(host,'rev-parse','HEAD').decode().strip()
        git(host,'update-ref','refs/remotes/origin/dev',new)
        for name in ('stale-clean','stale-dirty','stale-locked','recent-clean'):
            git(host,'worktree','add','-qb','lane/governance/'+name,root/name,new if name=='recent-clean' else old)
        (root/'stale-dirty/local-work').write_text('Uncommitted fixture data\n')
        git(host,'worktree','lock','--reason','active fixture writer',root/'stale-locked')
        env={k:v for k,v in os.environ.items() if k not in ('NAMES','FORCE','BASE','WORKTREE_CLEANUP','WORKTREE_PROTOCOL','MAKEFLAGS','MFLAGS')}
        env.update(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root),WORKTREE_AGENT_ID='codex:explicit-sweep',
                   DOTNET_NOLOGO='1',DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1',UseSharedCompilation='false')
        shim=root/'bin';shim.mkdir();(shim/'python3').symlink_to(sys.executable)
        env['PATH']=str(shim)+os.pathsep+env['PATH']
        archive=os.environ.get('SWEEP_ARCHIVE')
        if mode=='historical' and archive:
            pin=json.loads((host/'Meta/tools-release.json').read_bytes())
            import hashlib
            with open(archive,'rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==pin['sha256']
            cache=host/'build/tools-releases';cache.mkdir(parents=True)
            os.link(archive,cache/(pin['sha256']+'.tar.gz'))
        args=['make','--no-print-directory','worktree-clean']
        if mode!='ordinary':args.append('WORKTREE_CLEANUP=legacy')
        before=snapshot(host,root)
        assert before['registry'].count('worktree ')==5 and str(host).startswith(str(root)+'/')
        p=subprocess.run(args,cwd=host,env=env,capture_output=True,timeout=1500)
        after=snapshot(host,root)
        callbacks=[]
        for stream,content in [('stdout',p.stdout),('stderr',p.stderr)]:
            text=content.decode(errors='replace').replace(str(root),'$FIXTURE')
            (out/(mode+'.'+stream)).write_text(text)
            for line in text.splitlines():
                if line.startswith('{'):
                    try:item=json.loads(line)
                    except ValueError:continue
                    if item.get('event') in ('clean_lanes_item','clean_lanes_summary'):callbacks.append(item)
        result=dict(base=rev,mode=mode,argv=args,exit=p.returncode,before=before,after=after,reports=callbacks,
                    installed=(host/'tools/.release-sha256').is_file(),cache=sorted(f.name for f in (host/'build/tools-releases').glob('*.tar.gz')))
        if mode=='withdrawn':
            assert p.returncode==2 and not callbacks and before==after and b'Meta/tools-release.json' in p.stderr
        else:
            assert p.returncode==0 and sum(r['event']=='clean_lanes_summary' for r in callbacks)==1,(mode,p.returncode,p.stderr[-500:],callbacks)
        (out/(mode+'.json')).write_text(json.dumps(result,indent=2)+'\n')
        print(mode,p.returncode,[(a.get('action'),a.get('reason'),a.get('path')) for a in callbacks],flush=True)
if __name__=='__main__':
    source,rev,out,*modes=sys.argv[1:]
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    for mode in modes:
        assert mode in ('historical','ordinary','withdrawn')
        exercise(Path(source).resolve(),rev,out,mode)
