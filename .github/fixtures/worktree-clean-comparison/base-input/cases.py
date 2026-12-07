"""Measure the legacy BASE option and a missing physical registration on disposable trees."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

original = runpy.run_path(str(Path(__file__).resolve().parents[1]/'probe.py'))
FILES, git = original['FILES'], original['git']

def invoke(host, args):
    runner = dict(os.environ, PATH=str(host.parent/'bin')+os.pathsep+os.environ['PATH'], MISE_TRUSTED_CONFIG_PATHS=str(host.parent),
                  MISE_CEILING_PATHS=str(host.parent), WORKTREE_AGENT_ID='codex:explicit-sweep')
    for key in ('BASE','NAMES','FORCE','WORKTREE_CLEANUP','MAKEFLAGS','MFLAGS'):
        runner.pop(key,None)
    command=['make','--no-print-directory','worktree-clean',*args]
    child=subprocess.run(command,cwd=host,env=runner,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=1200)
    normalize=lambda s:s.decode(errors='replace').replace(str(host.parent),'$FIXTURE')
    lines=normalize(child.stdout).splitlines()
    items=[json.loads(line) for line in lines if line.startswith('{')]
    return dict(argv=command,exit=child.returncode,items=items,stderr=normalize(child.stderr)[-2600:])

def run(source, rev, historical):
    mode='historical' if historical else 'component'
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP')) as tmp:
        root=Path(tmp).resolve()
        host=root/'main'
        host.mkdir()
        (root/'bin').mkdir()
        (root/'bin/python3').symlink_to(sys.executable)
        for file in git(source,'ls-tree','-r','--name-only',rev,'--',*FILES).decode().splitlines():
            if file=='Meta/tools-release.json' and not historical:
                continue
            path=host/file
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(git(source,'show',rev+':'+file))
        git(host,'init','-qb','dev')
        for k,v in [('core.hooksPath','/dev/null'),('user.name','Fixture'),('user.email','fixture@example.org')]:
            git(host,'config',k,v)
        git(host,'add','-f','.')
        git(host,'commit','-qm','Current host configuration')
        head=git(host,'rev-parse','HEAD').decode().strip()
        tree=git(host,'rev-parse','HEAD^{tree}').decode().strip()
        old=git(host,'commit-tree',tree,'-p',head,'-m','Expired fixture',
                env=os.environ|dict(GIT_AUTHOR_DATE='2001-01-01T00:00:00Z',GIT_COMMITTER_DATE='2001-01-01T00:00:00Z')).decode().strip()
        origin='refs/remotes/origin/dev'
        result={}
        for case,reference,has_origin in [('invalid-label','refs/heads/no-such-fixture',True),('no-origin','HEAD',False),('interrupted','HEAD',True)]:
            if has_origin:
                git(host,'update-ref',origin,head)
            else:
                git(host,'update-ref','-d',origin)
            path=root/case
            name='lane/governance/'+case
            git(host,'worktree','add','-qb',name,path,old)
            if case=='interrupted':
                path.rename(root/'displaced-fixture')
            refs=git(host,'for-each-ref','--format=%(refname) %(objectname)')
            before=git(host,'worktree','list','--porcelain')
            registered=('worktree '+str(path)+'\n').encode()
            assert registered in before and before.count(b'worktree ')==2
            args=['BASE='+reference]
            if historical:
                args.append('WORKTREE_CLEANUP=legacy')
            row=invoke(host,args)
            after=git(host,'worktree','list','--porcelain')
            row.update(registered=registered in after,directory=path.is_dir(),
                       refs_preserved=refs==git(host,'for-each-ref','--format=%(refname) %(objectname)'))
            assert row['refs_preserved'] and git(host,'rev-parse','--git-common-dir').strip()==b'.git'
            if row['registered'] and path.is_dir():
                git(host,'worktree','remove','--',str(path))
            if case!='interrupted':
                assert git(host,'worktree','list','--porcelain').count(b'worktree ')==1
            result[case]=row
    return dict(mode=mode,base=rev,cases=result)

if __name__=='__main__':
    source,rev,destination=sys.argv[1:]
    out=Path(destination)
    out.mkdir(parents=True,exist_ok=True)
    for mode in [False,True]:
        row=run(Path(source),rev,mode)
        (out/(row['mode']+'.json')).write_text(json.dumps(row,indent=2)+'\n')
        print(row['mode'],[(k,v['exit'],v['registered']) for k,v in row['cases'].items()],flush=True)
