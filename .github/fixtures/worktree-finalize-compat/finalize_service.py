"""Exercise contributor finalization against an isolated local Git remote."""
import json
import os
from pathlib import Path
import subprocess
import tempfile


RECEIPT = {'event','status','branch','remote','endpoint','required_commit','observed_tip','relation'}


def exercise(invoke, out, *, historical_archive=None, withdrawn=False):
    origin=Path.cwd().resolve()
    def git(cwd,*args,check=True):
        cp=subprocess.run(['git','-C',str(cwd),*map(str,args)],text=True,capture_output=True,check=check)
        return cp.stdout.strip()
    revision=git(origin,'rev-parse','HEAD')
    tree=git(origin,'rev-parse','HEAD^{tree}')
    aggregate='Meta/tools-release.json'
    historic=historical_archive is not None
    assert (origin/aggregate).is_file()==historic
    assert not (origin/'tools').exists() and not (origin/'build/tools-releases').exists()
    objects=Path(git(origin,'rev-parse','--path-format=absolute','--git-path','objects'))
    shallow=Path(git(origin,'rev-parse','--path-format=absolute','--git-path','shallow'))
    with tempfile.TemporaryDirectory(prefix='finalize-',dir=os.environ['RUNNER_TEMP']) as temp:
        fixture=Path(temp).resolve()
        main=fixture/'main';remote=fixture/'remote.git';task=fixture/'linked worktree'
        main.mkdir();remote.mkdir()
        git(main,'init','-q','-b','source');git(remote,'init','-q','--bare')
        for metadata in (main/'.git',remote):
            (metadata/'objects/info/alternates').write_text(str(objects)+'\n')
            if shallow.is_file():(metadata/'shallow').write_bytes(shallow.read_bytes())
        git(main,'update-ref','refs/heads/source',revision)
        git(remote,'update-ref','refs/heads/source',revision)
        git(main,'config','user.name','Finalization observer')
        git(main,'config','user.email','worktree@invalid')
        git(main,'config','commit.gpgsign','false')
        git(main,'remote','add','origin',remote)
        branch='task/finalize'
        ref='refs/heads/'+branch
        git(main,'worktree','add','--no-checkout','-b',branch,task,revision)
        names=['Makefile','.gitignore','.chrono-harness/worktree.json','Meta/worktree-pending/legacy/mise.toml','Meta/worktree-pending/legacy/source/mise.toml',
               'Meta/worktree-finalize/legacy/mise.toml','Meta/worktree-finalize/legacy/source/mise.toml']
        if historic:
            names+=['Meta/tools-release.json','.github/scripts/install-tools.py','.config/mise/conf.d/chrono-worktree.toml','.config/mise/conf.d/reg-workspace.toml',
                    '.config/mise/conf.d/distribution.toml','.config/mise/conf.d/chrono-pr.toml','Reg/lakefile.toml','Reg/lake-manifest.json',
                    'lean-toolchain','lake-manifest.json','Meta/worktree-pending/mise.toml']
        # Materialize these original objects before the two offline repositories use them through alternates.
        for path in names:
            subprocess.run(['git','-C',str(origin),'cat-file','-e',revision+':'+path],capture_output=True)
        git(task,'sparse-checkout','set','--no-cone',*['/'+x for x in names],'/finalization sample','/obsolete finalization sample')
        git(task,'reset','--hard',revision)
        if historic:
            import shutil
            lock=json.loads((task/aggregate).read_bytes())
            cache=task/'build/tools-releases'
            cache.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(historical_archive,cache/(lock['sha256']+'.tar.gz'))
        tracked = task/'finalization sample'
        deleted = task/'obsolete finalization sample'
        deleted.write_text('will be deleted\n')
        git(task,'add','--',deleted.name)
        git(task,'commit','-qm','Prepare a file for the contributor to delete')
        deleted.unlink()
        tracked.write_text('whole working snapshot\n')
        observations={}
        def head():return git(task,'rev-parse','HEAD')
        def tip():return git(remote,'rev-parse','--verify',ref,check=False)
        def state():return git(task,'status','--porcelain','--untracked-files=all')
        def call(label,branch_name=branch,joined='1',error=None,advance=False,success=False):
            start=head();prior=tip();dirty=state()
            args=['env','MISE_TRUSTED_CONFIG_PATHS='+str(fixture),'MISE_CEILING_PATHS='+str(fixture),'WORKTREE_AGENT_ID=codex:finalization-observer',
                  'make','--no-print-directory','-C',str(task),'worktree-finalize','WORKTREE_PROTOCOL=legacy','HEAD='+branch_name]
            if joined is not None:args.append('WRITERS_JOINED='+joined)
            tag='finalize-'+label
            run=invoke(tag,args)
            log=(out/(tag+'.log')).read_text()
            if not historic:assert '.github/scripts/install-tools.py' not in log,tag
            entries=[json.loads(line) for line in log.splitlines() if line.startswith('{')]
            rows=[row for row in entries if 'installed' not in row]
            assert not run['timed_out'] and run['exit']==(0 if success else 2),(tag,run,log[-1600:])
            after=head();observed=tip()
            assert (after!=start)==advance,(tag,start,after)
            if advance:
                assert git(task,'rev-parse','HEAD^')==start
                assert git(task,'show','-s','--format=%s',after)=='Checkpoint working tree before publication'
            if success:
                row,=rows
                assert set(row)==RECEIPT and row==dict(event='worktree_publication',status='confirmed',branch=branch,remote='origin',
                    endpoint=str(remote),required_commit=after,observed_tip=observed,relation='equal' if after==observed else 'ancestor'),(tag,row)
                assert subprocess.run(['git','-C',str(remote),'merge-base','--is-ancestor',after,observed]).returncode==0
                assert 'WORKTREE_AGENT_PENDING' in log
            else:
                assert prior==observed and not rows,(tag,prior,observed,rows)
                if error:assert error in log,(tag,error,log[-2200:])
                if joined!='1':assert 'WORKTREE_AGENT_PENDING' not in log and state()==dirty
                elif not withdrawn:assert 'WORKTREE_AGENT_PENDING' in log
            observations[label]={'exit':run['exit'],'advanced':advance,'head_before':start,'head_after':after,'remote_before':prior,'remote_after':observed,
                                 'pending':'WORKTREE_AGENT_PENDING' in log,'receipt':rows[0] if rows else None,'diagnostic':error}
        if withdrawn:
            call('withdrawn',error=None)
            assert tracked.read_text()=='whole working snapshot\n' and not tip()
            log=(out/'finalize-withdrawn.log').read_text()
            assert 'invalid host publication arguments' in log or '--summary' in log or 'Usage:' in log,log[-1200:]
        else:
            for label,value in [('writers-missing',None),('writers-zero','0'),('writers-nonliteral','true')]:
                call(label,joined=value,error='Host must join this task writers before finalization')
            call('wrong-branch',branch_name='wrong',advance=True,error='WORKTREE_RETAINED publication_branch_mismatch')
            assert git(task,'show','HEAD:'+tracked.name)=='whole working snapshot'
            assert git(task,'diff-tree','--no-commit-id','--name-only','-r','HEAD').splitlines()==[tracked.name,deleted.name]
            assert not git(remote,'rev-parse','--verify','refs/heads/wrong',check=False)
            call('first',success=True);call('no-changes',success=True)
            tracked.write_text('next snapshot\n')
            call('dirty',success=True,advance=True)
            previous=tip()
            metadata=['git','-C',str(remote),'-c','user.name=Observer','-c','user.email=worktree@invalid','commit-tree']
            saved_tree=git(remote,'rev-parse',previous+'^{tree}')
            ahead=subprocess.check_output([*metadata,saved_tree,'-p',previous,'-m','Retain the contributor snapshot'],text=True).strip()
            git(remote,'update-ref',ref,ahead,previous)
            call('remote-ahead',success=True)
            assert observations['remote-ahead']['receipt']['relation']=='ancestor'
            git(remote,'update-ref',ref,previous,ahead)
            # Make a genuinely divergent commit in the local bare remote, using the original source tree.
            outside=subprocess.check_output([*metadata,tree,'-p',revision,'-m','Independent history'],text=True).strip()
            git(remote,'update-ref',ref,outside,previous)
            tracked.write_text('retained when publication fails\n')
            call('divergent',advance=True,error='WORKTREE_RETAINED')
            retained=head()
            assert git(task,'show','HEAD:'+tracked.name)=='retained when publication fails'
            call('still-divergent',error='WORKTREE_RETAINED')
            git(remote,'update-ref',ref,previous,outside)
            call('retry',success=True)
            assert tip()==retained
            oid=git(task,'rev-parse','HEAD:'+tracked.name)
            git(task,'update-index','--force-remove','--',tracked.name)
            lines=''.join('100644 '+oid+' '+str(stage)+'\t'+tracked.name+'\n' for stage in (1,2,3))
            subprocess.run(['git','-C',str(task),'update-index','--index-info'],input=lines,text=True,check=True)
            unmerged=git(task,'ls-files','-u')
            call('unmerged',error='WORKTREE_RETAINED unmerged_index')
            assert unmerged and git(task,'ls-files','-u')==unmerged
        if not historic:
            assert not any((task/p).exists() for p in ('tools','build/tools-releases',aggregate))
        return {'revision':revision,'tree':tree,'mode':'legacy','calls':observations}
