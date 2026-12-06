"""Compare fresh checkout Git preflight on the exact and default public Make paths."""
import json
import math
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
module=here/'destination.py'
common=runpy.run_path(str(module if module.is_file() else here.parent/'allocator-destination-preflight/trial.py'))
git,git_commit,git_state,save,digest,parse=(common[k] for k in ('git','git_commit','git_state','save','digest','parse'))
MODES=('historical','withdrawn','head','rollback','restored','ordinary')
BASE={'invalid':'refs/heads/no-such-base','unreachable':'unavailable/dev','remote':'late/dev'}
AGENT='codex:fresh-base'
BRANCH='lane/governance/fresh-base'
PENDING=dict(common['PENDING'],agent=AGENT)
RECOVERY='rerun make worktree with the same KIND/NAME/DEST; or reclaim the registered target with make worktree-remove'

def required(mode):
    variants=tuple(BASE) if mode in ('historical','head','withdrawn') else ('invalid','unreachable') if mode=='ordinary' else ('invalid',)
    return [(pick,case) for pick in ('exact','any') for case in variants]

def expected_failure(target,base,reason):
    return dict(event='worktree_init',status='failed',branch=BRANCH,path=target,target=target,stage='preflight',base_revision=base,
                removed_worktrees=[],reason=reason,cleanup_error=None,retained_material=dict(branch=BRANCH,path=target),
                recovery_result=None,recovery_action=RECOVERY)

def check(op,stdout,stderr,minimum):
    mode,pick,case=map(op.__getitem__,('mode','selection','case'))
    assert (digest(stdout),digest(stderr))==(op['stdout_sha256'],op['stderr_sha256'])
    disk,claims,reasons,pending=parse(stdout,stderr)
    host=Path(op['donor'])
    target=host.parent/('new checkout' if pick=='exact' else 'trureturing-fresh-base')
    assert str(target)==op['target'] and op['base']==BASE[case]
    args=[*common['ARGS'],'NAME=fresh-base','BASE='+op['base'],'ALLOW_LOW_DISK=1','WORKTREE_AGENT_ID='+AGENT]
    assert op['argv']==args+(['DEST='+str(target)] if pick=='exact' else [])
    assert op['prior_requests'].items()<=op['current_requests'].items()
    assert op['queued']==len(op['current_requests'].keys()-op['prior_requests'].keys())
    assert op['local_before']==op['local_after']==digest(b'local contributor bytes\n')
    assert (disk,claims,reasons,pending)==(op['disk'],op['claims'],op['reasons'],op['pending'])
    if case=='remote' and mode=='withdrawn':
        assert op['exit']==2 and b'Meta/tools-release.json' in stderr and not any((disk,claims,reasons,pending))
        assert op['queued']==0 and op['before']==op['after'] and not op['target_exists']
        assert not op['already_fetched'] and not op['fetched_head'] and op['checkout_head'] is None
        assert op['assets']==0 and not op['local_copied']
        return
    if case!='remote':
        assert op['exit']==2 and not claims and op['queued']==0
        assert not op['target_exists'] and op['before']==op['after'] and op['diagnostic_exit']!=0 and op['expected_git_error']
        if mode in ('withdrawn','rollback'):
            assert not any((disk,pending,reasons)) and b'Meta/tools-release.json' in stderr
            return
        assert len(reasons)==1 and pending==[PENDING]
        failure=json.loads(reasons[0].removeprefix('WORKTREE_FAILED '))
        assert failure==expected_failure(str(target),op['base'],op['expected_git_error']),failure
    else:
        assert op['exit']==0 and op['queued']==1 and len(claims)==1 and not reasons
        receipt=claims[0]
        assert receipt['status']=='succeeded' and receipt['branch']==BRANCH and receipt['path']==str(target)
        assert receipt['base_revision']==BASE[case] and receipt['dotnet_restore']=='restored'
        assert not op['already_fetched'] and op['remote_head']==op['checkout_head']==op['fetched_head']
        assert op['target_exists'] and op['remote_file']==digest(b'only on late/dev\n') and not op['local_copied']
        assert op['assets']==52 and op['before']['head']==op['after']['head']
    assert len(disk)==2
    assert disk[0]['path']==disk[0]['measured_path']==str(host)
    # The previously released fresh allocator uses the absolute default path on
    # success. Archived successes and the original refusals print the Make path.
    absolute=pick=='exact' or (case=='remote' and mode!='historical')
    assert disk[1]['path']==(str(target) if absolute else '../trureturing-fresh-base')
    assert disk[1]['measured_path']==(str(target.parent) if absolute else str(host/'..'))
    for item in disk:
        free,total=item['available_bytes'],item['total_bytes']
        assert total>0 and 0<=free<=total and math.isclose(item['available_percent'],100*free/total,rel_tol=1e-12)
        assert item['overridden'] is (100*free < minimum*total)

def run_case(source,plan,rev,mode,pick,case,area,archive,out):
    root=Path(area).resolve()
    host=root/'host'
    host.mkdir()
    names=set(plan['common'])|set(plan['paths'])
    names.discard('Meta/FILEMAP.toml')
    names.discard('Meta/tools-release.json')
    if mode in ('historical','ordinary'):
        names.add('Meta/tools-release.json')
    for name in git(source,'ls-tree','-r','--name-only',rev,'--',*sorted(names)).splitlines():
        dest=host/name
        dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_bytes(subprocess.check_output(['git','-C',source,'show',rev+':'+name]))
    git(host,'init','-qb','dev')
    git_commit(host)
    git(host,'clone','-q','--bare',str(host),str(root/'origin.git'))
    git(host,'remote','add','origin',str(root/'origin.git'))
    git(host,'fetch','-q','origin')
    git(host,'remote','add','unavailable',str(root/'unavailable.git'))
    target=root/('new checkout' if pick=='exact' else 'trureturing-fresh-base')
    assert not target.exists()
    cache=host/'build/tools-releases'
    if mode in ('historical','ordinary'):
        cache.mkdir(parents=True)
        shutil.copyfile(archive,cache/(plan['aggregate']['sha256']+'.tar.gz'))
    local=host/'contributor-local.txt'
    local.write_bytes(b'local contributor bytes\n')
    bin_dir=root/'bin'
    bin_dir.mkdir()
    (bin_dir/'python3').symlink_to(sys.executable)
    env=dict(os.environ,PATH=str(bin_dir)+os.pathsep+os.environ['PATH'],MISE_CEILING_PATHS=str(root),MISE_TRUSTED_CONFIG_PATHS=str(root),
             MSBUILDDISABLENODEREUSE='1',DOTNET_CLI_USE_MSBUILD_SERVER='0',DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_NOLOGO='1')
    if case=='remote':
        writer=root/'writer'
        git(host,'clone','-q',str(root/'origin.git'),str(writer))
        (writer/'remote-only.txt').write_bytes(b'only on late/dev\n')
        git_commit(writer)
        git(writer,'clone','-q','--bare',str(writer),str(root/'late.git'))
        git(host,'remote','add','late',str(root/'late.git'))
        already=git(host,'for-each-ref','--format=%(objectname)','refs/remotes/late/dev')
        remote_head=git(writer,'rev-parse','HEAD')
        assert not already and remote_head!=git(host,'rev-parse','HEAD')
        cfg=host/'.config/mise/conf.d'
        tool='http:trureturing-interface-inventory'
        scoped=dict(env,MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml',MISE_CEILING_PATHS=str(cfg.parent))
        subprocess.run(['mise','-C',cfg,'install',tool],env=scoped,check=True)
        env['TRURETURING_REG_MANIFEST']=subprocess.check_output(['mise','-C',cfg,'which','trureturing-reg-manifest','--tool',tool],env=scoped,text=True).strip()
    def queue():
        return {p.name:digest(p.read_bytes()) for p in (host/'.git/worktree-maintenance/requests').glob('*') if p.is_file()}
    before,prior,local_before=git_state(host),queue(),digest(local.read_bytes())
    base=BASE[case]
    args=[*common['ARGS'],'NAME=fresh-base','BASE='+base,'ALLOW_LOW_DISK=1','WORKTREE_AGENT_ID='+AGENT]
    if pick=='exact':args.append('DEST='+str(target))
    proc=subprocess.run(args,cwd=host,env=env,timeout=1200,capture_output=True)
    after,later=git_state(host),queue()
    disks,claims,errors,pending=parse(proc.stdout,proc.stderr)
    op=dict(mode=mode,case=case,selection=pick,host=rev,donor=str(host),target=str(target),base=base,argv=args,exit=proc.returncode,
            before=before,after=after,target_exists=target.exists(),prior_requests=prior,current_requests=later,queued=len(later.keys()-prior.keys()),
            local_before=local_before,local_after=digest(local.read_bytes()),disk=disks,claims=claims,reasons=errors,pending=pending,
            stdout_sha256=digest(proc.stdout),stderr_sha256=digest(proc.stderr))
    if case=='remote':
        op.update(already_fetched=bool(already),remote_head=remote_head,checkout_head=git(target,'rev-parse','HEAD') if target.exists() else None,
                  fetched_head=git(host,'for-each-ref','--format=%(objectname)','refs/remotes/late/dev'),
                  assets=len(list(target.rglob('project.assets.json'))),local_copied=(target/local.name).exists(),
                  remote_file=digest((target/'remote-only.txt').read_bytes()) if (target/'remote-only.txt').exists() else None)
    else:
        diag=['git','fetch','--prune','--no-write-fetch-head','--','unavailable'] if case=='unreachable' else ['git','rev-parse','--verify','--end-of-options',base+'^{commit}']
        ref=subprocess.run(diag,cwd=host,env=env,capture_output=True)
        op.update(diagnostic_exit=ref.returncode,expected_git_error=ref.stderr.decode().strip())
        assert git_state(host)==after
    label='-'.join((mode,pick,case))
    (out/(label+'.stdout')).write_bytes(proc.stdout)
    (out/(label+'.stderr')).write_bytes(proc.stderr)
    return op

def measure(plan,archive,out,modes):
    source=Path.cwd().resolve()
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    assert digest(archive.read_bytes())==plan['aggregate']['sha256']
    report_file=out/'comparison.json'
    report=json.loads(report_file.read_bytes()) if report_file.exists() else dict(platform=sys.platform,arch=platform.machine(),commands={})
    for mode in modes:
        rev=plan[{'historical':'base','withdrawn':'base','ordinary':'head'}.get(mode,mode)]
        policy=json.loads(git(source,'show',rev+':.chrono-harness/worktree.json'))['allocation']
        minimum=policy['minimum_available_percent']
        for pick,case in required(mode):
            label='-'.join((mode,pick,case))
            if label not in report['commands']:
                print(label,flush=True)
                with tempfile.TemporaryDirectory(dir=out) as scratch:
                    op=run_case(source,plan,rev,mode,pick,case,scratch,archive,out)
                    report['commands'][label]=op
                    save(report_file,report)
            op=report['commands'][label]
            assert op['host']==rev
            check(op,(out/(label+'.stdout')).read_bytes(),(out/(label+'.stderr')).read_bytes(),minimum)

if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4:] or MODES)
