"""Exercise the old and new claim routes against an actual Git common directory."""
import errno
import fcntl
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import tarfile
from pathlib import Path

area=Path(sys.argv[1]).resolve()
inputs=Path(sys.argv[2]).resolve()
archives=[Path(path).resolve() for path in sys.argv[3:5]]
out=Path(sys.argv[5]).resolve()
def call(*args,cwd=None,env=None):
    return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env,text=True).strip()
def checkout(working):
    main=working/'main'
    main.mkdir()
    shutil.copytree(inputs/'.chrono-harness',main/'.chrono-harness')
    for pin in ('lean-toolchain','lake-manifest.json'):
        shutil.copy(inputs/pin,main/pin)
    call('git','init','-qb','dev',cwd=main)
    call('git','add','.',cwd=main)
    call('git','-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-qm','Fixture',cwd=main)
    call('git','update-ref','refs/remotes/origin/dev','HEAD',cwd=main)
    return main

def run(state,scenario):
    with tempfile.TemporaryDirectory(dir=area) as scratch:
        d=Path(scratch).resolve(); main=checkout(d)
        caller=main
        if scenario=='any-linked-recent-peer':
            caller=d/'linked caller'
            call('git','worktree','add','-qb','lane/governance/caller',caller,'HEAD',cwd=main)
        with tarfile.open(archives[int(state!='historical')]) as archive:
            archive.extractall(caller,members=[m for m in archive if m.name.startswith('tools/scripts/worktree/') or m.name=='tools/scripts/maintenance_log.py'],filter='data')
        source=caller/'tools/scripts/worktree'
        if state in ('selected','restored'):
            (source/'worktree_maintenance.py').unlink()
            profile=Path('Meta/worktree-allocator/initialization')
            shutil.copytree(inputs/profile,caller/profile)
            call('git','add',str(profile),cwd=caller)
            call('git','-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-qm','Host release selection',cwd=caller)
        env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(d),MISE_CEILING_PATHS=str(d),
                            WORKTREE_AGENT_ID='codex:claim',PYTHONDONTWRITEBYTECODE='1')
        dest=d/'explicit checkout';peer=d/'pool peer'
        selection='--initializing-path' if scenario.startswith('any') else '--path'
        if scenario=='exact-busy-existing':dest.mkdir()
        if scenario in ('any-busy-peer','any-recent-peer','any-linked-recent-peer'):
            call('git','worktree','add','-qb','lane/governance/peer',peer,'HEAD',cwd=main)
        common=main/'.git'
        if scenario.startswith('exact-busy') or scenario=='any-busy-peer':
            lock=common/'worktree-maintenance/lock' if scenario.startswith('exact-busy') else common/'worktree-initialization'/(hashlib.sha256(os.fsencode(peer)).hexdigest()+'.lock')
            lock.parent.mkdir(parents=True,exist_ok=True)
            held=lock.open('w');os.chmod(lock,0o600);fcntl.flock(held,fcntl.LOCK_EX)
        argv=[sys.executable,'-B',source/'worktree_protocol.py','--source',caller,'--no-agent-summary','claim','--branch','lane/governance/target','--base','origin/dev',selection,dest,'--skip-restore']
        p=subprocess.run(list(map(str,argv)),cwd=caller,env=env,capture_output=True,text=True)
        if 'held' in locals():held.close()
        clean=lambda s:s.replace(str(d),'<fixture>')
        rec=dict(exit=p.returncode,result=json.loads(clean(p.stdout)) if p.stdout.strip() else None,stderr=clean(p.stderr),
                 mode=[oct((common/'worktree-maintenance').stat().st_mode & 0o777),oct((common/'worktree-maintenance/lock').stat().st_mode & 0o777)],queued=len(list((common/'worktree-maintenance/requests').glob('*'))),registrations=clean(call('git','worktree','list','--porcelain',cwd=main)).splitlines()[::1])
        if scenario.endswith('busy-existing'):
            assert rec['exit']==73 and 'maintenance_busy_for_existing_destination' in rec['stderr'] and rec['queued']==1,(state,scenario,rec)
        else:
            assert rec['exit']==0 and rec['result']['status']=='no_reusable' and rec['queued']==1,(state,scenario,rec)
            assert rec['result']['maintenance']['status']=='queued'
            if scenario in ('any-busy-peer','any-recent-peer'):assert len(rec['result']['candidate_refusals'])==1
            if scenario=='any-linked-recent-peer':assert len(rec['result']['candidate_refusals'])==2
            if scenario=='exact-busy-absent':assert rec['result']['maintenance']['worker']=='busy'
        return rec
rows={}
for state in ('historical','selected','rollback','restored'):
    rows[state]={s:run(state,s) for s in ('exact-empty','any-empty','exact-busy-absent','exact-busy-existing','any-busy-peer','any-recent-peer','any-linked-recent-peer')}
for name in rows['selected']:
    def semantics(r):
        v=r['result']
        return (r['exit'],r['queued'],r['stderr'],v and (v['event'],v['status'],v.get('removed_worktrees'),v.get('maintenance'),[k.get('branch') for k in v['candidate_refusals']]))
    assert semantics(rows['historical'][name])==semantics(rows['selected'][name])==semantics(rows['rollback'][name])==semantics(rows['restored'][name]),name
out.write_text(json.dumps(rows,indent=2)+'\n')
