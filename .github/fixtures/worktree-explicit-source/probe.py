"""Exercise the published Worktree source via the contributor's existing Make target."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tomllib

host=Path(sys.argv[1]).resolve()
plan=json.loads(Path(sys.argv[2]).read_bytes())
out=Path(os.environ['RUNNER_TEMP'])/'explicit-run'
out.mkdir()
profile=host/plan['profile']
env=dict(os.environ, MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_CEILING_PATHS=str(host.parent))
argv=['make','--no-print-directory','worktree-maintenance-run','WORKTREE_CLEANUP=legacy']
machine=platform.system()+'-'+platform.machine()
if machine.startswith('Linux-'):
    argv.append('worktree_explicit_platform=Linux-source-fixture')
else:
    assert machine=='Darwin-x86_64',machine
def run(args):
    return subprocess.run(args,cwd=host,env=env,capture_output=True,text=True)
def success(args):
    got=run(args)
    assert got.returncode==0,(args,got.stdout,got.stderr)
    return got.stdout.strip()
assert success(['git','rev-parse','HEAD'])==plan['candidate']
assert success(argv[:1]+['-n']+argv[1:]).count('Meta/worktree-explicit/source')==1
assert not (host/'tools').exists()
queue=host/'.git/worktree-maintenance/requests'
queue.mkdir(parents=True,exist_ok=True)
event=queue/'contributor-run'
old=profile.read_bytes()
results={}
for case,source in [('selected',plan['source']),('rollback',plan['previous']),('restored',plan['source'])]:
    profile.write_bytes(old.replace(plan['source'].encode(),source.encode()))
    if not event.exists():event.write_bytes(b'queued\n')
    proc=run(argv)
    (out/(case+'.stdout')).write_text(proc.stdout)
    (out/(case+'.stderr')).write_text(proc.stderr)
    binary=Path(success(['mise','-C',str(profile.parent),'which','chrono-worktree','--tool',plan['tool']]))
    installed=tomllib.loads((binary.parent.parent/'.crates.toml').read_text())['v1']
    package,=[k for k,items in installed.items() if k.startswith('chrono-worktree ') and 'chrono-worktree' in items]
    assert package.endswith('#'+source+')'),package
    with binary.open('rb') as f:digest=hashlib.file_digest(f,'sha256').hexdigest()
    if case=='rollback':
        assert proc.returncode!=0 and event.read_bytes()==b'queued\n'
        reason=(proc.stdout+proc.stderr).lower()
        assert proc.returncode==2 and 'e_worktree: invalid host cleanup arguments' in reason,reason
    else:
        assert proc.returncode==0,(proc.stdout,proc.stderr)
        result=json.loads(proc.stdout.strip().splitlines()[-1])
        assert result['event']=='worktree_maintenance' and result['status']=='succeeded' and result['requests_consumed']==1,result
        assert not event.exists() and json.loads((queue.parent/'status.json').read_bytes())==result
    results[case]=dict(exit=proc.returncode,source=source,worker=digest)
assert results['selected']==results['restored'] and results['selected']['worker']!=results['rollback']['worker']
assert not (host/'tools').exists() and profile.read_bytes()==old
(out/'result.json').write_text(json.dumps(dict(candidate=plan['candidate'],platform=machine,command=argv,states=results),indent=2)+'\n')
