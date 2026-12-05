"""Compare installed Scribe, the CI caller, authenticated replay and rollback on an actual pin deletion."""
from pathlib import Path
import hashlib,json,os,platform,subprocess
out=Path(os.environ['RUNNER_TEMP'])/'managed-build-results'
out.mkdir()
root=Path.cwd()
previous,base,retired=[os.environ[k] for k in ('HOST_ROLLBACK','HOST_BASE','HOST_RETIRED')]
lock='Meta/tools-release.json'
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
assert git('rev-parse','HEAD')==retired and git('rev-parse','HEAD^')==base
assert git('diff','--name-only',base,retired)==lock
pin=json.loads(git('show',base+':'+lock))
cache=root/'build/tools-releases'/(pin['sha256']+'.tar.gz')
assert not cache.exists() and not Path(lock).exists() and not Path('tools').exists()
env=os.environ|{'MISE_ACTIVATE_AGGRESSIVE':'1','MISE_TRUSTED_CONFIG_PATHS':str(root),'MISE_CEILING_PATHS':str(root.parent)}
obs=dict(platform=platform.system(),arch=platform.machine(),base=base,retired=retired,previous=previous,rows={})
def check(label,changed,source,ci=False):
    paths=out/(label+'.paths')
    paths.write_bytes(b''.join(p.encode()+b'\0' for p in changed))
    plan=out/(label+'.plan')
    profile='Meta/ci-unit-definition' if ci else 'Meta/local-gate'
    args=['mise','-C',profile,'exec','http:trureturing-scribe-lean-inputs']
    if ci:args.extend(['http:chrono-ci','http:trureturing-ci-check'])
    args.extend(['--','/usr/bin/env','-C',str(root)])
    if ci:
        budget=out/'current-compute-seconds'
        subprocess.run([*args,'chrono-ci','budget-seconds','restore',str(budget),'7200','7200.0'],env=env,check=True)
        args.extend(['trureturing-ci-check','current','lean-plan','--scope-file',str(plan)])
    else:args.extend(['trureturing-scribe','lean-inputs','--affected','--paths-from',str(paths),'--base',source])
    result=subprocess.run(args,capture_output=True,env=env|({'STRATALINT_CI_COMPUTE_BUDGET':str(budget)} if ci else {})|{'CI_CHANGED_PATHS_FILE':str(paths),'CI_BASE':source})
    (out/(label+'.stdout')).write_bytes(result.stdout)
    (out/(label+'.stderr')).write_bytes(result.stderr)
    data=plan.read_bytes() if ci and plan.exists() else result.stdout
    row=dict(exit=result.returncode,sha256=hashlib.sha256(data).hexdigest(),bytes=len(data),cache=cache.is_file())
    if result.returncode==0:
        obj=json.loads(data)
        row.update(targets=len(obj['targets']),programs=len(obj['programs']),paths=len(obj['paths']))
    else:
        lines=[s for s in result.stderr.decode(errors='replace').splitlines() if s.strip()]
        row['diagnostic']=lines[-1] if lines else ''
    assert not Path('tools').exists() and not Path(lock).exists()
    obs['rows'][label]=row
    (out/'results.json').write_text(json.dumps(obs,indent=2)+'\n')
    return row,data
obs['pin']=pin['sha256']
rows=obs['rows']
oldbase=git('rev-parse',previous+'^')
for label,revision,source in [('new-cold',retired,base),('previous-cold',previous,oldbase)]:
    git('checkout','--quiet','--detach',revision)
    assert git('diff','--name-only',source,revision)==lock and not cache.exists()
    row,data=check(label,[lock],source)
    if row['exit']:
        assert row['exit']==2 and pin['sha256'] in row['diagnostic'],row
    else:
        assert row['targets']>0,row
git('checkout','--quiet','--detach',retired)
subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py','--cache-revision',base],check=True)
assert hashlib.sha256(cache.read_bytes()).hexdigest()==pin['sha256']
row,data=check('new-archive',[lock],base)
assert row['exit']==0 and row['targets']>0
ci,blob=check('ci-archive',[lock],base,True)
assert ci['exit']==0,ci
parsed=json.loads(blob)
assert parsed.pop('cache_suites')==[] and parsed==json.loads(data)
git('checkout','--quiet','--detach',previous)
row,old=check('previous-archive',[lock],oldbase)
assert row['exit']==0 and data==old
for label in ('new-cold','previous-cold'):
    if rows[label]['exit']==0:
        assert rows[label]['sha256']==row['sha256']
cache.unlink()
