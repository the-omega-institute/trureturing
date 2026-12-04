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
sites={'lock':None,'with-lean':'D5/S3/Arith/EuclidLemma.lean','with-blueprint':'Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs'}
heads={};cold={}
for name,file in sites.items():
    git('checkout','--quiet','--detach',retired)
    if file:
        assert Path(file).is_file()
        with Path(file).open('ab') as f:f.write(b'\n')
        git('add','--',file)
        git('-c','user.name=Fixture','-c','user.email=fixture@users.noreply.github.com','commit','-qm','Exercise mixed input '+name)
    heads[name]=git('rev-parse','HEAD')
    changed=git('diff','--name-only',base,'HEAD').splitlines()
    assert set(changed)==({lock,file} if file else {lock}) and not cache.exists()
    row,data=check('installed-'+name,changed,base)
    assert row['exit']==0 and row['targets']>0
    cold[name]=data
    if not file:
        ci,ci_data=check('ci-workflow',changed,base,True)
        assert ci['exit']==0
        parsed=json.loads(ci_data)
        assert parsed.pop('cache_suites')==[] and parsed==json.loads(data)
git('checkout','--quiet','--detach',retired)
subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py','--cache-revision',base],check=True)
assert hashlib.sha256(cache.read_bytes()).hexdigest()==pin['sha256']
for name,head in heads.items():
    git('checkout','--quiet','--detach',head)
    row,data=check('archive-'+name,git('diff','--name-only',base,'HEAD').splitlines(),base)
    assert row['exit']==0 and data==cold[name]
git('checkout','--quiet','--detach',retired)
saved=out.parent/'reference-tools.tar.gz'
cache.rename(saved)
cache.write_bytes(b'damaged archive')
row,_=check('bad-archive',[lock],base)
assert row['exit']==2 and 'digest mismatch' in row['diagnostic']
cache.unlink()
git('checkout','--quiet','--detach',previous)
assert git('diff','--name-only',previous+'^',previous)==lock and not cache.exists()
oldbase=git('rev-parse','HEAD^')
row,_=check('previous-planner',[lock],oldbase)
assert row['exit']==2 and pin['sha256'] in row['diagnostic']
saved.rename(cache)
row,data=check('previous-archive',[lock],oldbase)
assert row['exit']==0 and data==cold['lock']
cache.unlink()
git('checkout','--quiet','--detach',retired)
assert not Path('tools').exists() and not cache.exists()
