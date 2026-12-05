"""Compare published protected admission components on the original state-ignore change."""
import json, os, shutil, subprocess
from pathlib import Path
host=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
refs=json.loads(os.environ['TOPOLOGY_REFS'])
env=os.environ|{'SCRIBE_DOTNET':str(Path(shutil.which('dotnet')).resolve()),'MISE_ACTIVATE_AGGRESSIVE':'1','MISE_CEILING_PATHS':str(host.parent)}
for key in ['TRURETURING_ADMISSION','TRURETURING_DELTA_ADMISSION','TRURETURING_SCRIBE_CONTENT','TRURETURING_SCRIBE_PROJECTION','TRURETURING_DELTA_SCRIBE_PROJECTION','TRURETURING_ENGINEERING_PROJECT_FILES']:
    env.pop(key,None)
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
def save(p,data):
    t=p.with_suffix('.part');t.write_text(json.dumps(data,indent=2)+'\n');t.replace(p)
subject='.gitignore'
rows={}
for key in refs:
    r=refs[key]
    assert git('rev-parse',r['head']+'^')==r['base']
    git('switch','--quiet','--detach',r['head'])
    assert git('diff','--name-only',r['base'],'HEAD')==subject
    assert not git('status','--porcelain')
    assert not any((host/p).exists() for p in ['Meta/tools-release.json','tools','build/tools-releases'])
    stdout=out/(key+'.stdout');stderr=out/(key+'.stderr')
    with stdout.open('wb') as a,stderr.open('wb') as b:
        rc=subprocess.run(['make','gate','BASE='+r['base'],'PURPOSE=pull-request'],stdout=a,stderr=b,env=env).returncode
    lines=stdout.read_bytes().splitlines()
    plan,=[json.loads(line[9:]) for line in lines if line.startswith(b'CI_LOCAL ')]
    checks=[json.loads(line[9:]) for line in lines if line.startswith(b'CI_CHECK ')]
    stages=[json.loads(line[len('LEAN_INSPECTOR_STAGE '):]) for line in lines if line.startswith(b'LEAN_INSPECTOR_STAGE ')]
    counts=[line.decode() for line in lines if line.startswith(b'CI_PR_LEAN ')]
    assert counts==['CI_PR_LEAN report_targets=0 program_targets=0'],counts
    rows[key]=dict(target_counts=counts,refs=r,exit=rc,selection=plan,checks=checks,stages=stages)
    save(out/(key+'.json'),rows[key])
    print(key,rc,[(s['phase'],s['status']) for s in stages],flush=True)
    assert plan['hits']['current'] and plan['source-delta'] and plan['report'] and plan['delta']
    assert any(s['check']=='source' and s['raw_exit']==0 for s in checks)
    cache=host/'build/tools-releases'
    if cache.exists():
        assert [p.name for p in cache.iterdir()]==['install.lock'] and (cache/'install.lock').stat().st_size==0
        cache.rename(out/(key+'-installer-lock'))
    tools=host/'tools'
    if tools.exists():
        assert not git('ls-files','--','tools')
        # Move this run's physical standalone workspace off the host before the next control.
        tools.rename(Path(os.environ['RUNNER_TEMP'])/(key+'-standalone-report-tools'))
save(out/'results.json',rows)
