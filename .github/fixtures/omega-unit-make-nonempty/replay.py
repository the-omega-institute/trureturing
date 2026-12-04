"""Run the real Make prerequisite, invalid requests, and an actual nonempty Omega consumer."""
from pathlib import Path
import json, os, subprocess, shutil
w=Path.cwd();out=Path(os.environ['ADMISSION_RESULTS']);out.mkdir(exist_ok=True)
before=os.environ['ADMISSION_ROLLBACK'];after=os.environ['ADMISSION_HEAD']
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def park():
    # The former installer can leave its empty cache directory after rejecting the missing pin.
    for name in ['tools','build/tools-releases']:
        p=w/name
        if p.exists():
            target=out/('preceding-'+p.name)
            assert not target.exists()
            p.rename(target)
rows={}
def run(label,args,paths=None,scope=None):
    env=os.environ.copy()
    for name in ['CI_EXPECTED_BASE','OMEGA_SCOPE_FILE','CI_CHANGED_PATHS_FILE']:env.pop(name,None)
    source=out/'changed.paths';source.unlink(missing_ok=True)
    if paths is not None:source.write_bytes(paths)
    env['CI_CHANGED_PATHS_FILE']=str(source)
    if scope is not None:
        plan=out/'scope.json';plan.write_text(json.dumps(dict(consumers=scope,verify_release=False))+'\n')
        env['OMEGA_SCOPE_FILE']=str(plan)
    with (out/(label+'.stdout')).open('wb') as stdout,(out/(label+'.stderr')).open('wb') as stderr:
        proc=subprocess.run(['make','ci-unit',*args],cwd=w,env=env,stdout=stdout,stderr=stderr)
    stdout=(out/(label+'.stdout')).read_text(errors='replace').splitlines()
    stderr=(out/(label+'.stderr')).read_text(errors='replace').splitlines()
    checks=[json.loads(line[9:]) for line in stdout if line.startswith('CI_CHECK ')]
    v=rows[label]=dict(exit=proc.returncode,checks=checks,tail=stderr[-5:])
    (out/(label+'.json')).write_text(json.dumps(v,indent=2)+'\n');print(label,v,flush=True)
    return v
assert git('diff','--name-only',before,after)=='Makefile'
git('switch','--quiet','--detach',before)
unit=['UNIT=omega-consumer']
prior=run('previous-make',unit,b'README.md\0')
assert prior['exit'] and not prior['checks'] and any('install-tools' in s for s in prior['tail'])
park();git('switch','--quiet','--detach',after)
for label,payload,code in [('docs',b'README.md\0',0),('empty',b'',0),('malformed',b'README.md',2),('missing',None,2)]:
    res=run(label,unit,payload)
    assert res['exit']==code and res['checks'][-1]['check']=='omega-consumer',res
for label,args in [('omitted',[]),('unknown',['UNIT=unregistered-unit'])]:
    res=run(label,args)
    assert res['exit']==2 and not res['checks'] and any('unknown unit:' in line for line in res['tail']),res
# An explicit scope is accepted by both the hosted and local Make entry. Its nonempty
# consumer goes through the strict and official compiler backends.
names=['D5.S3.Arith.EuclidLemma']
hit=run('euclid-both-backends',unit,scope=names)
assert not (w/'Meta/tools-release.json').exists() and not (w/'tools').exists() and not (w/'build/tools-releases').exists()
(out/'observations.json').write_text(json.dumps(dict(before=before,after=after,rows=rows),indent=2)+'\n')
assert hit['exit']==0 and hit['checks'][-1]['check']=='omega-consumer' and hit['checks'][-1]['raw_exit']==0,hit
