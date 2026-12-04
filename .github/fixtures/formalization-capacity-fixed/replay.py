"""Compare the guide with the existing capacity preflight and a one-profile rollback."""
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import subprocess

out = Path(os.environ['RUNNER_TEMP']) / 'capacity-results'
out.mkdir()
base, head, retired, rollback = [os.environ['HOST_'+k] for k in ('BASE','HEAD','RETIRED','ROLLBACK')]
skill='skills/codex-formalize/SKILL.md'
pin='Meta/formalization-capacity/mise.toml'
tool='http:trureturing-admission'
real=['D5/S0/Certificates','D5/S1/Recurrence','D5/S3/Geometry/ProbabilityTransport']
fixture='D5/S0/Certificates/CapacityFixtureBucket'
owner='tools/scripts/agent/header-check.sh'
rows={}
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()

def documented(ref):
    doc=git('show',ref+':'+skill)
    section=doc[doc.index('Before creating '):doc.index('Committed Blueprint `.md` renderer')]
    block,=re.findall(r'```sh\n(.*?)\n```',section,re.S)
    return ['/bin/sh','-c',block]

def checkout(ref):
    git('switch','--quiet','--detach',ref)
    assert git('rev-parse','HEAD')==ref and not git('status','--porcelain')

def sample(label,argv,directory,expected=None,extra=None):
    result=subprocess.run(argv,env=os.environ|{'lean_dir':directory,'blueprint_dir':'Blueprint/'+directory}|(extra or {}),
                          capture_output=True)
    row={'code':result.returncode,'stdout':result.stdout.decode(),'stderr':result.stderr.decode()}
    for kind in ('stdout','stderr'):
        (out/(label+'.'+kind)).write_bytes(getattr(result,kind))
    rows[label]=row
    print(label,result.returncode,flush=True)
    if expected is not None:
        assert result.returncode==expected,(label,row)

def no_aggregate():
    assert all(not Path(p).exists() for p in ('Meta/tools-release.json','tools','build/tools-releases'))

def unpack(row, directory):
    match=re.fullmatch(r'limit (\d+)\n'+re.escape(directory)+r' (\d+)\nBlueprint/'+re.escape(directory)+r' (\d+)\n',row['stdout'])
    assert match and not row['stderr'],row
    return tuple(map(int,match.groups()))

old,new=documented(base),documented(head)
assert 'limit=$(sed' in old[-1] and 'formalization-capacity "$lean_dir"' in new[-1]
assert git('diff','--name-only',head,retired)=='Meta/tools-release.json'
assert git('diff','--name-only',retired,rollback)==pin
def examples(group,cmd,with_owner=False):
    def observe(label,directory,expected=None):
        sample(group+'-'+label,cmd,directory,expected)
        if with_owner:
            sample('owner-'+label,['bash',owner,'--dirs',directory,'Blueprint/'+directory],directory)
    for i,directory in enumerate(real):
        observe('repo-'+str(i),directory)
    assert not Path(fixture).exists() and not Path('Blueprint',fixture).exists()
    observe('absent',fixture,0)
    bound=unpack(rows[group+'-absent'],fixture)[0]
    assert bound>1
    roots=[Path(fixture),Path('Blueprint')/fixture]
    created=[]
    try:
        for root in roots:
            root.mkdir()
            (root/'Nested').mkdir()
            created.extend([root,root/'Nested'])
            (root/'Nested/Child').touch()
            created.append(root/'Nested/Child')
        generated=roots[1]/'One.md'
        generated.touch();created.append(generated)
        # The old guide counts indexed descendants. Register these fixtures just as a caller would.
        git('add','--',*roots)
        observe('nested',fixture,0)
        for i in range(bound-1):
            for root,ext in zip(roots,('.lean','.scribe.cs')):
                leaf=root/(f'Module{i}'+ext)
                leaf.touch();created.append(leaf)
        git('add','--',*roots)
        # The historical guide reaches its recursive limit one file early.
        observe('one-left',fixture)
        at_lean=roots[0]/'AtLimit.lean'
        at_lean.touch();created.append(at_lean);git('add','--',at_lean)
        observe('lean-full',fixture,1)
        at_lean.unlink()
        git('add','-u','--',at_lean)
        at_mirror=roots[1]/'AtLimit.scribe.cs'
        at_mirror.touch();created.append(at_mirror);git('add','--',at_mirror)
        observe('mirror-full',fixture,1)
        more=roots[1]/'Extra.scribe.cs'
        more.touch();created.append(more);git('add','--',more)
        observe('over',fixture,1)
    finally:
        git('restore','--staged','--',*roots)
        for p in reversed(created):
            if p.is_dir():p.rmdir()
            else:p.unlink(missing_ok=True)
        assert not git('status','--porcelain')
    return bound

checkout(retired)
no_aggregate()
limit=examples('retired',new)
sample('old-retired',old,real[0],2)
sample('outside',new,'D5/../Outside',2)
sample('missing-mise',new,real[0],2,{'PATH':str(out/'missing-commands')})
installed=Path(subprocess.check_output(['mise','-C',str(Path(pin).parent),'which','--tool',tool,'trureturing-admission'],text=True).strip())
value=installed.with_name('directory-admission-limit')
saved=value.read_bytes()
try:
    value.unlink()
    sample('missing-limit',new,real[0],2)
finally:
    value.write_bytes(saved)
no_aggregate()
checkout(rollback)
no_aggregate()
sample('rollback-existing',new,real[0],2)
sample('rollback-new',new,fixture,2)
assert 'USAGE' in rows['rollback-existing']['stderr'] and 'USAGE' in rows['rollback-new']['stderr']
no_aggregate()
checkout(base)
subprocess.run(['make','install-tools'],check=True)
historical=json.loads(Path('Meta/tools-release.json').read_bytes())
asset=Path('build/tools-releases')/(historical['sha256']+'.tar.gz')
assert hashlib.sha256(asset.read_bytes()).hexdigest()==historical['sha256']
assert examples('old',old,True)==limit
checkout(head)
assert examples('candidate',new)==limit
for label,directory in [('repo-'+str(i),x) for i,x in enumerate(real)]+[(x,fixture) for x in ('absent','nested','one-left','lean-full','mirror-full','over')]:
    actual=rows['candidate-'+label]
    assert rows['retired-'+label]==actual and rows['owner-'+label]['code']==actual['code'],(label,actual)
    lim,lean,mirror=unpack(actual,directory)
    assert lim==limit and actual['code']==(1 if max(lean,mirror)>=limit else 0)
    for name,n in [(directory,lean),('Blueprint/'+directory,mirror)]:
        line,=[s for s in rows['owner-'+label]['stdout'].splitlines() if s.strip().startswith(('✓ '+name+' ','✗ '+name+' ','· '+name+' '))]
        assert (f'{n}/{limit}' in line or f'有 {n} 项' in line or (n==0 and '目录不存在' in line)),line
assert rows['old-repo-0']['code']==rows['old-repo-1']['code']==1
assert rows['candidate-repo-0']['code']==rows['candidate-repo-1']['code']==0
assert rows['old-one-left']['code']==1 and rows['candidate-one-left']['code']==0
(out/'results.json').write_text(json.dumps(dict(base=base,head=head,retired=retired,rollback=rollback,limit=limit,
     historical_pin=historical,installed_path=str(installed),platform=platform.system(),machine=platform.machine(),rows=rows),indent=2)+'\n')
