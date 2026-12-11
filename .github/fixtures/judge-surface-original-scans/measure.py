from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys

historical, current, controls, out = [Path(p).resolve() for p in sys.argv[1:]]
out.mkdir(parents=True, exist_ok=True)
spec=json.loads((controls/'binding.json').read_bytes())
entry='tools/scripts/agent/sl030-real-surface.sh'
def digest(p):return sha256(p.read_bytes()).hexdigest()
def invoke(label, command, cwd, code=None, env=None):
    with (out/(label+'.stdout')).open('wb') as stdout, (out/(label+'.stderr')).open('wb') as stderr:
        result=subprocess.run(command,cwd=cwd,stdout=stdout,stderr=stderr,env=env,timeout=1800)
    if code is not None and result.returncode!=code:
        raise RuntimeError((label,result.returncode,(out/(label+'.stdout')).read_text(errors='replace')[-2000:],(out/(label+'.stderr')).read_text(errors='replace')[-1000:]))
    return result.returncode
def git(root,*args):return subprocess.check_output(['git','-C',root,*args])
def scan(label, root, script, code=None):
    rc=invoke(label,['bash',script,root],root,code)
    data=(out/(label+'.stdout')).read_bytes()
    last=data.splitlines()[-1]
    match=re.fullmatch(rb'REAL_SURFACE_RESULT files=(\d+) findings=(\d+)',last)
    assert match,(label,last)
    files,findings=map(int,match.groups())
    assert files>0 and rc==int(findings>0) and len(data.splitlines())==findings+1,(label,files,findings,rc)
    return dict(exit=rc,files=files,findings=findings,stdout=sha256(data).hexdigest())
results={}
assert git(historical,'rev-parse','HEAD').decode().strip()==spec['historical']
assert git(current,'rev-parse','HEAD').decode().strip()==spec['host']
assert digest(historical/entry)==spec['original']
invoke('no-engine',['bash',historical/entry,historical],historical,64)
assert b'no built StrataLint.Engine.dll' in (out/'no-engine.stderr').read_bytes()
invoke('original-build',['make','-C','tools','dotnet'],historical,0)
results['historical']=scan('historical',historical,historical/entry,0)
# The preflight consumes the candidate index and working-tree content. Exercise them independently.
addition=historical/'.github/workflows/migration-inventory-check.yml'
assert not addition.exists();addition.write_text('# A clean tracked author file.\n')
assert scan('untracked',historical,historical/entry)==results['historical']
git(historical,'add','--',str(addition.relative_to(historical)))
added=scan('tracked-clean',historical,historical/entry,0)
assert added['files']==results['historical']['files']+1
addition.write_text('name: history read\njobs:\n  inspect:\n    steps:\n      - run: git show HEAD~1:README.md\n')
refused=scan('tracked-revision',historical,historical/entry,1)
assert refused['files']==added['files'] and refused['findings']>=1
git(historical,'rm','--cached','-f','--',str(addition.relative_to(historical)));addition.unlink()
assert scan('historical-restored',historical,historical/entry)==results['historical']
results['tracked']=added;results['refused']=refused
with TemporaryDirectory() as temp:
    archive = Path(temp)/'tools.tar.gz'
    address=f"https://github.com/the-omega-institute/trureturing-tools/releases/download/{spec['pin']['version']}/trureturing-tools.tar.gz"
    subprocess.run(['curl','--fail','--silent','--show-error','--location','--retry','2','--output',archive,address],check=True)
    assert digest(archive)==spec['pin']['sha256']
    invoke('install-current',[sys.executable,'-I','-B',current/'.github/scripts/install-tools.py','--archive',archive],current,0)
    assert digest(current/entry)==spec['current_script']
    invoke('current-no-engine',['bash',current/entry,current],current,64)
    invoke('current-build',['make','-C','tools','dotnet'],current,0)
    results['current']=scan('current',current,current/entry)
    assert digest(controls/'extracted.sh')==spec['extracted_script']
    results['extracted-on-current']=scan('extracted-on-current',current,controls/'extracted.sh')
    if spec['current_script']==spec['extracted_script']:
        assert results['extracted-on-current']==results['current']
assert not git(historical,'status','--porcelain') and not git(current,'status','--porcelain')
(out/'accepted.json').write_text(json.dumps(dict(inputs=spec,results=results),indent=2)+'\n')
