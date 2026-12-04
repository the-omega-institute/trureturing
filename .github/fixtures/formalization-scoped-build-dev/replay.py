"""Build the actual theorem and registration through the two documented entries."""
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import subprocess

out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
revs={k:os.environ['HOST_'+k.upper()] for k in ('base','head','retired','rollback')}
name='S0.Asymptotics.GeometricScaleRigidity'
target='D5.'+name
reg='Reg.'+target
path='skills/codex-formalize/SKILL.md'
profile='Meta/lean-build-workspace/mise.toml'
rows={}
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def snapshot():
    return {'stamp':Path('tools/.release-sha256').exists(),'archives':sorted(p.name for p in Path('build/tools-releases').glob('*.tar.gz'))}
def checkout(key):
    git('switch','--quiet','--detach',revs[key])
    assert git('rev-parse','HEAD')==revs[key] and not git('status','--porcelain')
def read_entry(key,old):
    doc=git('show',revs[key]+':'+path)
    text=next(s for s in re.findall(r'```sh\n(.*?)\n```',doc,re.S) if 'Reg.D5.<mirrored.dotted.module>' in s and 'make lean ' in s)
    candidates=[s for s in text.splitlines() if s.startswith('/bin/bash ' if old else 'make lean ')]
    cmd,=candidates
    return cmd
def execute(label,source,root_module,reg_module):
    cmd=source.replace('D5.<dotted.module>',root_module).replace('Reg.D5.<mirrored.dotted.module>',reg_module)
    assert '<' not in cmd and '>' not in cmd
    log=out/(label+'.log')
    with log.open('wb') as stream:
        result=subprocess.run(['/bin/sh','-c',cmd],stdout=stream,stderr=subprocess.STDOUT)
    row=dict(command=cmd,exit=result.returncode,aggregate=snapshot())
    rows[label]=row;print(label,result.returncode,flush=True)
    return row
old=read_entry('base',True)
new=read_entry('head',False)
assert read_entry('base',False)==new
assert git('diff','--name-only',revs['base'],revs['head'])==path
assert git('diff','--name-only',revs['retired'],revs['rollback'])==profile
def artifact(lean_name,root):
    return Path('.lake/build',*root,'lib/lean',lean_name.replace('.','/')+'.olean')
products=[artifact(target,[]),artifact(reg,['reg'])]
def build(label,entry):
    for p in products:p.unlink(missing_ok=True)
    row=execute(label,entry,target,reg)
    if row['exit']==0:
        for cmd in [['lake','--no-build','build',target],['lake','-d','Reg','--no-build','build',reg]]:
            subprocess.run(cmd,check=True,stdout=subprocess.DEVNULL)
        row['sha256']={p.as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in products}
    return row
def no_aggregate():
    assert snapshot()=={'stamp':False,'archives':[]} and not Path('Meta/tools-release.json').exists()
def park(key):
    for p in [Path('tools'),Path('build/tools-releases')]:
        if p.exists():
            saved=Path(os.environ['RUNNER_TEMP'])/(key+'-'+p.name)
            assert not saved.exists()
            p.rename(saved)

checkout('retired')
no_aggregate()
assert execute('retired-direct',old,target,reg)['exit']==127
assert build('retired-pair',new)['exit']==0
assert execute('retired-bad-reg',new,target,'Reg.D5.MissingFormalizationProbe')['exit']!=0
no_aggregate()
park('retired')
checkout('rollback')
no_aggregate()
rolled=build('rollback-pair',new)
no_aggregate()
park('rollback')
checkout('base')
subprocess.run(['make','install-tools'],check=True)
pin=json.loads(Path('Meta/tools-release.json').read_bytes())
archive=Path('build/tools-releases')/(pin['sha256']+'.tar.gz')
assert hashlib.sha256(archive.read_bytes()).hexdigest()==pin['sha256']
assert build('historical-direct',old)['exit']==0
assert execute('historical-bad-reg',old,target,'Reg.D5.MissingFormalizationProbe')['exit']!=0
checkout('head')
assert build('candidate-pair',new)['exit']==0
assert execute('candidate-bad-reg',new,target,'Reg.D5.MissingFormalizationProbe')['exit']!=0
assert rows['candidate-pair']['sha256']==rows['historical-direct']['sha256']==rows['retired-pair']['sha256']
if rolled['exit']==0:assert rolled['sha256']==rows['retired-pair']['sha256']
(out/'results.json').write_text(json.dumps(dict(**revs,platform=platform.system(),machine=platform.machine(),historical_pin=pin,rows=rows),indent=2)+'\n')
