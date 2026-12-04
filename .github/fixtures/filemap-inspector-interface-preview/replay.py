"""Compare the same Make caller with the historical, released and rolled-back inputs."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
if sys.platform=='darwin' and Path('/opt/homebrew/bin/python3').is_file():
    os.environ['PATH']='/opt/homebrew/bin:'+os.environ['PATH']
host=Path.cwd()
config=json.loads(os.environ['INTERFACE_REFS'])
full,cold=config['full'],config['cold']
folder='tools/lean-inspector-interface/'
name=folder+'lakefile.toml'
expected={folder+'**/*.lean',folder+'lake-manifest.json',name}
state={}
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
def switch(rev):
    git('switch','--quiet','--detach',rev)
    assert not git('status','--porcelain')
def save(name,value):
    (out/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')
def check(label,*args):
    p=subprocess.run(['make',*args],capture_output=True)
    for stream in ['stdout','stderr']:(out/(label+'.'+stream)).write_bytes(getattr(p,stream))
    lines=(p.stdout+b'\n'+p.stderr).decode(errors='replace').splitlines()
    errors=[x for x in lines if x.startswith('INFRASTRUCTURE_FAILURE')]
    results=[x for x in lines if x.startswith('FILEMAP-')]
    scope=[x for x in lines if x.startswith('FILEMAP_SCOPE')]
    report={'revision':git('rev-parse','HEAD'),'exit':p.returncode,'count':len(results),
            'sha256':hashlib.sha256('\n'.join(results).encode()).hexdigest(),'errors':errors,
            'interface':[x for x in results if (' '+folder) in x],'scope':scope}
    save(label,report);state[label]=report
    print(label,report,flush=True)
    assert errors or results or p.returncode==0,(label,p.stderr[-1500:])
    return results,errors
def clean(label):
    assert not Path('tools').exists() and not Path('build/tools-releases').exists()
    result,errors=check(label,'filemap-conform')
    assert not errors and not Path('tools').exists() and not Path('build/tools-releases').exists()
    return result
def removed_only(original,fixed):
    chosen=[s for s in original if s.startswith('FILEMAP-PATTERN-EMPTY ') and s.split(' ',1)[1].split(': ',1)[0] in expected]
    assert {s.split(' ',1)[1].split(': ',1)[0] for s in chosen}==expected
    assert [x for x in original if x not in chosen]==fixed and len(original)-len(fixed)==3
cold_rows={}
for label,rev in cold.items():
    switch(rev)
    assert git('rev-parse','HEAD^')==full[label]
    assert git('diff','--name-status',full[label],rev)=='D\tMeta/tools-release.json'
    cold_rows[label]=clean(label)
before=cold_rows['original'];good=cold_rows['candidate']
removed_only(before,good)
assert before==cold_rows['previous-checker']==cold_rows['previous-binding']
if 'combined-original' in cold:
    removed_only(cold_rows['combined-original'],cold_rows['combined-candidate'])
switch(cold['candidate'])
unit,errors=check('candidate-unit','ci-unit','UNIT=filemap')
assert not errors and unit==good
scope=out/'scope.json'
def scoped(label,path=name):
    scope.write_text(json.dumps({'paths':[path],'actors':False}))
    found,errors=check(label,'filemap-conform','FILEMAP_SCOPE='+str(scope))
    assert not errors and state[label]['scope']
    return found
switch(cold['original'])
prior_scope = scoped('previous-scope')
switch(cold['candidate'])
selected_scope = scoped('selected-scope')
assert [x for x in prior_scope if not x.startswith('FILEMAP-PATTERN-EMPTY '+name+':')] == selected_scope
assert len(prior_scope) == len(selected_scope)+1
unrelated_before = scoped('unrelated-before','Makefile')
registry=Path('Meta/FILEMAP.toml');original=registry.read_bytes()
try:
    lines=original.splitlines(keepends=True)
    keep=[line for line in lines if f'pattern = "{name}"'.encode() not in line]
    assert len(keep)+1==len(lines)
    registry.write_bytes(b''.join(keep))
    defects=scoped('unregistered-lake')
    assert any(x.startswith('FILEMAP-UNCLASSIFIED '+name+':') for x in defects)
    assert scoped('unrelated-scope','Makefile') == unrelated_before
finally:registry.write_bytes(original)
profile='Meta/scoped-report-workspace'
env=os.environ|{'MISE_OVERRIDE_CONFIG_FILENAMES':'mise.toml','MISE_CEILING_PATHS':str(host/'Meta'),'MISE_ACTIVATE_AGGRESSIVE':'1'}
exe=Path(subprocess.check_output(['mise','-q','-C',profile,'exec','http:trureturing-compiled-judge-runtime','--','/usr/bin/which','trureturing-compiled-judge-runtime'],env=env,text=True).strip())
pack=exe.parent/name
initial=pack.read_bytes();mode=pack.stat().st_mode & 0o7777
assert mode==0o644
for label in ['damaged-mode','damaged-bytes']:
    try:
        if label=='damaged-mode':pack.chmod(0o755)
        else:pack.write_bytes(initial+b'\n')
        _,errors=check(label,'filemap-conform','FILEMAP_SCOPE='+str(scope))
        assert errors and (('published mode' in errors[0]) if label=='damaged-mode' else ('differ from the registered report workspace' in errors[0]))
    finally:
        pack.write_bytes(initial);pack.chmod(mode)
assert pack.read_bytes()==initial
# A real Git entry, removed from the worktree or index, must stay absent.
live=Path(name);live.parent.mkdir(parents=True)
live.write_bytes(initial)
git('add','-f','--',name)
git('-c','user.name=Fixture','-c','user.email=fixture@example.test','commit','--quiet','-m','Record a host-owned Lake input')
try:
    assert scoped('host-owns-live') == selected_scope
    live.unlink()
    for label in ['unstaged-deletion','staged-deletion']:
        if label=='staged-deletion':git('add','-u','--',name)
        assert any(x.startswith('FILEMAP-PATTERN-EMPTY '+name+':') for x in scoped(label))
finally:
    git('reset','--hard',cold['candidate'])
assert not Path('tools').exists() or not any(p.is_file() for p in Path('tools').rglob('*'))
aggregates={}
for label in ['original','candidate']:
    switch(full[label])
    found,errors=check(label+'-aggregate','filemap-conform')
    assert not errors and live.read_bytes()==initial
    aggregates[label]=found
assert aggregates['original']==aggregates['candidate']
save('results',state)
