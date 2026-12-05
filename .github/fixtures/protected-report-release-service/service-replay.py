"""Measure the selected host tests, their real sibling order and source-only fixture."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tomllib
import urllib.request

import yaml

root=Path.cwd()
config=json.loads(Path(sys.argv[1]).read_bytes())
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True)
mode=sys.argv[3]
wf=config['workflow']
fixture=root/config['dest']/config['fixture']
source_env=dict(os.environ)
for k in ('PYTHONPATH','PYTHONHOME','REPORT_RELEASE_TEST_FIXTURE'):
    source_env.pop(k,None)
source_env.update(GITHUB_WORKSPACE=str(root),PYTHONDONTWRITEBYTECODE='1',PYTHONNOUSERSITE='1')
prog=config['progress']
back=config['backfill']
source_env['PATH']=str(Path(sys.executable).parent)+os.pathsep+source_env['PATH']

def check(*cmd):
    return subprocess.check_output(cmd,cwd=root)

def steps(rev):
    text=check('git','show',f'{rev}:{wf}')
    return yaml.safe_load(text)['jobs']['source']['steps']

def named(items,name):
    item,=[s for s in items if s.get('name')==name]
    return item

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save(p,v):
    p.write_text(json.dumps(v,sort_keys=True,indent=2)+'\n')

def result(label,script,env,expected=0):
    proc=subprocess.run(['bash','--noprofile','--norc','-eo','pipefail','-c',script],cwd=root,env=env,capture_output=True)
    (out/(label+'.out')).write_bytes(proc.stdout)
    (out/(label+'.err')).write_bytes(proc.stderr)
    assert proc.returncode==expected,(label,proc.returncode,proc.stderr[-1000:])
    return proc

before,after=steps(config['base']),steps(config['head'])
old=named(before,'Verify the changed generation transport')
new=named(after,'Verify the changed generation transport')
selector=named(after,'Select the generation transport tests')
setup=named(after,'Check out the pinned Release test fixture')
assert setup['if']=="steps.generation_tests.outputs.selected == 'true'"
assert setup['with']['ref']==config['source'] and setup['with']['path']==config['dest']
assert setup['with']['sparse-checkout'].splitlines()==['/'+config['fixture'],'/LICENSE']
assert selector['run'].splitlines()[0]==old['run'].splitlines()[0]
assert old['run'].splitlines()[1:]==new['run'].splitlines()[1:]
assert 'if [[ "$GENERATION_TESTS" == true ]]; then'==new['run'].splitlines()[0]
assert [x for x in after if x not in [selector,setup,new]]==[x for x in before if x!=old]
selected_commands=[]
for line in old['run'].splitlines()[1:]:
    if line=='fi':break
    selected_commands.append(line.strip())
assert selected_commands.index('python3 -B '+back)<selected_commands.index('python3 -B '+prog)

if mode=='preflight':
    changes=out/'input';changes.mkdir(exist_ok=True)
    action_out=out/'selection.actions'
    env=source_env|{'RUNNER_TEMP':str(changes),'GITHUB_OUTPUT':str(action_out)}
    routes={}
    for label,data,selected in [('progress',prog,True),('backfill',back,True),('scheduling','.github/scripts/test-report-scheduling.py',True),
                                ('pin','Meta/tools-release.json',True),('workflow',wf,True),('other','README.md',False),
                                ('invalid','../'+prog,False),('empty','',False)]:
        (changes/'changed-paths').write_bytes(data.encode()+b'\0' if data else b'')
        action_out.write_text('')
        result(label,selector['run'],env)
        outputs=action_out.read_text()
        assert outputs==('selected=true\n' if selected else '')
        routes[label]=selected
    # Intercept only the generation commands so every possible failing position
    # is tested under the same Bash -e semantics as Actions.
    (changes/'changed-paths').write_bytes(prog.encode()+b'\0')
    prefix='''record_command() {
  echo "$1" >> "$TRACE_FILE"
  if [[ "$1" == "$FAIL_AT" ]]; then return 23; fi
}
node() { record_command "node $*"; }
python3() { record_command "python3 $*"; }
'''
    cases={}
    for ix, fail in enumerate(selected_commands+['']):
        expected=selected_commands[:ix+1] if fail else selected_commands
        for group in [old,new]:
            trace=out/'order.trace';trace.write_text('')
            command_env=env|{'TRACE_FILE':str(trace),'FAIL_AT':fail,'GENERATION_TESTS':'true'}
            result(f'order-{ix}-{group is new}',prefix+group['run'],command_env,23 if fail else 0)
            assert trace.read_text().splitlines()==expected
        cases[str(ix)]=dict(fail=fail,executed=expected,exit=23 if fail else 0)
    # The actual Actions steps below consume a real changed protected script.
    (Path(os.environ['RUNNER_TEMP'])/'changed-paths').write_bytes(prog.encode()+b'\0')
    save(out/'preflight.json',dict(routes=routes,commands=selected_commands,order=cases))
    raise SystemExit

fixture_root=root/config['dest']
assert check('git','-C',str(fixture_root),'rev-parse','HEAD').decode().strip()==config['source']
assert set(str(p.relative_to(fixture_root)) for p in fixture_root.rglob('*') if p.is_file() and '.git' not in p.relative_to(fixture_root).parts)=={config['fixture'],'LICENSE'}
assert sha(check('git','-C',str(fixture_root),'show','HEAD:'+config['fixture']))==sha(fixture.read_bytes())
assert sha((fixture_root/'LICENSE').read_bytes())=='45404ee75576b053a86e89e545fd6987a607107cf4d846fa78dcb6a233d53447'
rows={}
def pair(label,expected,with_fixture):
    for path,num in ((back,18),(prog,82)):
        key=f'{label}-{Path(path).stem}'
        proc=result(key,f'python3 -B {path} -v',source_env|({'REPORT_RELEASE_TEST_FIXTURE':str(fixture)} if with_fixture else {}),expected)
        names=re.findall(rb'^(test_\w+) \(',proc.stderr,re.M)
        if expected:
            assert (b'No such file or directory' in proc.stderr or b'No module named' in proc.stderr),proc.stderr[-1000:]
            if path==back:assert b'errors=3' in proc.stderr
            else:assert not names
        else:assert len(names)==num and b'\nOK\n' in proc.stderr
        rows[key]=dict(exit=proc.returncode,names=[n.decode() for n in names],count=len(names),stderr=sha(proc.stderr))

def archive(url,digest,name):
    file=out.parent/name
    if not file.exists():
        with urllib.request.urlopen(url,timeout=90) as response,file.open('wb') as f:
            shutil.copyfileobj(response,f)
    assert sha(file.read_bytes())==digest,name
    return file

assert (root/'tools/.release-sha256').exists()
pair('aggregate-default',0,False)
pair('aggregate-pinned',0,True)
check('git','-C',str(fixture_root),'fetch','--no-tags','--depth=1','--filter=blob:none','origin',config['previous'])
def select_fixture(revision):
    check('git','-C',str(fixture_root),'checkout','--quiet','--detach',revision)
    assert check('git','-C',str(fixture_root),'rev-parse','HEAD').decode().strip()==revision
    assert fixture.exists()==(revision==config['source'])
select_fixture(config['previous'])
pair('aggregate-missing-fixture',1,True)
select_fixture(config['source'])
pair('aggregate-restored',0,True)
park=out.parent/'original-tools-aggregate'
(root/'tools').rename(park)
pin=root/'Meta/tools-release.json'
pin_bytes=pin.read_bytes()
pin.unlink()
store=root/'build/tools-releases'
if store.exists():store.rename(out.parent/'aggregate-cache')
profiles=json.loads(Path(sys.argv[4]).read_bytes())
runtimes={}
try:
    key='macos-arm64' if platform.system()=='Darwin' else 'linux-arm64'
    for name,profile in profiles.items():
        item=profile[key]
        file=archive(item['url'],item['sha256'],name+'-runtime.tar.gz')
        with tarfile.open(file) as package:
            members=[x for x in package if x.isfile() and x.name.startswith('tools/')]
            package.extractall(root,members=members,filter='data')
            provenance=json.load(package.extractfile('provenance.json'))
        assert not (root/'tools/.release-sha256').exists() and not (root/'tools/scripts/worktree/test_lean_module_remote.py').exists()
        assert not store.exists() and not pin.exists()
        pair(name+'-default',1,False)
        pair(name+'-pinned',0,True)
        select_fixture(config['previous'])
        pair(name+'-missing-fixture',1,True)
        select_fixture(config['source'])
        pair(name+'-restored',0,True)
        runtimes[name]=dict(sha256=item['sha256'],provenance=provenance)
        shutil.rmtree(root/'tools')
finally:
    pin.write_bytes(pin_bytes)
    if not (root/'tools').exists():park.rename(root/'tools')
    if (out.parent/'aggregate-cache').exists():(out.parent/'aggregate-cache').rename(store)
for name,row in rows.items():
    if row['exit']==0:
        suffix='test-report-progress' if name.endswith('test-report-progress') else 'test-report-cache-backfill'
        assert row['names']==rows['aggregate-default-'+suffix]['names']
save(out/'proof.json',dict(platform=platform.system(),source=config['source'],candidate=config['head'],
     fixture_sha256=sha(fixture.read_bytes()),preflight=json.loads((out/'preflight.json').read_bytes()),rows=rows,runtimes=runtimes))
