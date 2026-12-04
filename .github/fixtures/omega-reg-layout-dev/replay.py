"""Exercise the Reg layout used by the Omega scope planner with a fresh Lake checkout."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import sys

out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
root=Path.cwd()
revs={k:os.environ['HOST_'+k.upper()] for k in ('base','head','retired','rollback')}
profile='.config/mise/conf.d'
env=os.environ | {'MISE_OVERRIDE_CONFIG_FILENAMES':'reg-interface.toml','MISE_CEILING_PATHS':str(root/'.config/mise')}
binary=subprocess.check_output(['mise','-C',profile,'which','--tool','http:trureturing-interface-inventory','trureturing-interface-inventory'],env=env,text=True).strip()
env=os.environ | {'TRURETURING_INTERFACE_INVENTORY':binary,'PYTHONDONTWRITEBYTECODE':'1'}
rows={}
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def goto(key):
    git('switch','--quiet','--detach',revs[key])
    assert git('rev-parse','HEAD')==revs[key] and not git('status','--porcelain')
def call(label,cmd):
    proc=subprocess.run(cmd,env=env,capture_output=True)
    for name,data in [('out',proc.stdout),('err',proc.stderr)]:
        (out/(label+'.'+name)).write_bytes(data)
    rows[label]={'exit':proc.returncode}
    (out/'progress.json').write_text(json.dumps(rows,indent=2)+'\n')
    print(label,proc.returncode,flush=True)
    return proc
src='import sys,json;sys.path.insert(0,"src/D5Checks");import host_lake;print(json.dumps(host_lake.interface_layout(),sort_keys=True))'
def layout(label):return call(label,[sys.executable,'-B','-c',src])
conf=json.loads(Path('Reg/lake-manifest.json').read_bytes())
entry,=[p for p in conf['packages'] if p['name']=='leanInspectorInterface']
pkg=(Path('Reg')/conf['packagesDir']/entry['name']).resolve()
assert entry['type']=='git' and len(entry['rev'])==40
def park(label):
    if pkg.exists():pkg.rename(out.parent/('parked-interface-'+label))
def accepted(label):
    x=layout(label)
    assert x.returncode==0,(label,x.stderr[-1000:])
    val=json.loads(x.stdout)
    assert val['source_files'] and all(Path(p).is_file() for p in val['source_files'].values())
    assert git('-C',str(pkg),'rev-parse','HEAD')==entry['rev']
    rows[label].update(interface=entry['rev'],sources=len(val['source_files']),sha256=hashlib.sha256(x.stdout).hexdigest())
    return val
goto('rollback')
park('bootstrap')
assert not pkg.exists()
assert call('root-resolution',['lake','env','true']).returncode==0 and not pkg.exists()
old=layout('rollback-cold')
assert old.returncode!=0 and not pkg.exists()
assert b'No such file' in old.stderr
goto('retired')
assert not any(Path(x).exists() for x in ('tools','Meta/tools-release.json','build/tools-releases'))
cold=accepted('retired-cold')
assert accepted('retired-warm')==cold
file=root/next(iter(cold['source_files'].values()))
before=file.read_bytes()
try:
    file.write_bytes(before+b'\n-- fixture-only edit\n')
    x=layout('retired-dirty')
    assert x.returncode!=0 and file.read_bytes()!=before
finally:file.write_bytes(before)
assert accepted('retired-restored')==cold
reg=Path('Reg/lakefile.toml')
before=reg.read_bytes()
try:
    reg.write_bytes(b'[invalid\n')
    assert layout('retired-bad-config').returncode!=0
finally:reg.write_bytes(before)
manifest=out/'changed.paths'
manifest.write_bytes(b'Reg/Support/FieldLift.lean\0')
def scope(label):
    target=out/(label+'-targets')
    result=out/(label+'-scope.json')
    p=call(label,[sys.executable,'-B','.github/scripts/omega-consumer.py','--changed',str(manifest),'--write-scope',str(result),'--cache-targets',str(target)])
    assert p.returncode==0,(label,p.stderr[-2000:])
    val=json.loads(result.read_bytes())
    assert isinstance(val['consumers'],list) and not val['verify_release']
    rows[label].update(consumers=len(val['consumers']),targets_sha256=hashlib.sha256(target.read_bytes()).hexdigest())
    return val,target.read_bytes()
now=scope('retired-scope')
assert not any(Path(x).exists() for x in ('tools','Meta/tools-release.json','build/tools-releases'))
goto('base')
assert call('historical-install',['make','install-tools']).returncode==0
assert accepted('historical-prepared')==cold
before=scope('historical-scope')
assert before==now
goto('head')
park('historical')
assert accepted('ordinary-cold')==cold
assert scope('ordinary-scope')==before
(out/'results.json').write_text(json.dumps(dict(**revs,platform=platform.system(),rows=rows,interface=entry['rev']),indent=2)+'\n')
