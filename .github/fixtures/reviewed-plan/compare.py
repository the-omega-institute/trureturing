"""Run the published historical planner on the host's actual pinned profiles."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tomllib

ws=Path(os.environ['GITHUB_WORKSPACE'])
historical=ws/'historical'
reviewed=ws/'reviewed'
source=ws/'historical-inspector'
host=ws/'host'
temp=Path(os.environ['RUNNER_TEMP'])
evidence=ws/'evidence'
evidence.mkdir()
env=os.environ | {'MISE_ACTIVATE_AGGRESSIVE':'1','MISE_CEILING_PATHS':str(ws.parent),
                  'MISE_TRUSTED_CONFIG_PATHS':str(ws)+os.pathsep+str(temp),'SCRIBE_DOTNET':shutil.which('dotnet')}
def call(*args, cwd=historical):
    return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def binary(profile,key,exe):
    return call('mise','-C',profile,'exec','http:'+key,'--','which',exe).decode().strip()
def sha(data):
    return hashlib.sha256(data).hexdigest()
scope=os.environ['SCOPE']
issuer=os.environ['REVIEWED']
actual_host=os.environ['HOST']
pins=(host/'Meta/benchmark-producer-inputs')
planner=binary(pins,'trureturing-benchmark-producer-inputs','trureturing-benchmark-producer-inputs')
scribe=binary(pins,'trureturing-scribe-lean-inputs','trureturing-scribe')
changed=temp/'changed'
ci=binary(host/'Meta/local-ci-paths','chrono-ci','chrono-ci')
base=call('git','rev-parse','HEAD^1').decode().strip()
call(ci,'worktree-paths',base,changed)
fixture=ws/'controller/.github/fixtures/reviewed-plan'
expected=json.loads((fixture/'archive.json').read_bytes())[issuer][scope]
assert base==expected['plan']['base'] and call('git','rev-parse','HEAD').decode().strip()==os.environ['HISTORY']
assert call('git','rev-parse','HEAD',cwd=source).decode().strip()==expected['source']
before=call('git','status','--porcelain=v1','-z','--untracked-files=all')
index=call('git','write-tree')
def args(exe,reader,out,materials=source):
    return list(map(str,[exe,'reviewed-inputs-plan',scope,changed,reader,out,host,actual_host,reviewed,issuer,materials]))
def verify(out):
    assert json.loads((out/'plan.json').read_bytes())==expected['plan']
    result={n:sha((out/n).read_bytes()) for n in ['changed','roots','documents','targets']}
    assert result==expected['outputs']
    return result
out=evidence/'plan'
call(*args(planner,scribe,out))
hashes=verify(out)
assert not (historical/'tools').exists() and not (historical/'build/tools-releases').exists()
refused={}
def reject(name,command,code,*diagnostics):
    r=subprocess.run(command,cwd=historical,env=env,capture_output=True)
    assert r.returncode==code and any(message in r.stderr for message in diagnostics),(r.returncode,r.stderr[-1800:])
    refused[name]=r.returncode
if scope=='218' and issuer.startswith('4f11a022'):
    old=temp/'previous';old.mkdir();shutil.copy2(fixture/'previous.toml',old/'mise.toml')
    old_planner=binary(old,'trureturing-benchmark-producer-inputs','trureturing-benchmark-producer-inputs')
    old_scribe_profile=temp/'old-scribe';old_scribe_profile.mkdir()
    shutil.copy2(fixture/'old-scribe.toml',old_scribe_profile/'mise.toml')
    old_scribe=binary(old_scribe_profile,'trureturing-scribe-lean-inputs','trureturing-scribe')
    for profile, key, version in (
        (old, 'trureturing-benchmark-producer-inputs', '0.1.0-alpha.5.pr.251'),
        (old_scribe_profile, 'trureturing-scribe-lean-inputs', '0.1.0-alpha.22.pr.89'),
    ):
        declaration = tomllib.loads((profile/'mise.toml').read_text())['tools']['http:'+key]
        assert declaration['version'] == version
    bad=temp/'refusal'
    reject('old_planner',args(old_planner,scribe,bad),2,b'usage:')
    reject('old_scribe',args(planner,old_scribe,bad),1,b'invalid inspector report registration',
           b'scribe-published-inputs.json: compiled Scribe project source checksum does not match')
    reject('wrong_source',args(planner,scribe,bad,reviewed),1,b'selected commit differs')
    marker=historical/'tools/.release-sha256'
    marker.parent.mkdir()
    try:
        marker.write_text('0'*64+'\n')
        reject('wrong_marker',args(planner,scribe,bad),1,b'installed tools differ')
    finally:
        marker.unlink();marker.parent.rmdir()
    assert not bad.exists()
    call(*args(planner,scribe,evidence/'restored'))
    assert verify(evidence/'restored')==hashes
assert index==call('git','write-tree') and before==call('git','status','--porcelain=v1','-z','--untracked-files=all')
result=dict(scope=scope,reviewed=issuer,historical=os.environ['HISTORY'],host=actual_host,source=expected['source'],
            outputs=hashes,targets=len(expected['plan']['targets']),rollback=refused,restored=bool(refused),caller_index_unchanged=True)
(evidence/'result.json').write_text(json.dumps(result,indent=2)+'\n')
