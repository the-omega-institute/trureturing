"""Exercise the released plan against an archived original and the two real input layouts."""
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

ws = Path(os.environ['GITHUB_WORKSPACE'])
temp = Path(os.environ['RUNNER_TEMP'])
historical = ws/'historical'
reviewed = ws/'reviewed'
controller = ws/'controller'
baseline = ws/'host'
fixture = controller/'.github/fixtures/reviewed-plan'
scope = os.environ['SCOPE']
history = os.environ['HISTORY']
issuer = os.environ['REVIEWED']
layout = os.environ['LAYOUT']
output = ws/'evidence'
output.mkdir()
env = os.environ | {'MISE_ACTIVATE_AGGRESSIVE':'1','MISE_CEILING_PATHS':str(ws.parent),
                    'MISE_TRUSTED_CONFIG_PATHS':str(ws)+os.pathsep+str(temp),'SCRIBE_DOTNET':shutil.which('dotnet')}

def run(*args, cwd=historical):
    return subprocess.check_output(list(map(str,args)), cwd=cwd,env=env)

def binary(profile, key, exe):
    return run('mise','-C',baseline/profile,'exec','http:'+key,'--','which',exe).decode().strip()

inputs = json.loads((fixture/'archive.json').read_bytes())[issuer][scope]
assert run('git','rev-parse','HEAD').decode().strip()==history
assert run('git','rev-parse','HEAD',cwd=reviewed).decode().strip()==issuer
assert run('git','rev-parse','HEAD',cwd=baseline).decode().strip()==os.environ['HOST']
pin=json.loads((reviewed/'Meta/tools-release.json').read_bytes())
assert inputs['source']==pin['source_sha'] and inputs['release_sha256']==pin['sha256']
ci=binary('Meta/local-ci-paths','chrono-ci','chrono-ci')
scribe=binary('Meta/ci-unit-definition','trureturing-scribe-lean-inputs','trureturing-scribe')
planner=binary('Meta/benchmark-producer-inputs','trureturing-benchmark-producer-inputs','trureturing-benchmark-producer-inputs')
changed=temp/'changed'
base=run('git','rev-parse','HEAD^1').decode().strip()
assert base==inputs['plan']['base']
run(ci,'worktree-paths',base,changed)
for path in ('Meta/FILEMAP.toml','lean-report-inputs.json','Meta/tools-release.json'):
    shutil.copyfile(reviewed/path,historical/path)
if layout=='historical':
    run('make','install-tools')
    assert (historical/'tools/.release-sha256').read_text().strip()==pin['sha256']
elif layout=='retired':
    run(planner,baseline,os.environ['HOST'],historical,history)
    (historical/'Meta/tools-release.json').unlink()
    assert not any((historical/path).exists() for path in ('tools','build/tools-releases','Meta/tools-release.json'))
else:
    raise ValueError(layout)
for path in ('Meta/FILEMAP.toml','lean-report-inputs.json'):
    assert (historical/path).read_bytes()==(reviewed/path).read_bytes()
claims=json.loads((fixture/'historical-inputs.json').read_bytes())[issuer]
physical=ws/'historical-inspector'
assert run('git','rev-parse','HEAD',cwd=physical).decode().strip()==claims['source']==pin['source_sha']
profile=temp/'archive-managed-profile'
profile.mkdir()
shutil.copyfile(historical/'.config/mise/conf.d/compiled-judge-runtime.toml',profile/'mise.toml')
program=binary(profile,'trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime')
runtime=temp/'reviewed-runtime'
shutil.copytree(Path(program).parent,runtime)
listing=runtime/'runtime-files.txt'
registration=historical/'Meta/ReportProducers/inspector-report-inputs.json'
body=json.loads(registration.read_bytes())
assert hashlib.sha256(listing.read_bytes()).hexdigest()==body['manifest_sha256']
observed=[]
for name,row in sorted(claims['files'].items()):
    file=physical/name
    mode='100755' if file.stat().st_mode&0o100 else '100644'
    assert hashlib.sha256(file.read_bytes()).hexdigest()==row['sha256'] and mode==row['mode']
    assert name in listing.read_text().splitlines()
    shutil.copy2(file,runtime/name)
    observed.append(name+'\0'+mode+'\0'+row['sha256']+'\n')
assert hashlib.sha256(''.join(observed).encode()).hexdigest()==claims['files_sha256']
body['files_sha256']=claims['files_sha256']
registration.write_text(json.dumps(body)+'\n')
# This authenticated registration is an input of the published Scribe snapshot.
run('git','add','--',str(registration))
env['TRURETURING_LEAN_MANAGED_RUNTIME']=str(runtime)
shell_profile=temp/'archive-shell-profile'
shell_profile.mkdir()
shutil.copyfile(historical/'Meta/frozen-workspace/mise.toml',shell_profile/'mise.toml')
env['TRURETURING_SCRIBE_REPORT_WORKSPACE']=str(Path(binary(shell_profile,'trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime')).parent)
assert not any((historical/n).exists() for n in ('tools','Meta/tools-release.json','build/tools-releases'))
(output/'historical-inputs.json').write_text(json.dumps(dict(source=claims['source'],file_count=len(observed),
    runtime_manifest=body['manifest_sha256'],historical_binding=claims['files_sha256'],scope=scope))+'\n')
run(planner,'plan',scope,changed,scribe,output/'plan')
def compare(area):
    actual=json.loads((area/'plan.json').read_bytes())
    assert actual==inputs['plan'], (actual,inputs['plan'])
    hashes={n:hashlib.sha256((area/n).read_bytes()).hexdigest() for n in ('changed','roots','documents','targets')}
    assert hashes==inputs['outputs'], (hashes,inputs['outputs'])
    return hashes
hashes=compare(output/'plan')
result=dict(scope=scope,reviewed=issuer,layout=layout,source=pin['source_sha'],historical=history,
            archive_run=inputs['run'],outputs=hashes,targets=len(inputs['plan']['targets']))
(output/'result.json').write_text(json.dumps(result,indent=2)+'\n')
