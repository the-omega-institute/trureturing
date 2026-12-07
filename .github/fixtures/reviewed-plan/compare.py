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
key = 'http:trureturing-compiled-judge-runtime'
exe = 'trureturing-compiled-judge-runtime'
version = '0.0.0-historical.' + claims['source'][:12]
selector = historical/'.config/mise/conf.d/compiled-judge-runtime.toml'
selector.write_text(f'[tools."{key}"]\nversion = "{version}"\nbin_path = "."\n')
run('mise', '-C', historical, 'link', key+'@'+version, runtime)
def resolve_runtime(root):
    return Path(run('mise','-q','-C',root,'exec',key,'--','/bin/sh','-c',
                    'command -v trureturing-compiled-judge-runtime').decode().strip())
selected = resolve_runtime(historical)
assert selected.resolve() == (runtime/exe).resolve(), (selected, runtime)
workspace = resolve_runtime(historical/'Meta/frozen-workspace')
assert workspace.resolve() != selected.resolve()
def verify_contents(directory):
    inspected = []
    for name,row in sorted(claims['files'].items()):
        member = directory/name
        mode = '100755' if member.stat().st_mode & 0o100 else '100644'
        digest = hashlib.sha256(member.read_bytes()).hexdigest()
        assert (mode,digest) == (row['mode'],row['sha256']), name
        inspected.append(f'{name}\0{mode}\0{digest}\n')
    assert len(inspected)==17
    return hashlib.sha256(''.join(inspected).encode()).hexdigest()
declaration = json.loads(run('git','show',':Meta/ReportProducers/inspector-report-inputs.json'))
assert verify_contents(selected.parent) == declaration['files_sha256'] == claims['files_sha256']
assert hashlib.sha256((selected.parent/'runtime-files.txt').read_bytes()).hexdigest()==declaration['manifest_sha256']
assert not any((historical/n).exists() for n in ('tools','Meta/tools-release.json','build/tools-releases'))
evidence = dict(source=claims['source'],file_count=len(observed),scope=scope,
                executable=str(selected.resolve()),workspace=str(workspace.resolve()),
                managed_profile=selector.read_text(),files_sha256=declaration['files_sha256'],
                manifest_sha256=declaration['manifest_sha256'])
(output/'historical-inputs.json').write_text(json.dumps(evidence,indent=2)+'\n')
print('Scribe resolved the checked historical input binding',declaration['files_sha256'],flush=True)
manifest = historical/'lean-report-inputs.json'
original_registration = json.loads(manifest.read_bytes())
deployed_registration = json.loads((baseline/'lean-report-inputs.json').read_bytes())
assert run('git','show',os.environ['HOST']+':lean-report-inputs.json',cwd=baseline) == (baseline/'lean-report-inputs.json').read_bytes()
effective = json.loads(manifest.read_bytes())
# Use the installed owners' published bindings around the reviewed Inspector selection.
historical_scope = original_registration['producer_scopes']['lean-report']['include']
def inspector(rule):
    return rule['pattern'].startswith('tools/lean-inspector/')
members = [r for r in historical_scope if inspector(r)]
assert len(members)==len(claims['files']) and all(not r['optional'] for r in members)
assert {r['pattern'] for r in members}==set(claims['files'])
deployed_scopes = deployed_registration['producer_scopes']
effective['producer_scopes'] = dict(deployed_scopes)
rules = deployed_scopes['lean-report']['include']
effective['producer_scopes']['lean-report'] = dict(deployed_scopes['lean-report'],include=[r for r in rules if not inspector(r)]+members)
assert original_registration['report_modules']==deployed_registration['report_modules']
assert original_registration['inspector_sources']==deployed_registration['inspector_sources']
manifest.write_text(json.dumps(effective,indent=2)+'\n')
run('git','add','--',manifest)
(output/'installed-producer-registrations.json').write_text(json.dumps(dict(host=os.environ['HOST'],
    reviewed=issuer,preserved_inspector=[r['pattern'] for r in members],original_sha256=hashlib.sha256((reviewed/'lean-report-inputs.json').read_bytes()).hexdigest(),
    effective_sha256=hashlib.sha256(manifest.read_bytes()).hexdigest()),indent=2)+'\n')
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
result['host'] = os.environ['HOST']
result['binding'] = claims['files_sha256']
if scope=='218' and issuer.startswith('4f11a022'):
    selector_data=selector.read_bytes()
    original_selector=(profile/'mise.toml').read_bytes()
    assert selector_data!=original_selector
    selector.write_bytes(original_selector)
    try:
        withdrawn=resolve_runtime(historical)
        assert withdrawn.resolve()!=selected.resolve()
        refused=subprocess.run([planner,'plan',scope,changed,scribe,output/'withdrawn'],cwd=historical,env=env,capture_output=True)
        assert refused.returncode==2 and b'inspector report input checksum does not match' in refused.stderr,refused.stderr[-1500:]
        assert not (output/'withdrawn/plan.json').exists()
    finally:
        selector.write_bytes(selector_data)
    assert resolve_runtime(historical).resolve()==selected.resolve()
    run(planner,'plan',scope,changed,scribe,output/'restored')
    assert compare(output/'restored')==hashes
    result['withdrawal_exit']=refused.returncode
    result['restored']=True
(output/'result.json').write_text(json.dumps(result,indent=2)+'\n')
