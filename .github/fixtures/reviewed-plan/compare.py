"""Run the actual reviewed host steps with the selected historical asset and component rollback."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import textwrap

ws=Path(os.environ['GITHUB_WORKSPACE'])
temp=Path(os.environ['RUNNER_TEMP'])
previous=ws/'historical'
issuer=ws/'reviewed'
host=ws/'host'
fixture=ws/'controller/.github/fixtures/reviewed-plan'
out=ws/'evidence'
out.mkdir()
history=os.environ['HISTORY']
reviewed=os.environ['REVIEWED']
scope=os.environ['SCOPE']
expected=json.loads((fixture/'archive.json').read_bytes())[reviewed][scope]
def git(path,*args):
    return subprocess.check_output(['git','-C',path,*args],text=True).strip()
assert git(previous,'rev-parse','HEAD')==history
assert git(issuer,'rev-parse','HEAD')==reviewed
assert git(host,'rev-parse','HEAD')==os.environ['HOST']
flow=git(host,'show','HEAD:.github/workflows/ci-scoped-report-benchmark.yml')
def step(name):
    body=flow.split('      - name: '+name+'\n',1)[1].split('\n      - ',1)[0].split('        run: ',1)[1]
    if body.startswith('|\n'):
        return textwrap.dedent(body.split('\n',1)[1])
    return body.strip().strip("'")
plan=step('Plan the reviewed comparison with the published Scribe')
capture=step('Capture the historical changes for benchmark planning')
control=temp/'benchmark-controller'
env=os.environ | dict(MISE_ACTIVATE_AGGRESSIVE='1',MISE_TRUSTED_CONFIG_PATHS=str(temp),MISE_CEILING_PATHS=str(temp),
                      GITHUB_WORKSPACE=str(previous),SCOPE=scope)
def invoke(script,check=True):
    return subprocess.run(['bash','-euo','pipefail','-c',script],cwd=previous,env=env,check=check)
for profile in ('Meta/ci-unit-definition/mise.toml','Meta/local-ci-paths/mise.toml','Meta/benchmark-producer-inputs/mise.toml'):
    path=control/profile
    path.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(host/profile,path)
env['BENCHMARK_CHRONO_CI']=subprocess.check_output(['mise','-C',control/'Meta/local-ci-paths','exec','http:chrono-ci','--','which','chrono-ci'],env=env,text=True).strip()
invoke(capture)
for path in ('Meta/FILEMAP.toml','lean-report-inputs.json','Meta/tools-release.json'):
    shutil.copyfile(issuer/path,previous/path)
pin=json.loads((previous/'Meta/tools-release.json').read_bytes())
assert pin['source_sha']==expected['source'] and pin['sha256']==expected['release_sha256']
subprocess.run(['make','install-tools'],cwd=previous,env=env,check=True)
guard=temp/'benchmark-execution-audit'
guard.mkdir()
shutil.copyfile(fixture/'audit.py',guard/'sitecustomize.py')
log=guard/'events'
env.update(PYTHONPATH=str(guard),VERIFIED_BENCHMARK_DIRECTORY=str(previous/'tools/benchmarks'),BENCHMARK_EXECUTION_LOG=str(log))
legacy=subprocess.run(['python3','-B','tools/benchmarks/scoped_report.py','plan','--scope',scope,'--area',temp/'blocked'],cwd=previous,env=env)
assert legacy.returncode==84 and 'scoped_report.py' in log.read_text()
blocked=log.read_bytes()
area=temp/'bench'
area.mkdir()
def compare():
    invoke(plan)
    actual=json.loads((area/'plan.json').read_bytes())
    hashes={key:hashlib.sha256((area/key).read_bytes()).hexdigest() for key in expected['outputs']}
    assert actual==expected['plan'] and hashes==expected['outputs'], (actual,hashes)
    return hashes
hashes=compare()
marker=previous/'tools/.release-sha256'
marker_bytes=marker.read_bytes()
marker.write_text('0'*64+'\n')
original_env=env.copy()
original_env.pop('PYTHONPATH')
old=subprocess.run(['python3','-B','tools/benchmarks/scoped_report.py','plan','--scope',scope,'--area',str(area)],
                   cwd=previous,env=original_env,capture_output=True)
assert old.returncode==1 and b'installed tools differ from pin' in old.stderr, (old.returncode,old.stderr[-500:])
reject=invoke(plan,False)
assert reject.returncode==1, (reject.returncode, marker.read_text(), pin['sha256'])
marker.write_bytes(marker_bytes)
profile=control/'Meta/benchmark-producer-inputs/mise.toml'
good=profile.read_bytes()
profile.write_bytes((fixture/'previous.toml').read_bytes())
rollback=invoke(plan,False)
assert rollback.returncode==2, rollback.returncode
profile.write_bytes(good)
compare()
assert log.read_bytes()==blocked
data=dict(host=os.environ['HOST'],base=git(previous,'rev-parse','HEAD^1'),scope=int(scope),history=history,
          reviewed=reviewed,source=pin['source_sha'],guarded_original=blocked.decode().strip(),outputs=hashes,roots=len(expected['plan']['targets']),
          archived_marker_refusal=old.returncode,marker_refusal=reject.returncode,component_rollback=rollback.returncode,restored=True)
(out/'result.json').write_text(json.dumps(data,indent=2)+'\n')
