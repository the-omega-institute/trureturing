"""Run the real host steps on the three recorded historical checkouts."""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import textwrap
import tomllib

root=Path(os.environ['GITHUB_WORKSPACE'])
temp=Path(os.environ['RUNNER_TEMP'])
controller=root/'controller'
host=root/'historical'
out=root/'reference-evidence'
out.mkdir()
area=temp/'bench'
fixture=Path(__file__).resolve().parent
expected,=[row for row in json.loads((fixture/'accepted.json').read_bytes())['rows'] if row['scope']==int(os.environ['SCOPE'])]
workflow=(controller/'.github/workflows/ci-scoped-report-benchmark.yml').read_text()
env=os.environ | dict(GITHUB_WORKSPACE=str(host),CANDIDATE_SHA=os.environ['GITHUB_SHA'],REQUESTED_SHA='',HISTORICAL_HEAD=expected['head'],
    MISE_CEILING_PATHS=str(temp),MISE_ACTIVATE_AGGRESSIVE='1',MISE_TRUSTED_CONFIG_PATHS=f'{temp}:{root}',
    LEAN_NUM_THREADS='1',FULL_BUILD='0',STRATALINT_ACCEPT_COLD_BUILD='1',LAKE_ARTIFACT_CACHE='false',
    MSBUILDDISABLENODEREUSE='1',DOTNET_CLI_USE_MSBUILD_SERVER='0',UseSharedCompilation='false',GITHUB_ENV=str(temp/'seed-env'))
def call(*args,cwd=host):
    return subprocess.check_output([str(x) for x in args],cwd=cwd,env=env,text=True).strip()
def step(name,cwd=host,expected_failure=None):
    segment=workflow.split('      - name: '+name+'\n',1)[1].split('\n      - ',1)[0].split('        run: ',1)[1]
    script=textwrap.dedent(segment[2:]) if segment.startswith('|\n') else segment.strip().strip("'")
    log=out/(('withdrawn-' if expected_failure else '')+name.replace(' ','-')+'.log')
    with log.open('wb') as stream:
        r=subprocess.run(['bash','-e','-o','pipefail','-c',script],cwd=cwd,env=env,stdout=stream,stderr=subprocess.STDOUT)
    if expected_failure:
        assert r.returncode and expected_failure in log.read_text(),log
    else:r.check_returncode()
def no_aggregate():
    assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
assert call('git','rev-parse','HEAD',cwd=controller)==env['CANDIDATE_SHA']
assert not call('git','ls-tree','HEAD','Meta/tools-release.json',cwd=controller)
assert call('git','rev-parse','HEAD')==expected['head']
assert call('git','rev-parse','HEAD^1')==expected['base']
(root/'benchmark-candidate').symlink_to(controller)
(temp/'benchmark-controller').symlink_to(controller)
env['BENCHMARK_CHRONO_CI']=call('mise','-C',controller/'Meta/local-ci-paths','exec','http:chrono-ci','--','which','chrono-ci')
step('Retain the candidate tools pin and input manifests',root)
capture_steps = ('Capture the historical content changes for the ordinary plan',
                 'Capture the historical changes for benchmark planning')
capture, = [name for name in capture_steps if '      - name: '+name+'\n' in workflow]
step(capture)
step('Apply the selected benchmark inputs')
step('Plan the ordinary comparison with the published Scribe')
bind_step='Bind the ordinary candidate and its comparison base'
if '      - name: '+bind_step+'\n' in workflow:
    step(bind_step)
else:
    comparison=controller/'Meta/benchmark-reference-comparison'
    call('mise','-C',comparison,'exec','http:trureturing-benchmark-producer-inputs','--','trureturing-benchmark-producer-inputs','bind-comparison',temp/'benchmark-candidate',env['CANDIDATE_SHA'],host,expected['head'],area,env['BENCHMARK_CHRONO_CI'],env['CANDIDATE_SHA'],'ordinary')
assert json.loads((area/'comparison.json').read_text())['candidate_lock']=='retired'
no_aggregate()
step('Install the independently released preparation workspace and driver')
for line in Path(env['GITHUB_ENV']).read_text().splitlines():
    key,val=line.split('=',1);env[key]=val
step('Install the pinned Lean toolchain')
env['PATH']=os.pathsep.join(Path(env['GITHUB_PATH']).read_text().splitlines()+[env['PATH']])
dependency=controller/'Meta/publication-dependency-cache'
dependency_binary=Path(call('mise','-C',dependency,'exec','http:trureturing-dependency-cache','--','which','trureturing-dependency-cache'))
assert dependency_binary.is_absolute() and os.access(dependency_binary,os.X_OK)
env.update(BENCHMARK_DEPENDENCY_BIN=str(dependency_binary.parent),DEPENDENCY_KEY='',DEPENDENCY_OUTCOME='',REQUESTED_CANDIDATE='')
cache_profile=controller/'Meta/benchmark-lake-seed'
if (cache_profile/'mise.toml').is_file():
    cache_tool,=tomllib.loads((cache_profile/'mise.toml').read_text())['tools']
    call('mise','-C',cache_profile,'install',cache_tool)
    cache_binary=call('mise','-C',cache_profile,'which','trureturing-compiler-publication','--tool',cache_tool)
    assert os.path.isabs(cache_binary) and os.access(cache_binary,os.X_OK)
    env['BENCHMARK_LAKE_SEED']=cache_binary
    step('Install validated Lean dependencies and restore compiler products')
else:
    call(dependency_binary,'restore','--repository',host,'--dependency-key','','--dependency-outcome','')
    issued=controller/'Meta/benchmark-reference-seed'
    cache_tool='http:trureturing-compiler-cache'
    cache_binary=call('mise','-C',issued,'exec',cache_tool,'--','which','trureturing-compiler-publication')
    reader=Path(env['BENCHMARK_PREPARE_WORKSPACE']).parent/'managed/StrataLint.Lean.dll'
    assert os.path.isabs(cache_binary) and os.access(cache_binary,os.X_OK) and reader.is_file()
    with (out/'Restore-registered-Lake-compiler-inputs.log').open('wb') as log:
        subprocess.run([cache_binary,'restore-lake-seed','--repository',host,'--targets-file',area/'targets','--utility-reader',reader],
                       cwd=host,env=env,check=True,stdout=log,stderr=subprocess.STDOUT)
step('Prepare shared compiler inputs and time the candidate report additions')
no_aggregate()
assert (area/'report-prepare.json').is_file()
prepared_config=area/'prepared-lake-config'
trace_files=sorted(p for p in prepared_config.rglob('*.olean.trace') if p.is_file())
config_oleans=sorted(p for p in prepared_config.rglob('*.olean') if p.is_file())
assert trace_files and config_oleans
(out/'prepared-config.json').write_text(json.dumps({str(p.relative_to(prepared_config)):hashlib.sha256(p.read_bytes()).hexdigest() for p in trace_files+config_oleans},indent=2)+'\n')
profile=controller/'Meta/benchmark-reference-seed/mise.toml'
installed=profile.read_bytes()
previous=(fixture/'previous.toml').read_bytes()
workspace_entry='"$seed" seed-workspace ' in workflow
if workspace_entry:
    assert previous.splitlines()[0]!=installed.splitlines()[0]
    refusal='reference seed: usage: trureturing-reference-seed seed REPOSITORY AREA SCOPE WORKSPACE INSPECTOR'
else:
    refusal='trureturing-reference-seed'
try:
    profile.write_bytes(previous)
    step('Produce and validate immutable reference shards',expected_failure=refusal)
finally:profile.write_bytes(installed)
assert not (area/'reference.json').exists()
step('Produce and validate immutable reference shards')
no_aggregate()
seed=call('mise','-C',profile.parent,'which','trureturing-reference-seed','--tool','http:trureturing-compiler-cache')
evidence=json.loads(call(sys.executable,'-IB',fixture/'verify-hosted.py',area,host,fixture/'accepted.json',seed,expected['scope']))
if expected['scope']==218:
    comparison=json.loads((area/'comparison.json').read_bytes())
    oid=comparison['paired_base']
    commit=subprocess.check_output(['git','cat-file','commit',oid],cwd=host)
    actual=subprocess.check_output(['git','hash-object','-t','commit','--stdin'],cwd=host,input=commit).decode().strip()
    assert actual==oid and call('git','rev-parse',oid+'^1')==expected['base']
    (out/'paired-base.commit').write_bytes(commit)
    files=['reference.json','comparison.json','plan.json','changed','roots','documents','targets']
    files.extend('reference/scoped-lean-report.json'+suffix for suffix in ('','.sha256','.input.attestation','.provenance.json','.materials.zip'))
    for name in files:
        target=out/name
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(area/name,target)
for scenario in ('remote','partial'):
    shutil.copytree(area/scenario,out/scenario)
    shutil.copyfile(area/(scenario+'.sha256'),out/(scenario+'.sha256'))
shutil.copyfile(area/'report-prepare.json',out/'report-prepare.json')
evidence.update(system=platform.system(),machine=platform.machine(),head=env['CANDIDATE_SHA'],previous_rejected=True,restored=True)
evidence.update(previous_seed=previous.splitlines()[0].decode().removeprefix('# Source '),
                restored_seed=profile.read_bytes().splitlines()[0].decode().removeprefix('# Source '),refusal=refusal)
(out/'summary.json').write_text(json.dumps(evidence,indent=2)+'\n')
