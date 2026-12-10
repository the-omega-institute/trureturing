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
controller=root/'seed-source'
host=root/'historical'
out=root/'reference-evidence'
out.mkdir()
area=temp/'bench'
fixture=controller/'.github/fixtures/benchmark-reference'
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
# Fetch pinned external Mathlib objects before measuring the report program.
mathlib, = [p for p in json.loads((host/'lake-manifest.json').read_bytes())['packages'] if p['name']=='mathlib']
assert mathlib['rev']=='56a005855ea17e0b0958f73ec801ae140b0a1679'
mathlib_dir=host/'.lake/packages/mathlib'
# Resolve only the pinned Lake package checkout and cache executable.
call('lake','exe','cache','get','Mathlib')
assert call('git','rev-parse','HEAD',cwd=mathlib_dir)==mathlib['rev']
mathlib_root=mathlib_dir/'.lake/build/lib/lean/Mathlib'
assert (mathlib_root/'Init.olean').is_file()
assert not (host/'.lake/build/lean-inspector/producer/bin/reportWorkspace').exists()
(out/'prerequisite.json').write_text(json.dumps(dict(package='mathlib',revision=mathlib['rev'],
    cache_command=['lake','exe','cache','get','Mathlib'],report_workspace_before=False)))

step('Prepare shared compiler inputs and time the candidate report additions')
no_aggregate()
assert (area/'report-prepare.json').is_file()
prepared_config=area/'prepared-lake-config'
trace_files=sorted(p for p in prepared_config.rglob('*.olean.trace') if p.is_file())
config_oleans=sorted(p for p in prepared_config.rglob('*.olean') if p.is_file())
assert trace_files and config_oleans
(out/'prepared-config.json').write_text(json.dumps({str(p.relative_to(prepared_config)):hashlib.sha256(p.read_bytes()).hexdigest() for p in trace_files+config_oleans},indent=2)+'\n')
