"""Exercise the production host steps and the pinned planner in a genuinely retired checkout."""
from pathlib import Path
import hashlib, json, os, platform, shutil, subprocess, textwrap
work=Path(os.environ['GITHUB_WORKSPACE'])
rt=Path(os.environ['RUNNER_TEMP'])
old=work/'previous'
candidate=work/'benchmark-candidate'
controller=work/'controller'
scope=int(os.environ['CASE'])
host=os.environ['HOST']
historical=os.environ['HISTORY']
fixtures=controller/'.github/fixtures/benchmark-plan'
def command(*args,cwd=work,env=None):
    return subprocess.check_output([str(v) for v in args],cwd=cwd,env=env)
def git(root,*args):
    return command('git',*args,cwd=root)
assert git(candidate,'rev-parse','HEAD').decode().strip()==host
assert git(old,'rev-parse','HEAD').decode().strip()==historical
workflow=git(candidate,'show',host+':.github/workflows/ci-scoped-report-benchmark.yml').decode()
def body(name):
    start=workflow.index('      - name: '+name+'\n')
    end=workflow.find('\n      - ',start+1)
    step=workflow[start:end if end>=0 else None]
    raw=step.split('        run: ',1)[1]
    if raw.startswith('|\n'):
        return textwrap.dedent(raw.split('\n',1)[1]).strip()
    return raw.strip().strip("'")
keys=('changed','roots','documents','targets')
expected,=[r for r in json.loads((fixtures/'expected.json').read_bytes())['rows'] if r['scope']==scope]
retired=git(candidate,'-c','core.sparseCheckout=false','rm','--sparse','--','Meta/tools-release.json')
git(candidate,'-c','user.name=Benchmark','-c','user.email=benchmark@invalid','commit','-qm','Retire the candidate aggregate lock')
selected=git(candidate,'rev-parse','HEAD').decode().strip()
assert git(candidate,'diff','--name-only',host,selected).decode().splitlines()==['Meta/tools-release.json']
control=rt/'benchmark-controller'
control.mkdir()
for profile in ['Meta/benchmark-producer-inputs/mise.toml','Meta/local-ci-paths/mise.toml']:
    dest=control/profile;dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_bytes(git(candidate,'show',host+':'+profile))
env=os.environ|dict(MISE_CEILING_PATHS=str(rt),MISE_TRUSTED_CONFIG_PATHS=str(rt),MISE_ACTIVATE_AGGRESSIVE='1',
                    CANDIDATE_SHA=selected,REQUESTED_SHA='',HISTORICAL_HEAD=historical,SCOPE=str(scope),GITHUB_WORKSPACE=str(old))
ci=command('mise','-C',control/'Meta/local-ci-paths','exec','http:chrono-ci','--','which','chrono-ci',env=env).decode().strip()
env['BENCHMARK_CHRONO_CI']=ci
def execute(name,repo,check=True):
    return subprocess.run(['bash','-euo','pipefail','-c',body(name)],cwd=repo,env=env,check=check)
execute('Retain the candidate tools pin and input manifests',work)
execute('Capture the historical content changes for the ordinary plan',old)
execute('Apply the selected benchmark inputs',old)
assert not (rt/'benchmark-candidate/Meta/tools-release.json').exists()
plan='Plan the ordinary comparison with the published Scribe'
def compare():
    result=rt/'bench'
    actual=json.loads((result/'plan.json').read_bytes())
    assert actual==dict(targets=expected['targets'],programs=[],paths=expected['documents'],definitions=expected['definitions'],base=expected['base'])
    for key in keys:
        assert hashlib.sha256((result/key).read_bytes()).hexdigest()==expected['outputs'][key],key
    for name in ['tools','build/tools-releases','Meta/tools-release.json']:
        assert not (old/name).exists(),name
execute(plan,old);compare()
binding=old/'Meta/ReportProducers/lean-managed-project.json'
good=binding.read_bytes()
corrupt=json.loads(good);corrupt['provenance_sha256']='0'*64
binding.write_text(json.dumps(corrupt)+'\n')
bad=execute(plan,old,False);assert bad.returncode
binding.write_bytes(good);execute(plan,old);compare()
pinned=control/'Meta/benchmark-producer-inputs/mise.toml'
good_pin=pinned.read_bytes()
pinned.write_bytes((fixtures/'previous.toml').read_bytes())
rollback=execute(plan,old,False);assert rollback.returncode
pinned.write_bytes(good_pin);execute(plan,old);compare()
assert len((rt/'bench/producer-paths').read_text().splitlines())==expected['source_files']
(work/'results.json').write_text(json.dumps(dict(scope=scope,host=host,retired=selected,historical=historical,system=platform.system(),machine=platform.machine(),targets=len(expected['targets']),outputs=expected['outputs'],restored=True,rollback=rollback.returncode,withdrawn=bad.returncode,source_files=expected['source_files']),indent=2)+'\n')
