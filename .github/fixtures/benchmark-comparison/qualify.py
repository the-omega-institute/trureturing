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
fixtures=controller/'.github/fixtures/benchmark-comparison'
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
operation='Bind the ordinary candidate and its comparison base'
bench=rt/'bench'
original_plan=(bench/'plan.json').read_bytes()
filemap=old/'Meta/FILEMAP.toml'
mode=filemap.stat().st_mode
filemap.chmod(mode ^ 0o111)
withdrawn=execute(operation,old,False)
assert withdrawn.returncode and (bench/'plan.json').read_bytes()==original_plan
filemap.chmod(mode)
pinned=control/'Meta/benchmark-producer-inputs/mise.toml'
good=pinned.read_bytes()
pinned.write_bytes((fixtures/'previous.toml').read_bytes())
rollback=execute(operation,old,False)
assert rollback.returncode and (bench/'plan.json').read_bytes()==original_plan
pinned.write_bytes(good)
execute(operation,old)
result=json.loads((bench/'comparison.json').read_bytes())
assert result['candidate_sha']==selected and result['historical_head']==historical and result['candidate_lock']=='retired'
assert result['historical_base']==expected['base'] and result['manifest_sha256']==expected['outputs']
assert result['paired_filemap_sha256']==hashlib.sha256(filemap.read_bytes()).hexdigest()
assert not git(old,'ls-tree',result['paired_head_tree'],'Meta/tools-release.json')
assert not git(old,'ls-tree',result['paired_base'],'Meta/tools-release.json')
raw=['diff-tree','--no-commit-id','--raw','--no-abbrev','--no-renames','-r','-z']
changes=git(old,*raw,expected['base'],historical)
assert changes and changes==git(old,*raw,result['paired_base'],result['paired_head_tree'])
assert hashlib.sha256(changes).hexdigest()==result['raw_delta_sha256']
git(old,'restore','--source=HEAD','--','Meta/tools-release.json','Meta/FILEMAP.toml','lean-report-inputs.json')
paths=bench/'producer-paths'
assert len(paths.read_text().splitlines())==expected['source_files']
git(old,'--literal-pathspecs','restore','--source=HEAD','--staged','--worktree','--pathspec-from-file='+str(paths))
assert git(old,'write-tree')==git(old,'rev-parse','HEAD^{tree}') and not git(old,'diff','--name-only','HEAD')
(work/'results.json').write_text(json.dumps(dict(scope=scope,host=host,retired=selected,historical=historical,system=platform.system(),machine=platform.machine(),binding=result,restored=True,rollback=rollback.returncode,withdrawn=withdrawn.returncode),indent=2)+'\n')
