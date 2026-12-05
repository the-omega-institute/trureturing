"""Run the candidate workflow line, source selection and rollback on each physical ARM host."""
import hashlib, json, os, platform, subprocess, sys, tomllib
from pathlib import Path
work=Path(os.environ['GITHUB_WORKSPACE']);candidate=work/'candidate';historical=work/'historical'
controller=work/'controller';bench=Path(os.environ['RUNNER_TEMP'])/'bench';bench.mkdir(exist_ok=True)
ref=os.environ['HOST_HEAD'];past=os.environ['HISTORICAL_HEAD']
def run(*args,cwd=historical,**opt):return subprocess.check_output([str(a) for a in args],cwd=cwd,**opt)
def git(repo,*args,**opt):return run('git','-C',repo,*args,**opt)
workflow=git(candidate,'show',ref+':.github/workflows/ci-scoped-report-benchmark.yml').decode()
start=workflow.index('            mise -C "$RUNNER_TEMP/benchmark-controller/Meta/benchmark-producer-inputs"')
end=workflow.index('          fi\n',start);line=workflow[start:end].strip()
env=os.environ|dict(CANDIDATE_SHA=ref,HISTORICAL_HEAD=past,GITHUB_WORKSPACE=str(historical))
tmp=Path(env['RUNNER_TEMP']);(tmp/'benchmark-controller').symlink_to(candidate);(tmp/'benchmark-candidate').symlink_to(candidate)
assert git(candidate,'rev-parse','HEAD').decode().strip()==ref
assert git(historical,'rev-parse','HEAD').decode().strip()==past
def clean():
 for repo in [candidate,historical]:
  assert not (repo/'tools').exists() and not (repo/'build/tools-releases').exists()
def call_native():
 return subprocess.run(['bash','-euo','pipefail','-c',line],cwd=historical,env=env,check=True)
def frozen():
 return {n:hashlib.sha256((historical/n).read_bytes()).hexdigest() for n in (bench/'producer-paths').read_text().splitlines()}
(historical/'Meta').mkdir(exist_ok=True)
raw=git(candidate,'show',ref+':Meta/FILEMAP.toml')
raw_old=git(historical,'show',past+':Meta/FILEMAP.toml')
(historical/'Meta/FILEMAP.toml').write_bytes(raw)
clean();call_native();result=frozen();assert result
actual=(historical/'Meta/FILEMAP.toml').read_bytes()
retired_paths={'.github/scripts/omega-current-products.py','.github/scripts/test-verify-omegamath-release.py'}
def rows(data):return {row['pattern']:row for row in tomllib.loads(data.decode())['files']}
before,after,original=map(rows,[raw,actual,raw_old])
assert set(after)==set(before)|retired_paths and retired_paths.isdisjoint(before)
assert {p:after[p] for p in retired_paths}=={p:original[p] for p in retired_paths}
assert {p:after[p] for p in before}==before
assert b''.join(row for row in actual.splitlines(keepends=True) if not any(('"'+p+'"').encode() in row for p in retired_paths))==raw
pin_path=candidate/'Meta/benchmark-producer-inputs/mise.toml'
release=pin_path.read_bytes()
pin_path.write_bytes((controller/'.github/fixtures/benchmark-producer-inputs/previous.toml').read_bytes())
old_run=subprocess.run(['bash','-euo','pipefail','-c',line],cwd=historical,env=env,capture_output=True)
assert old_run.returncode!=0,old_run
pin_path.write_bytes(release);call_native()
assert (historical/'Meta/FILEMAP.toml').read_bytes()==actual
assert (bench/'paired-FILEMAP.toml').read_bytes()==actual
staged=git(historical,'write-tree').strip()
for path in result:
 assert git(historical,'rev-parse',':'+path)==git(candidate,'rev-parse',ref+':'+path)
assert (bench/'producer-paths').read_bytes()==''.join(f'{n}\n' for n in sorted(result)).encode()
clean()
# The original issuer selector works against the complete released sources and declarations.
run('git','sparse-checkout','disable',cwd=candidate);run('make','install-tools',cwd=candidate)
select=candidate/'.config/mise/conf.d';tool='http:trureturing-lean-report'
env_i=env|dict(MISE_OVERRIDE_CONFIG_FILENAMES='lean-inspector.toml',MISE_CEILING_PATHS=str(select.parent),MISE_TRUSTED_CONFIG_PATHS=str(select/'lean-inspector.toml'))
run('mise','-C',select,'install',tool,cwd=candidate,env=env_i)
pkg=Path(run('mise','-C',select,'where',tool,cwd=candidate,env=env_i,text=True).strip())
full=run(sys.executable,'-I','-B',pkg/'tools/scripts/report/lean-report-selection.py','scribe-producer-paths','--repository',candidate,cwd=candidate,text=True).splitlines()
def names(repo):return set(git(repo,'ls-tree','-r','-z','--name-only','HEAD').decode().split('\0'))
old=names(historical);selected=names(candidate)
content=('Blueprint/','D5/','Golden/Frozen/state/','Library/','Problems/','Reg/')
controls={'Meta/tools-release.json','Meta/FILEMAP.toml','lean-report-inputs.json'}
expected=sorted(n for n in full if n in selected and n not in old and n not in controls and not n.startswith(content))
assert expected==list(result),(expected,list(result))
for path in expected:assert (historical/path).read_bytes()==(candidate/path).read_bytes()
run('git','--literal-pathspecs','restore','--source=HEAD','--staged','--worktree','--pathspec-from-file='+str(bench/'producer-paths'))
assert git(historical,'write-tree')==git(historical,'rev-parse','HEAD^{tree}')
assert all(not (historical/n).exists() for n in expected)
call_native();assert frozen()==result and git(historical,'write-tree').strip()==staged
pin=git(candidate,'show',ref+':Meta/benchmark-producer-inputs/mise.toml')
print(json.dumps(dict(platform=platform.system(),machine=platform.machine(),head=ref,historical=past,scope=len(expected))))
(work/'receipt.json').write_text(json.dumps(dict(head=ref,historical=past,machine=platform.machine(),system=platform.system(),
 paths=result,original_scope=len(full),candidate_filemap_sha256=hashlib.sha256(raw).hexdigest(),effective_filemap_sha256=hashlib.sha256(actual).hexdigest(),retired=sorted(retired_paths),old_component_exit=old_run.returncode,release_pin_sha256=hashlib.sha256(pin).hexdigest(),rollback=True,restoration=True),indent=2)+'\n')
