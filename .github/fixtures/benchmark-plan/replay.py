"""Replay the affected-input plan with the original host and released components."""
import hashlib,json,os,shutil,subprocess
from pathlib import Path
work=Path(os.environ['GITHUB_WORKSPACE']);old=work/'previous';candidate=work/'candidate';rt=Path(os.environ['RUNNER_TEMP'])
stand=rt/'standalone';before=rt/'original-plan';after=rt/'released-plan';before.mkdir();after.mkdir()
known=work/'controller/.github/fixtures/benchmark-plan';scope=int(os.environ['CASE'])
head=os.environ['HISTORY'];issuer=os.environ['ISSUER']
def run(*args,cwd=old,env=None,**kwargs):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env,**kwargs)
def git(repo,*args,**kwargs):return run('git',*args,cwd=repo,**kwargs)
def file_sha(b):return hashlib.sha256(b).hexdigest()
base=git(old,'rev-parse','HEAD^1').decode().strip();assert git(old,'rev-parse','HEAD').decode().strip()==head
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(work)+':'+str(rt),MISE_CEILING_PATHS=str(work.parent),MISE_ACTIVATE_AGGRESSIVE='1')
def binary(profile,package,exe):
 value=run('mise','-C',profile,'exec',package,'--','which',exe,env=env).decode().strip()
 assert Path(value).is_file()
 return Path(value)
ci=binary(candidate/'Meta/local-ci-paths','http:chrono-ci','chrono-ci')
projection=binary(candidate/'Meta/benchmark-producer-inputs','http:trureturing-benchmark-producer-inputs','trureturing-benchmark-producer-inputs')
git(old,'worktree','add','-q','--detach',stand,head)
run(ci,'worktree-paths',base,after/'changed',cwd=stand)
def overlay(dest,at):
 for name in ['lean-report-inputs.json','Meta/FILEMAP.toml']:
  (dest/name).write_bytes(git(candidate,'show',at+':'+name))
 paths=run(projection,candidate,at,dest,head)
 (dest/'Meta/FILEMAP.toml').write_bytes(run(projection,'paired-filemap',candidate,at,dest,head))
 return paths
paths=overlay(old,issuer)
(old/'Meta/tools-release.json').write_bytes(git(candidate,'show',issuer+':Meta/tools-release.json'))
run('make','install-tools',cwd=old);run('make','-C','tools','dotnet','DOTNET_PROJECT=tools/StrataLint.Scribe/StrataLint.Scribe.csproj',cwd=old)
run('python3','-B','tools/benchmarks/scoped_report.py','plan','--scope',scope,'--area',before,cwd=old)
# The candidate now has a real committed removal while the historical HEAD is immutable.
git(candidate,'-c','core.sparseCheckout=false','rm','--sparse','--','Meta/tools-release.json')
git(candidate,'-c','user.name=Benchmark','-c','user.email=benchmark@invalid','commit','-qm','Retire the host aggregate pin')
retired=git(candidate,'rev-parse','HEAD').decode().strip()
assert git(candidate,'diff','--name-only',issuer,retired).strip()==b'Meta/tools-release.json'
assert paths==overlay(stand,retired)
(stand/'Meta/tools-release.json').unlink()
for subject in [candidate,stand]:
 assert not any((subject/p).exists() for p in ['tools','build/tools-releases','Meta/tools-release.json'])
runtime=stand/'.config/mise/conf.d/compiled-judge-runtime.toml'
assert runtime.read_bytes()==(candidate/'.config/mise/conf.d/compiled-judge-runtime.toml').read_bytes()
# Isolate each explicit profile from the top-level checkout configuration.
for label,src in [('managed',runtime),('shells',stand/'Meta/frozen-workspace/mise.toml'),('scribe',stand/'Meta/ci-unit-definition/mise.toml')]:
 profile=rt/label;profile.mkdir();(profile/'mise.toml').write_bytes(src.read_bytes())
managed=binary(rt/'managed','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime')
shells=binary(rt/'shells','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime')
scribe=binary(rt/'scribe','http:trureturing-scribe-lean-inputs','trureturing-scribe')
env|=dict(TRURETURING_LEAN_MANAGED_RUNTIME=str(managed.parent),TRURETURING_SCRIBE_REPORT_WORKSPACE=str(shells.parent),SCRIBE_DOTNET=shutil.which('dotnet'),DOTNET_GCConserveMemory='9')
cmd=[scribe,'lean-inputs','--affected','--paths-from',after/'changed','--base',base]
actual=json.loads(run(*cmd,cwd=stand,env=env));original=json.loads((before/'plan.json').read_bytes())
assert dict(actual,base=base)==original,(actual,original)
roots=actual['targets'];assert len(roots)==(28 if scope==373 else 20) and not actual['programs']
def nul(items):return b''.join(i.encode()+b'\x00' for i in items)
(after/'roots').write_bytes(nul([t.replace('.','/')+'.lean' for t in roots]))
(after/'documents').write_bytes(nul(actual['paths']));(after/'targets').write_text(' '.join(roots)+'\n')
for n in ('changed','roots','documents','targets'):assert (before/n).read_bytes()==(after/n).read_bytes(),n
for p in [candidate,stand]:assert not any((p/name).exists() for name in ['tools','build/tools-releases','Meta/tools-release.json'])
pin=stand/'Meta/ReportProducers/lean-managed-project.json';good=pin.read_bytes();broken=json.loads(good);broken['provenance_sha256']='0'*64;pin.write_text(json.dumps(broken)+'\n')
bad=subprocess.run(cmd,cwd=stand,env=env,capture_output=True);assert bad.returncode and not bad.stdout
pin.write_bytes(good);assert json.loads(run(*cmd,cwd=stand,env=env))==actual
(work/'results.json').write_text(json.dumps(dict(scope=scope,issuer=issuer,retired=retired,head=head,base=base,source_files=len(paths.splitlines()),targets=roots,documents=actual['paths'],definitions=actual['definitions'],outputs={n:file_sha((before/n).read_bytes()) for n in ('changed','roots','documents','targets')},withdrawn=bad.returncode,restored=True),indent=2)+'\n')
