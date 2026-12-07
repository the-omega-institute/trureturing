"""Compare the released Rust seed to the original on one prepared checkout."""
from pathlib import Path
import hashlib,json,os,runpy,shutil,subprocess,sys,tempfile
root=Path.cwd()
area=Path(os.environ['RUNNER_TEMP'])/'bench'
control=area.parent/'benchmark-controller'
fixtures=area.parent/'reviewed-seed-fixtures'
profile=control/'Meta/benchmark-reviewed-reference-seed/mise.toml'
saved=profile.read_bytes()
previous=(fixtures/'previous.toml').read_bytes()
comparison=json.loads((area/'comparison.json').read_bytes())
scope=os.environ['SCOPE']
pin=json.loads((root/'Meta/tools-release.json').read_bytes())
expected=json.loads((fixtures/'candidates.json').read_bytes())[os.environ['CANDIDATE_SHA']]
assert pin['source_sha']==expected['source_sha'] and pin['sha256']==expected['sha256']
assert comparison['candidate_sha']==os.environ['CANDIDATE_SHA'] and comparison['historical_head']==subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
def digest(file):
 with file.open('rb') as data:return hashlib.file_digest(data,'sha256').hexdigest()
def seed(config=profile):
 env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(config.parent),MISE_CEILING_PATHS=str(control))
 path=subprocess.check_output(['mise','-C',str(config.parent),'exec','http:trureturing-compiler-cache','--','which','trureturing-reference-seed'],env=env,text=True).strip()
 return Path(path).resolve(strict=True)
def run(args,code,reason=None):
 p=subprocess.run(list(map(str,args)),cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 if p.returncode!=code or reason is not None and reason not in p.stdout:
  sys.stderr.buffer.write(p.stdout[-8192:]);raise RuntimeError(f'{args[0]} returned {p.returncode}')
 return p.stdout
def tree(p):return {str(q.relative_to(p)):digest(q) for q in p.rglob('*') if q.is_file()}
def delta(first,second):
 return {n:[first.get(n),second.get(n)] for n in sorted(first.keys()|second.keys()) if first.get(n)!=second.get(n)}
def capture(label):
 return json.loads((area.parent/('make-local-'+label+'.json')).read_bytes())
def sample(p):
 if not p.is_file(): return None
 row={'bytes':p.stat().st_size,'sha256':digest(p)}
 if row['bytes']<=65536:
  try:row['json']=json.loads(p.read_bytes())
  except (UnicodeDecodeError,ValueError):pass
 return row
def ident(area):
 return {n:digest(area/n) for n in ('reference.json','compiled.json','remote.sha256','partial.sha256','remote/index.json','remote/report.tar.gz','partial/index.json','partial/report.tar.gz')}
new=ident(area)
real=seed();local=tree(area/'local')
source=profile.read_text().splitlines()[0]
marker=root/'tools/.release-sha256';original=marker.read_bytes()
with tempfile.TemporaryDirectory(dir=area.parent) as tmp:
 other=Path(tmp);shutil.copyfile(area/'targets',other/'targets')
 workspace_test=None
 if profile.parent.name=='benchmark-reviewed-reference-seed':
  sibling=control/'Meta'/'benchmark-reference-seed'/'mise.toml'
  installed=sibling.is_file()
  if not installed:
   sibling=other/'workspace-release'/'mise.toml';sibling.parent.mkdir()
   sibling.write_bytes(previous)
  original_workspace=sibling.read_bytes()
  original_program=seed(sibling)
  missing=other/'missing'
  operands=['seed-workspace',missing,missing,'218',missing,missing,missing]
  run([original_program,*operands],1,b'No such file or directory')
  try:
   sibling.write_bytes((fixtures/'earlier-workspace.toml').read_bytes())
   withdrawn=seed(sibling)
   assert withdrawn!=original_program and seed()==real and profile.read_bytes()==saved
   run([withdrawn,*operands],1,b'usage: trureturing-reference-seed')
  finally:sibling.write_bytes(original_workspace)
  assert seed(sibling)==original_program and seed()==real
  workspace_test=dict(basis='installed host profile' if installed else 'released workspace profile in an isolated directory',
                      selected=original_workspace.decode().splitlines()[0],withdrawn=(fixtures/'earlier-workspace.toml').read_text().splitlines()[0],
                      workspace_binary=digest(original_program),withdrawn_binary=digest(withdrawn),reviewed_binary=digest(real))
 try:
  profile.write_bytes(previous)
  old=seed()
  assert old!=real
  if workspace_test is not None:
   assert seed(sibling)==original_program and sibling.read_bytes()==original_workspace
   run([original_program,*operands],1,b'No such file or directory')
  run([old,'reviewed-seed',root,other,scope],1,b'usage: trureturing-reference-seed')
 finally:profile.write_bytes(saved)
 assert seed()==real and not (other/'reference.json').exists()
 try:
  marker.write_text('0'*64+'\n')
  run([real,'reviewed-seed',root,other,scope],1,b'installed tools differ from pin')
  run([sys.executable,'-B','tools/benchmarks/scoped_report.py','seed','--area',other,'--scope',scope],1,b'installed tools differ from pin')
 finally: marker.write_bytes(original)
 assert not (other/'reference.json').exists()
 subprocess.run([sys.executable,'-B','tools/benchmarks/scoped_report.py','seed','--area',str(other),'--scope',scope],cwd=root,check=True,env=dict(os.environ,REVIEWED_SEED_CAPTURE='archive'))
 baseline=ident(other)
 assert new==baseline, {name:[v,baseline[name]] for name,v in new.items() if v!=baseline[name]}
 archived_local=tree(other/'local')
 component_make=capture('component')
 archive_make=capture('archive')
 cross=delta(local,archived_local)
 component_diff=delta(component_make,local)
 archive_diff=delta(archive_make,archived_local)
 detail=dict(candidate=os.environ['CANDIDATE_SHA'],component_make_files=len(component_make),archive_make_files=len(archive_make),
             component_copy_differences=component_diff,archive_copy_differences=archive_diff,
             independent_make_differences=delta(component_make,archive_make),local_differences=cross,
             examples={n:{'component':sample(area/'local'/n),'archive':sample(other/'local'/n)} for n in list(cross)[:4]})
 (area/'reviewed-seed-local-differences.json').write_text(json.dumps(detail,indent=2)+'\n')
 assert not component_diff and not archive_diff, {k:list(v)[:10] for k,v in [('component',component_diff),('archive',archive_diff)]}
 assert local.keys()==archived_local.keys() and cross==detail['independent_make_differences']
 assert all('/' in n for n in cross), 'module report outputs diverged between the Make invocations'
 # Exercise the archived benchmark itself with the installed component's cached data.
 evidence=other/'trial-evidence';evidence.mkdir()
 os.environ.pop('REVIEWED_SEED_CAPTURE',None)
 benchmark=runpy.run_path('tools/benchmarks/scoped_report.py')
 benchmark['trial'](area,int(scope),0,'local','lake',1,evidence)
 trial=json.loads(next(evidence.glob('*.json')).read_bytes())
 assert trial['extracted']==[] and trial['compiled_modules']==0 and trial['outputs']==json.loads((area/'reference.json').read_bytes())['outputs']
 ref=json.loads((area/'reference.json').read_bytes())
 omitted=json.loads(run([real,'audit-pair',scope,area/'remote',area/'partial',(area/'remote.sha256').read_text(),(area/'partial.sha256').read_text()],0))
 assert len(ref['names'])==int(scope) and ref['omitted']==omitted and len(omitted)==(19 if scope=='373' else 11)
 result=dict(candidate=os.environ['CANDIDATE_SHA'],historical=comparison['historical_head'],scope=int(scope),original_pin=pin,component=source,runner=os.environ['RUNNER_OS'],head=os.environ['GITHUB_SHA'],
             workspace_roundtrip=workspace_test,baseline_hashes=baseline,component_hashes=new,local_files=len(local),make_files=len(component_make),different_between_make_invocations=len(cross),local_trial=trial,members=len(ref['names']),omitted=omitted,rollback=previous.decode().splitlines()[0],marker_refusal=True,restored=profile.read_bytes()==saved)
 (area/'reviewed-seed-result.json').write_text(json.dumps(result,indent=2)+'\n')
