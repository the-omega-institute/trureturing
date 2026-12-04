"""Exercise the prepared verification snapshots using independent local Release storage for every arm."""
from pathlib import Path
import re, concurrent.futures, datetime, hashlib, json, os, shutil, subprocess, sys
host, clean, original_make, stage=(Path(x).resolve() for x in sys.argv[1:]); stage.mkdir(parents=True, exist_ok=True)
scripts=host/'tools/scripts/worktree'
sys.path[:0]=[str(scripts),str(host/'tools/tests/StrataLint.ScriptTests/Fixtures')]
from lean_seed_support import prepare_release_report
from lean_seed_transport_fake import FAKE_GH
from test_lean_release_volumes import VolumeReleases,run
test=VolumeReleases();test.setUp();source=test.project
test.write('D5/B.lean','import D5.A\ndef valB := valA + 5\n')
test.write('D5/S0/Tower/GoldenGapWord.lean','import D5.B\ndef word := valB + 2\n')
test.write('Trureturing.lean','import D5.S0.Tower.GoldenGapWord\n')
test.write('lakefile.toml','name="fixture"\n[[lean_lib]]\nname="Trureturing"\n[[lean_lib]]\nname="D5"\nglobs=["D5.+"]\n')
run(source,'lake','build','@fixture/+Trureturing:olean','@fixture/+D5.C:olean')
for name in ['Reg','tools/lean-inspector-reg','tools/lean-inspector-interface']:
 with (source/name/'lakefile.toml').open('a') as f:f.write('defaultTargets=[]\nlean_lib=[]\n')
test.write('tools/lean-inspector/lakefile.toml','name="leanInspector"\nlean_lib=[]\n')
test.write('lake-manifest.json',(host/'lake-manifest.json').read_text())
test.write('.gitignore','.lake/\nbuild/\n__pycache__/\n')
prepare_release_report(source)
residual=source/'.lake/build/bin/extra';residual.parent.mkdir(exist_ok=True)
residual.write_bytes(hashlib.shake_256(b'additional compiler payload').digest(190_000))
test.commit('Fixed Lean sources for publication and recovery')
sha=run(source,'git','rev-parse','HEAD').strip()
repo='fixture/private'
branch='integration-ci-lean-cache-volumes-dev-31553-tests';ref='refs/heads/'+branch
prefix='repos/'+repo+'/'
workflow='.github/workflows/ci-publication-verify.yml'
def write(path,obj):path.write_text(json.dumps(obj,sort_keys=True)+'\n')
def hashfiles(root):
 b=root/'.lake/build'
 return {p.relative_to(b).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in b.rglob('*') if p.is_file() and p.name!='.release-refreshed-at'}
ident=stage/'api.json';write(ident,{prefix+'branches/'+branch:dict(name=branch,protected=True,commit={'sha':sha}),
 prefix+'compare/'+sha+'...'+sha:dict(status='identical',merge_base_commit={'sha':sha}),
 prefix+'actions/runs/45010588107/attempts/1':dict(id=45010588107,run_attempt=1,event='workflow_dispatch',path=workflow,head_sha=sha,head_branch=branch,repository={'full_name':repo}),
 prefix+'actions/runs/45010588108/attempts/1':dict(id=45010588108,run_attempt=1,event='workflow_dispatch',path=workflow,head_sha=sha,head_branch=branch,repository={'full_name':repo})})
binpath=stage/'bin';binpath.mkdir()
# This process-local gh executable handles both read and write operations without network or credentials.
gh=binpath/'gh';gh.write_text(FAKE_GH.replace('if "FAKE_MANIFEST_AFTER_EDIT" in os.environ:', 'if "FAKE_MANIFEST_AFTER_EDIT" in os.environ and (directory / "manifest.json").is_file():'));gh.chmod(0o755)
(binpath/'python3').symlink_to(sys.executable)
expected_sources=hashfiles(source)
import contextlib, fcntl, tarfile
CASES = 'success duplicate existing-draft upload-failure readback changed-source bad-dev missing-olean bad-manifest no-build lock explicit sparse-plan prune local indexed-list'.split()
def exercise(name):
 rows=[]
 for arm in ('old','candidate','rollback'):
  case=stage/name/arm;case.mkdir(parents=True)
  target=test.area/(name+'-'+arm);run(test.area,'git','clone','-q','--local',source,target)
  shutil.copytree(source/'.lake/build',target/'.lake/build')
  store=case/'remote';store.mkdir();logs=case/'journal';logs.mkdir()
  env=os.environ|dict(STRATALINT_CACHE_REPO=repo,FAKE_REMOTE=str(store),FAKE_GH_LOG=str(case/'gh.jsonl'),
    GITHUB_ACTIONS='false' if name=='local' else 'true',GITHUB_RUN_ID='45010588108',GITHUB_RUN_ATTEMPT='1',GITHUB_TOKEN='',GH_TOKEN='',
    TRURETURING_MAINTENANCE_LOG_DIR=str(logs),PATH=str(binpath)+os.pathsep+os.environ['PATH'],PYTHONDONTWRITEBYTECODE='1')
  env['FAKE_DEV_BRANCH']=json.dumps({'name':'dev','protected':name!='bad-dev','commit':{'sha':sha}})
  env['FAKE_DEV_COMPARE']=json.dumps({'status':'identical','merge_base_commit':{'sha':sha}})
  api=case/'identity.json';write(api,{prefix+'commits/'+sha:{'sha':sha},prefix+'compare/'+sha+'...'+sha:json.loads(env['FAKE_DEV_COMPARE'])})
  env['FAKE_VERIFICATION_API']=str(api)
  if name=='changed-source':(target/'Trureturing.lean').write_text('import D5.C\n')
  if name=='missing-olean':(target/'.lake/build/lib/lean/D5/B.olean').unlink()
  if name=='bad-manifest':(target/'lake-manifest.json').write_text('{}')
  if name in ('no-build','indexed-list'):shutil.rmtree(target/'.lake/build')
  if name=='upload-failure':env['FAKE_FAIL']='upload'
  if name=='readback':env['FAKE_MANIFEST_AFTER_EDIT']='{"producer_commit_sha":"'+'f'*40+'"}'
  if name=='sparse-plan':(target/'.lake/lean-release-sparse-plan.json').write_text('null')
  new=arm=='candidate' and name not in ('sparse-plan','indexed-list')
  launcher=clean if new else host
  mk=original_make if arm=='old' else launcher/'Makefile'
  cmd=['make','--no-print-directory','-f',str(mk),'SHELL=/bin/bash -x','lean-cache-to-github-without-mathlib','LEAN_CACHE_PUBLISH_ONLY=1','LEAN_CACHE_MODE=production','LEAN_CACHE_INDEXED=0','LEAN_CACHE_REPOSITORY='+str(target)]
  if name=='indexed-list':cmd+=['LEAN_CACHE_INDEXED=0 1']
  if name=='explicit':cmd+=['LEAN_CACHE_SOURCE_REF=refs/heads/dev']
  if arm=='rollback':cmd+=['LEAN_CACHE_PUBLISHER=bundle']
  guard=None
  if name=='lock':
   import lean_cache_release as lake
   guard=lake.cache_guard(target);guard.__enter__()
  def invoke(extras=None):
   return subprocess.run(cmd,cwd=launcher,env=env|(extras or {}),capture_output=True,text=True)
  if name in ('duplicate','existing-draft','prune'):
   first=invoke();rec=next(json.loads(l.split(' ',1)[1]) for l in first.stdout.splitlines() if l.startswith('LEAN_CACHE_PUBLISH '))
   assert rec['status']=='published',(name,arm,first.stderr[-1000:],rec)
   tag=rec['tag']
   if name=='existing-draft':
    f=store/tag/'release.json';item=json.loads(f.read_bytes());item['draft']=True;write(f,item)
   if name=='prune':
    for i in range(7):
     prior=tag.replace('ci-45010588108-1','ci-'+str(45010588100+i)+'-1')
     clone=store/prior;shutil.copytree(store/tag,clone)
     f=clone/'release.json';item=json.loads(f.read_bytes());item.update(tag_name=prior,created_at='2026-01-01T00:00:0'+str(i)+'Z');write(f,item)
    env['GITHUB_RUN_ID']='45010588109'
  proc=invoke()
  if guard:guard.__exit__(None,None,None)
  (case/'stdout').write_text(proc.stdout);(case/'stderr').write_text(proc.stderr)
  receipt=next((json.loads(l.partition(' ')[2]) for l in reversed(proc.stdout.splitlines()) if l.startswith('LEAN_CACHE_PUBLISH ')),None)
  if name=='sparse-plan':
   assert receipt is None and proc.returncode==2 and "AttributeError: 'NoneType' object has no attribute 'get'" in proc.stderr,(name,arm,proc.stderr[-1000:])
   receipt=dict(status='argument-error',reason="AttributeError: 'NoneType' object has no attribute 'get'")
  else: assert receipt,(name,arm,proc.returncode,proc.stderr[-1300:])
  assert ('trureturing-compiler-publication publish-custom-v4' in proc.stderr)==new,(name,arm,proc.stderr[-1000:])
  remotes={f.parent.name:json.loads(f.read_bytes())['draft'] for f in sorted(store.glob('*/release.json'))}
  if name=='local':remotes={re.sub(r'-[0-9]{8}T[0-9]{12}Z$','-TIME',k):v for k,v in remotes.items()}
  payload={}
  if receipt['status']=='published':
   blob=store/receipt['tag']/'lean-build.tgz';assert blob.stat().st_size==receipt['archive_bytes'] and hashlib.sha256(blob.read_bytes()).hexdigest()==receipt['archive_sha256']
   with tarfile.open(blob) as archive:
    for member in archive:
     if member.isfile():payload[member.name]=hashlib.sha256(archive.extractfile(member).read()).hexdigest()
   assert any(k.endswith('/D5/B.olean') for k in payload) and 'build/bin/extra' in payload
  events=[]
  for row in (logs/'lean-cache-publish.jsonl').read_text().splitlines():
   e=json.loads(row);events.append({k:v for k,v in e.items() if k not in ('pid','parent_pid','time','run_id','duration_seconds','repository')})
  ghrows=[json.loads(l) for l in (case/'gh.jsonl').read_text().splitlines()] if (case/'gh.jsonl').exists() else []
  reason=receipt.get('reason','').replace(str(target),'$ROOT')
  # The local staging directory is freshly allocated for every publication.
  # Preserve the exact failed command, file names, tag and return status.
  reason=re.sub(r"(?<=/)lean-release-[A-Za-z0-9_]+(?=/lean-build\.tgz|/manifest\.json)", "lean-release-TEMP", reason)
  rows.append(dict(case=name,exit=proc.returncode,status=receipt['status'],reason=reason,transport=[r[:2] if r[0]=='release' else ['api'] for r in ghrows],
     remotes=remotes,files=payload,pruned=receipt.get('pruned'),events=events,bytes=receipt.get('archive_bytes',0)))
 for idx in (1,2):
  a={k:v for k,v in rows[0].items() if k!='bytes'};b={k:v for k,v in rows[idx].items() if k!='bytes'}
  assert a==b,(name,[(k,a[k],b[k]) for k in a if a[k]!=b[k]])
 q=rows[0];(stage/name/'comparison.json').write_text(json.dumps(rows,indent=2)+'\n')
 return dict(case=name,exit=q['exit'],status=q['status'],pruned=q['pruned'],files=len(q['files']),bytes=rows[1]['bytes'],remotes=q['remotes'])
names=os.environ.get('CUSTOM_V4_CASES',' '.join(CASES)).split()
with concurrent.futures.ThreadPoolExecutor(2) as workers:rows=list(workers.map(exercise,names))
write(stage/'result.json',dict(rows=rows,sha=sha,arms=3,clean_launcher=str(clean),cases=names))
print([(r['case'],r['status'],r['exit'],r['bytes']) for r in rows],flush=True)
test.doCleanups()
