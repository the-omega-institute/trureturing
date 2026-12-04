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
import tarfile
import lean_cache_release as lake
binpath=stage/'bin';binpath.mkdir()
# A tag lookup may return an already existing candidate with this exact time-based identifier.
marker='    if not directory.exists():\n        print(json.dumps({"message": "Not Found"'
assert FAKE_GH.count(marker)==1
fake=FAKE_GH.replace(marker, '''    if "/releases/tags/" in args[1] and "FIXTURE_COLLISION" in os.environ and not directory.exists():
        directory.mkdir()
        (directory/"release.json").write_text(json.dumps({"tag_name":directory.name,"draft":os.environ["FIXTURE_COLLISION"]=="draft","target_commitish":"a"*40}))
    if not directory.exists():
        print(json.dumps({"message": "Not Found"''')
gh=binpath/'gh';gh.write_text(fake);gh.chmod(0o755);(binpath/'python3').symlink_to(sys.executable)
def normalize(value,target):
 value=value.replace(str(target),'$ROOT')
 value=re.sub(r'(local-[a-f0-9]{12}-)[0-9]{8}T[0-9]{12}Z',r'\1TIME',value)
 return re.sub(r'(?<=/)lean-release-[A-Za-z0-9_]+(?=/)', 'lean-release-TEMP',value)
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def load_rows(path):return [json.loads(l) for l in path.read_text().splitlines()] if path.exists() else []
def json_line(output,prefix):
 return [json.loads(l.split(' ',1)[1]) for l in output.splitlines() if l.startswith(prefix+' ')]
RESTORE="""
from pathlib import Path
import json,sys
sys.path.insert(0,sys.argv[1])
import lean_cache_release as lake
case=Path(sys.argv[2]);receipt=json.loads((case/'publication.json').read_bytes())
target=case/'recovered';target.mkdir()
transfer=case/'downloaded';transfer.mkdir()
assert lake.restore_snapshot(target,receipt['partition'],receipt['tag'],transfer,lake.operation_deadline(),
  {'producer_commit_sha':receipt['producer_commit_sha'],'publication_id':receipt['publication_id']},cache_key=receipt['cache_key'])
"""
CASES='success duplicate existing-draft upload-failure damaged missing-asset manifest-after-edit dirty bad-remote invalid-sha zero-sha ci explicit missing-olean bad-mathlib missing-mathlib no-build lock'.split()
def exercise(name):
 rows=[]
 for arm in ('old','candidate','rollback'):
  case=stage/name/arm;case.mkdir(parents=True);target=test.area/(name+'-'+arm)
  run(test.area,'git','clone','-q','--local',source,target);shutil.copytree(source/'.lake/build',target/'.lake/build')
  store=case/'remote';store.mkdir();logs=case/'journal';logs.mkdir()
  env=os.environ|dict(STRATALINT_CACHE_REPO=repo,FAKE_REMOTE=str(store),FAKE_GH_LOG=str(case/'gh.jsonl'),
    GITHUB_ACTIONS='true' if name=='ci' else 'false',GITHUB_TOKEN='',GH_TOKEN='',TRURETURING_MAINTENANCE_LOG_DIR=str(logs),
    PATH=str(binpath)+os.pathsep+os.environ['PATH'],PYTHONDONTWRITEBYTECODE='1')
  env.pop('GITHUB_RUN_ID',None);env.pop('GITHUB_RUN_ATTEMPT',None)
  api=case/'identity.json';write(api,{prefix+'commits/'+sha:{'sha':'f'*40 if name=='bad-remote' else sha}})
  env['FAKE_VERIFICATION_API']=str(api)
  if name in ('duplicate','existing-draft'):env['FIXTURE_COLLISION']='draft' if name=='existing-draft' else 'published'
  if name=='dirty':(target/'Trureturing.lean').write_text('import D5.C\n')
  if name=='missing-olean':(target/'.lake/build/lib/lean/D5/B.olean').unlink()
  if name=='bad-mathlib':(target/'lake-manifest.json').write_text('{}')
  if name=='missing-mathlib':(target/'lake-manifest.json').unlink()
  if name=='no-build':shutil.rmtree(target/'.lake/build')
  if name=='upload-failure':env['FAKE_FAIL']='upload'
  if name=='damaged':env['FAKE_DAMAGE_AFTER_EDIT']='1'
  if name=='manifest-after-edit':env['FAKE_MANIFEST_AFTER_EDIT']=json.dumps({'producer_commit_sha':'f'*40})
  if name=='missing-asset':env['FAKE_FAIL_ASSET']='1'
  commit={'invalid-sha':'invalid','zero-sha':'0'*40}.get(name,sha)
  launcher=clean if arm=='candidate' else host;mk=original_make if arm=='old' else launcher/'Makefile'
  cmd=['make','--no-print-directory','-f',str(mk),'SHELL=/bin/bash -x','lean-cache-to-github-without-mathlib',
      'LEAN_CACHE_PUBLISH_ONLY=1','LEAN_CACHE_MODE=candidate','LEAN_CACHE_INDEXED=0','LEAN_CACHE_REPOSITORY='+str(target),'LEAN_CACHE_SOURCE_COMMIT='+commit]
  if name=='explicit':cmd+=['LEAN_CACHE_SOURCE_REF=refs/heads/dev']
  if arm=='rollback':cmd+=['LEAN_CACHE_PUBLISHER=bundle']
  before=hashfiles(target)
  import contextlib
  with (lake.cache_guard(target) if name=='lock' else contextlib.nullcontext()):
   proc=subprocess.run(cmd,cwd=launcher,env=env,capture_output=True,text=True)
  (case/'stdout').write_text(proc.stdout);(case/'stderr').write_text(proc.stderr)
  assert hashfiles(target)==before,(name,arm,'changed source build')
  assert ('trureturing-compiler-publication publish-candidate-v4' in proc.stderr)==(arm=='candidate'),(name,arm,proc.stderr[-900:])
  assert ('exec /bin/bash tools/scripts/worktree/lean-cache-publish.sh publish' in proc.stderr)==(arm!='candidate'),(name,arm,proc.stderr[-900:])
  receipts=json_line(proc.stdout,'LEAN_CACHE_PUBLISH')
  assert len(receipts)==1,(name,arm,proc.returncode,proc.stdout[-500:],proc.stderr[-950:])
  rec,=receipts;write(case/'publication.json',rec)
  fetch=json_line(proc.stdout,'LEAN_CACHE_FETCH');assert bool(fetch)==(rec['status']=='published')
  remotes={normalize(f.parent.name,target):json.loads(f.read_bytes())['draft'] for f in sorted(store.glob('*/release.json'))}
  nbytes=0;payload={}
  if rec['status']=='published':
   assert len(fetch)==1 and fetch[0]['resolved']==rec['tag'] and fetch[0]['installed']==['build'] and fetch[0]['status']=='unpacked' and fetch[0]['producer_commit_sha']==sha
   assert proc.stdout.index('LEAN_CACHE_FETCH ')<proc.stdout.index('LEAN_CACHE_PUBLISH ')
   assert rec['schema']=='lean-release-seed-v4' and rec['pruned']==0 and rec['producer_commit_sha']==sha
   blob=store/rec['tag']/'lean-build.tgz';nbytes=blob.stat().st_size
   assert nbytes==rec['archive_bytes'] and digest(blob)==rec['archive_sha256']
   with tarfile.open(blob) as archive:
    for m in archive:
     if m.isfile():payload[m.name.removeprefix('build/')]=hashlib.sha256(archive.extractfile(m).read()).hexdigest()
   assert len(payload)>10 and 'lib/lean/D5/B.olean' in payload and 'bin/extra' in payload
   repeat=subprocess.run([sys.executable,'-B','-c',RESTORE,str(scripts),str(case)],env=env|{'FAKE_GH_LOG':str(case/'recovery-gh.jsonl')},capture_output=True,text=True)
   (case/'recovery.stdout').write_text(repeat.stdout);(case/'recovery.stderr').write_text(repeat.stderr)
   assert repeat.returncode==0,(name,arm,repeat.stderr)
   recovered=hashfiles(case/'recovered')
   assert recovered==payload and all(before[k]==v for k,v in recovered.items()),(name,arm,set(recovered)^set(payload))
   assert (case/'recovered/.lake/build/.release-refreshed-at').stat().st_size>0
   assert digest(case/'downloaded/lean-build.tgz')==digest(blob)
   assert json_line(repeat.stdout,'LEAN_CACHE_FETCH')==fetch
   assert [r[-1] for r in load_rows(case/'recovery-gh.jsonl') if r[:2]==['release','download']]==['manifest.json','lean-build.tgz']
  if name in ('damaged','missing-asset','manifest-after-edit'):assert list(remotes.values())==[False] and rec['status']=='failed'
  if name=='upload-failure':assert list(remotes.values())==[True] and rec['status']=='failed'
  events=[]
  for event in load_rows(logs/'lean-cache-publish.jsonl'):
   event={k:v for k,v in event.items() if k not in ('pid','parent_pid','time','run_id','duration_seconds','repository','phase_duration_seconds')}
   for k in ('expected_bytes','transferred_bytes','validated_bytes'):
    if k in event:
     remote_manifest=next(store.glob('*/manifest.json'));assert event[k]==json.loads(remote_manifest.read_bytes())['archive_bytes'],(name,k,event)
     event[k]='ARCHIVE_BYTES'
   events.append(event)
  transport=[[normalize(a,target) for a in row] for row in load_rows(case/'gh.jsonl')]
  rows.append(dict(case=name,exit=proc.returncode,status=rec['status'],reason=normalize(rec.get('reason',''),target),transport=transport,
      remotes=remotes,files=payload,events=events,bytes=nbytes))
 for idx in (1,2):
  a={k:v for k,v in rows[0].items() if k!='bytes'};b={k:v for k,v in rows[idx].items() if k!='bytes'}
  assert a==b,(name,[(k,a[k],b[k]) for k in a if a[k]!=b[k]])
 write(stage/name/'comparison.json',rows);q=rows[1]
 return dict(case=name,exit=q['exit'],status=q['status'],reason=q['reason'],files=len(q['files']),bytes=q['bytes'],remotes=q['remotes'])
names=os.environ.get('CANDIDATE_CASES',' '.join(CASES)).split()
with concurrent.futures.ThreadPoolExecutor(2) as workers:rows=list(workers.map(exercise,names))
write(stage/'result.json',dict(rows=rows,sha=sha,arms=3,clean_launcher=str(clean),cases=names))
print([(r['case'],r['status'],r['exit'],r['bytes']) for r in rows],flush=True)
test.doCleanups()
