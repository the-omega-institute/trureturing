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
def run_case(name):
 rows=[]
 for label in ('old','candidate','rollback'):
  case=stage/name/label;case.mkdir(parents=True)
  target=test.area/(name+'-'+label)
  run(test.area,'git','clone','-q','--local',source,target)
  shutil.copytree(source/'.lake/build',target/'.lake/build')
  pool=case/'pool';pool.mkdir()
  env=os.environ|dict(STRATALINT_CACHE_REPO=repo,FAKE_REMOTE=str(pool),FAKE_GH_LOG=str(case/'gh.jsonl'),
    FAKE_VERIFICATION_API=str(ident),GH_TOKEN='',GITHUB_TOKEN='',GITHUB_ACTIONS='true',GITHUB_EVENT_NAME='workflow_dispatch',
    GITHUB_REF_PROTECTED='true',GITHUB_REF=ref,GITHUB_SHA=sha,GITHUB_RUN_ID='45010588108',GITHUB_RUN_ATTEMPT='1',
    GITHUB_REPOSITORY=repo,GITHUB_WORKFLOW_REF=repo+'/'+workflow+'@'+ref,LEAN_CACHE_RELEASE_VOLUMES='0' if name=='v5' else '1',
    LEAN_CACHE_VOLUME_TEST_ID='writer-110',PATH=str(binpath)+os.pathsep+os.environ['PATH'],PYTHONDONTWRITEBYTECODE='1')
  if name=='upload-failure':env['FAKE_FAIL']='upload'
  if name=='bad-source':env['GITHUB_SHA']='f'*40
  if name=='bad-manifest':env['FAKE_MANIFEST_DIGEST']='sha256:'+'0'*64
  if name=='missing-output':(target/'.lake/build/lib/lean/D5/B.olean').unlink()
  if name=='readback':env['FAKE_MANIFEST_AFTER_EDIT']='{"producer_commit_sha":"0000000000000000000000000000000000000000"}'
  if name=='locked':
   import lean_cache_release
   lock=lean_cache_release.cache_guard(target);lock.__enter__()
  launcher=clean if label=='candidate' else host
  mk=original_make if label=='old' else launcher/'Makefile'
  repo_arg=str(target)
  if name=='co-located' and label=='candidate':
   launcher=target
   for f in ('Makefile', 'Meta/verification-indexed-runtime/mise.toml'):
    (target/f).parent.mkdir(parents=True,exist_ok=True);shutil.copy2(clean/f,target/f)
   with (target/'.git/info/exclude').open('a') as exclusions:
    exclusions.write('\n/Makefile\n/Meta/verification-indexed-runtime/\n')
   env['MISE_TRUSTED_CONFIG_PATHS']+=os.pathsep+str(target)
   repo_arg='.'
  env['TRURETURING_MAINTENANCE_LOG_DIR']=str(case/'maintenance')
  cmd=['make','--no-print-directory','-f',str(mk),'SHELL=/bin/bash -x','lean-cache-to-github-without-mathlib',
      'FULL_BUILD=1','LEAN_CACHE_PUBLISH_ONLY=1','LEAN_CACHE_INDEXED=1','LEAN_CACHE_MODE=verification',
      'LEAN_CACHE_SOURCE_REF='+ref,'LEAN_CACHE_SOURCE_COMMIT='+sha]
  if name!='co-located' or label!='candidate':cmd.append('LEAN_CACHE_REPOSITORY='+repo_arg)
  if name=='co-located':env['LEAN_CACHE_SOURCE_PREPARED']='1'
  if label=='rollback':cmd.append('LEAN_CACHE_PUBLISHER=bundle')
  if name in ('duplicate','retire'):
   first_env=env|({'GITHUB_RUN_ID':'45010588107'} if name=='retire' else {})
   first=subprocess.run(cmd,cwd=launcher,env=first_env,capture_output=True,text=True)
   (case/'first.stdout').write_text(first.stdout);(case/'first.stderr').write_text(first.stderr)
   assert first.returncode==0,(name,label,first.stdout[-1200:])
   prior=next(json.loads(l.split(' ',1)[1]) for l in first.stdout.splitlines() if l.startswith('LEAN_CACHE_PUBLISH '))
   assert prior['status']=='published'
   if name=='retire':
    env['LEAN_CACHE_VOLUME_RETIRE_TAG']=prior['tag']
    refreshed=target/'.lake/build/.release-refreshed-at'
    now=datetime.datetime.now(datetime.timezone.utc)
    assert datetime.timedelta(0)<=now-datetime.datetime.fromisoformat(refreshed.read_text().strip())<=datetime.timedelta(minutes=5)
    # All three successor publishers receive the same bytes in the source snapshot.
    refreshed.write_text('2026-12-03T00:00:00+00:00\n')
  proc=subprocess.run(cmd,cwd=launcher,env=env,capture_output=True,text=True)
  (case/'stdout').write_text(proc.stdout);(case/'stderr').write_text(proc.stderr)
  actual_new='exec mise -C Meta/verification-indexed-runtime ' in proc.stderr
  previous='exec mise -C Meta/verification-indexed-writer ' in proc.stderr
  bundle='exec /bin/bash tools/scripts/worktree/lean-cache-publish.sh publish' in proc.stderr
  assert (previous,actual_new,bundle)==(label=='old',label=='candidate',label=='rollback'),(name,label,proc.stderr[-900:])
  if label=='candidate':assert '.github/scripts/install-tools.py' not in proc.stderr
  if name=='locked':lock.__exit__(None,None,None)
  (case/'stdout').write_text(proc.stdout);(case/'stderr').write_text(proc.stderr)
  final=[json.loads(l.removeprefix('LEAN_CACHE_PUBLISH ')) for l in proc.stdout.splitlines() if l.startswith('LEAN_CACHE_PUBLISH ')]
  if not final:raise ValueError((name,label,proc.returncode,proc.stderr[-600:]))
  result=final[-1]
  fs=hashfiles(target)
  ops=[json.loads(l) for l in (case/'gh.jsonl').read_text().splitlines()] if (case/'gh.jsonl').exists() else []
  releases={p.parent.name:json.loads(p.read_bytes())['draft'] for p in sorted(pool.glob('*/release.json'))}
  if name in ('v5','v6','co-located','retire'):
   assert result['status']=='published' and len(releases)>0 and all(not draft for draft in releases.values()),(name,label,result)
   assert len(fs)>20 and all(expected_sources[k]==v for k,v in fs.items()),(name,label,'restored SHA mismatch')
   assert 'lib/lean/D5/B.olean' in fs and 'bin/extra' in fs and (target/'.lake/build/.release-refreshed-at').is_file()
   fetch=[json.loads(l.partition(' ')[2]) for l in proc.stdout.splitlines() if l.startswith('LEAN_CACHE_FETCH ')]
   assert [f['status'] for f in fetch]==['scoped','unpacked'] and fetch[-1]['installed']==['build']
   assert fetch[0]['resolved']==fetch[1]['resolved']==result['tag'] and fetch[1]['producer_commit_sha']==sha
   saved=case/'restored.sha256';write(saved,fs)
   assert result['schema']=='lean-release-seed-'+('v5' if name=='v5' else 'v6') and 'lean-cache-verify-' in result['tag']
  else:assert result['status']=='failed',(name,label,result)
  if name=='retire':
   assert prior['tag'] not in releases and result['tag'] in releases
   assert any(a[:3]==['release','delete',prior['tag']] for a in ops)
  if name=='duplicate':assert 'already exists' in result['reason'] and all(not draft for draft in releases.values())
  if name=='public-denial':assert result['reason']=='shared Lean cache publication requires Cache Release Publish' and not releases
  reason=result.get('reason')
  if name=='upload-failure':
   assert reason and 'returned non-zero exit status 23' in reason
   reason=re.sub(r"'[^']*/lean-release-[^']*/(.*?)'",lambda m: "'<staged>/"+m.group(1).split('/')[-1]+"'",reason)
  row=dict(case=name,exit=proc.returncode,status=result['status'],reason=reason,files=fs,
   releases=releases,tag=result.get('tag'),archive_bytes=result.get('archive_bytes'),commands=[a[:2] for a in ops if a[0]=='release'])
  write(case/'observation.json',row);rows.append(row)
 assert rows[0]==rows[1]==rows[2],(name,[(r['reason'],r['releases'],r['archive_bytes']) for r in rows])
 return dict(case=name,exit=rows[0]['exit'],status=rows[0]['status'],files=len(rows[0]['files']),archive_bytes=rows[0]['archive_bytes'],
             releases=len(rows[0]['releases']),samples=3)
with concurrent.futures.ThreadPoolExecutor(2) as pool:
 result=list(pool.map(run_case,os.environ.get('WRITER_CASES','v5 v6 bad-source missing-output locked upload-failure bad-manifest readback duplicate retire co-located').split()))
write(stage/'result.json',dict(source=sha,rows=result,toolchain=(source/'lean-toolchain').read_text().strip()))
print(json.dumps(result),flush=True)
test.doCleanups()
