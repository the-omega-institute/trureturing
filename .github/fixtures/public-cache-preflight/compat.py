"""Exercise the prepared verification snapshots using independent local Release storage for every arm."""
from pathlib import Path
import re, concurrent.futures, datetime, hashlib, json, os, shutil, subprocess, sys
host, writer, stage=(Path(x).resolve() for x in sys.argv[1:]); stage.mkdir(parents=True, exist_ok=True)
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
def exercise(mode):
 case=stage/mode;case.mkdir();target=test.area/mode;run(test.area,'git','clone','-q','--local',source,target)
 shutil.copytree(source/'.lake/build',target/'.lake/build')
 store=case/'remote';store.mkdir();logs=case/'maintenance';logs.mkdir()
 env=os.environ|dict(STRATALINT_CACHE_REPO=repo,FAKE_REMOTE=str(store),FAKE_GH_LOG=str(case/'gh.jsonl'),
  GITHUB_ACTIONS='false',GITHUB_TOKEN='',GH_TOKEN='',TRURETURING_MAINTENANCE_LOG_DIR=str(logs),
  PATH=str(binpath)+os.pathsep+os.environ['PATH'],PYTHONDONTWRITEBYTECODE='1')
 env.pop('GITHUB_RUN_ID',None);env.pop('GITHUB_RUN_ATTEMPT',None)
 env['FAKE_DEV_BRANCH']=json.dumps({'name':'dev','protected':True,'commit':{'sha':sha}})
 env['FAKE_DEV_COMPARE']=json.dumps({'status':'identical','merge_base_commit':{'sha':sha}})
 api=case/'identity.json';write(api,{prefix+'commits/'+sha:{'sha':sha}});env['FAKE_VERIFICATION_API']=str(api)
 # The fake transport reads this production compare from its separately declared endpoint.
 table=json.loads(api.read_bytes());table[prefix+'compare/'+sha+'...'+sha]=json.loads(env['FAKE_DEV_COMPARE']);write(api,table)
 cmd=['make','--no-print-directory','lean-cache-to-github-without-mathlib','LEAN_CACHE_PUBLISH_ONLY=1','LEAN_CACHE_INDEXED=0',
      'LEAN_CACHE_MODE='+mode,'LEAN_CACHE_REPOSITORY='+str(target)]
 if mode=='candidate':cmd+=['LEAN_CACHE_SOURCE_COMMIT='+sha]
 cp=subprocess.run(cmd,cwd=host,env=env,capture_output=True,text=True);(case/'stdout').write_text(cp.stdout);(case/'stderr').write_text(cp.stderr)
 record=next(json.loads(l.split(' ',1)[1]) for l in cp.stdout.splitlines() if l.startswith('LEAN_CACHE_PUBLISH '))
 assert cp.returncode==0 and record['status']=='published',(mode,cp.returncode,cp.stdout[-650:],cp.stderr[-250:])
 assert record['schema']=='lean-release-seed-v4' and record['producer_commit_sha']==sha and record['archive_bytes']>1000
 tag=record['tag'];data=store/tag
 assert not json.loads((data/'release.json').read_bytes())['draft']
 assert hashlib.sha256((data/'lean-build.tgz').read_bytes()).hexdigest()==record['archive_sha256']
 return dict(mode=mode,sha=sha,files=len(hashfiles(target)),bytes=record['archive_bytes'],schema=record['schema'],exit=cp.returncode)
rows=[exercise(m) for m in ['production','candidate']]
write(stage/'result.json',rows);print(rows)
test.doCleanups()
