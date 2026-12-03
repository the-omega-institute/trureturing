"""Compare the released reader, aggregate and one-caller rollback on a real verification checkout."""
import concurrent.futures,hashlib,json,os,platform,shutil,subprocess,sys
from pathlib import Path
from urllib.parse import quote
here=Path(__file__).resolve().parent
work=Path(sys.argv[1]).resolve()
exe=Path(sys.argv[2]).resolve()
stage=Path(sys.argv[3]).resolve();stage.mkdir(exist_ok=True,parents=True)
repo='the-omega-institute/trureturing'
branch='integration-ci-lean-cache-volumes-dev-31553-tests'
ref='refs/heads/'+branch
current='a10e25472bbceb8d3078e923a8969612f0561021'
producer='310894667554b636ea4aea3401f7cb86ab9c91cf'
assert subprocess.check_output(['git','-C',work,'rev-parse','HEAD'],text=True).strip()==current
sys.path.insert(0,str(work/'tools/scripts/worktree'))
import lean_cache_release as release
import lean_release_index as release_index
import lean_artifact_inventory as inventory
import lean_release_volume_remote as volumes
part=release.partition_path(work)
key=release.release_key(work)
lake=inventory.lake_configuration(work)
test='native31553-310894667554'
scope=volumes.namespace(part,key,True,'ci-publisher',release,test_id=test,source_ref=ref)
prefix=release.prefix(part,key,True,indexed='volumes')
def gh(path):
    return json.loads(subprocess.check_output(['gh','api',path]))
def digest(data):return hashlib.sha256(data).hexdigest()
def buffer(o):return (json.dumps(o,sort_keys=True,separators=(',',':'))+'\n').encode()
prefix_api='repos/'+repo+'/'
records={}
record_path=stage/'protected-records.json'
if record_path.is_file():records=json.loads(record_path.read_bytes())
else:
    for run,sha in [('45010588108',current),('45001477937',producer)]:
        path=prefix_api+'actions/runs/'+run+'/attempts/1';r=gh(path)
        assert r['head_sha']==sha and r['head_branch']==branch and r['path']=='.github/workflows/ci-publication-verify.yml'
        records[path]={k:r[k] for k in ('id','run_attempt','path','event','head_sha','head_branch','actor','triggering_actor')};records[path]['repository']={'full_name':r['repository']['full_name']}
    path=prefix_api+'branches/'+quote(branch,safe='');r=gh(path);assert r['protected']
    tip=r['commit']['sha'];records[path]={'name':branch,'protected':True,'commit':{'sha':tip}}
    for a,b in [(current,tip),(producer,current),(current,current)]:
        path=prefix_api+'compare/'+a+'...'+b;r=gh(path)
        assert r['status'] in ('ahead','identical') and r['merge_base_commit']['sha']==a
        records[path]={'status':r['status'],'merge_base_commit':{'sha':a}}
    record_path.write_bytes(buffer(records))
shim=stage/'bin';shim.mkdir(exist_ok=True)
shutil.copy2(here/'observation_transport.py',shim/'gh');(shim/'gh').chmod(0o755)
if not (shim/'python3').exists():(shim/'python3').symlink_to(Path(sys.executable).resolve())
env=os.environ|{'PATH':str(shim)+':'+os.environ['PATH'],'GITHUB_ACTIONS':'true','GITHUB_EVENT_NAME':'workflow_dispatch',
 'GITHUB_REPOSITORY':repo,'GITHUB_REF':ref,'GITHUB_REF_PROTECTED':'true','GITHUB_WORKFLOW_REF':repo+'/.github/workflows/ci-publication-verify.yml@'+ref,
 'GITHUB_SHA':current,'GITHUB_RUN_ID':'45010588108','GITHUB_RUN_ATTEMPT':'1','LEAN_CACHE_RELEASE_SPARSE_ONLY':'1','LEAN_CACHE_VOLUME_TEST_ID':test,
 'ROLLING_RECORDS':str(record_path)}
def exercise(mode):
    case=stage/mode;case.mkdir(exist_ok=True)
    strict=mode not in ('same-allowed','same-strict-miss') or mode=='same-strict-miss'
    same=mode in ('same-allowed','same-strict-miss')
    run='45010588108' if same else '45001477937'
    sha=current if same else producer
    publication='ci-'+run+'-1';tag=prefix+publication
    index_data=(work/'lake-manifest.json').read_bytes()
    desc={'name':release_index.INDEX,'sha256':digest(index_data),'bytes':len(index_data)}
    selected_test=test+'-other' if mode=='other-namespace' else test
    scope=volumes.namespace(part,key,True,publication,release,test_id=selected_test,source_ref=ref)
    m=dict(schema='lean-release-seed-v6',partition=part,cache_key=key,producer_commit_sha=sha,publication_id=publication,
       workflow_run_id=run,workflow_run_attempt='1',source_ref=ref,volume_test_id=selected_test,volume_scope=scope,
       archive_bytes=len(index_data),archive_sha256=digest(index_data),lake_inputs_sha256=('1'*64 if mode=='other-lake' else lake),index=desc)
    mb=buffer(m);(case/'manifest.json').write_bytes(mb)
    metadata=dict(tag_name=tag,draft=False,assets=[
        dict(name='manifest.json',size=len(mb),digest='sha256:'+('0'*64 if mode=='corrupt-manifest' else digest(mb)),id=19),
        dict(name=desc['name'],size=len(index_data),digest='sha256:'+desc['sha256'],id=20)])
    fixture=dict(release=metadata,release_path=prefix_api+'releases/tags/'+tag,nodes=[dict(tagName=tag,isDraft=(mode=='draft'))])
    (case/'case.json').write_bytes(buffer(fixture))
    command=['python3','-B','tools/scripts/worktree/lean_cache_release.py','select-base','--mode','verification','--source-ref',ref,'--source-commit',current]
    labels=['original','candidate','rollback']
    outputs=[]
    for label in labels:
        cmd=([str(exe),'select-sparse-verification'] if label=='candidate' else command)+(['--previous-commit-only'] if strict else [])
        op=case/(label+'.outputs');op.write_bytes(b'')
        r=subprocess.run(cmd,cwd=work,env=env|{'ROLLING_CASE':str(case),'GITHUB_OUTPUT':str(op)},capture_output=True,text=True)
        (case/(label+'.log')).write_text(r.stdout+'\n'+r.stderr)
        receipts=[json.loads(x.split(' ',1)[1]) for x in r.stdout.splitlines() if x.startswith('LEAN_CACHE_SELECT-BASE ')]
        outputs.append((r.returncode,receipts,op.read_bytes()))
    if not outputs[0]==outputs[1]==outputs[2]:
        raise AssertionError((mode,outputs))
    code,receipts,out=outputs[0];(rec,)=receipts
    if mode=='corrupt-manifest':
        assert code==2 and rec['status']=='failed' and out==b'' and 'digest mismatch' in rec['reason'],rec
    else:
        hit=mode in ('strict-hit','same-allowed');assert code==0 and rec['status']==('hit' if hit else 'miss'),rec
        if hit:assert (rec['tag'],rec['producer'],rec['manifest_sha256'])==(tag,sha,digest(mb))
    return dict(case=mode,exit=code,receipt=rec,outputs_sha256=digest(out),comparison=labels)
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    cases=list(pool.map(exercise,['strict-hit','same-allowed','same-strict-miss','other-namespace','other-lake','draft','corrupt-manifest']))
result=dict(source=current,producer=producer,platform=platform.platform(),scope=test,partition=part,lake_inputs_sha256=lake,
    fixture='Generated manifest; retained historical protected GitHub run, ancestry, branch and actual checkout inputs',cases=cases)
(stage/'result.json').write_bytes(buffer(result));print('All 21 observations matched on',part)
