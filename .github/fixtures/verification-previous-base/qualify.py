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
 'GITHUB_SHA':current,'GITHUB_RUN_ID':'45010588108','GITHUB_RUN_ATTEMPT':'1','LEAN_CACHE_RELEASE_SPARSE_ONLY':'0','LEAN_CACHE_VOLUME_TEST_ID':test,
 'ROLLING_RECORDS':str(record_path)}
schemas={'v4':('lean-release-seed-v4',False),'v5':(release.INDEXED_SCHEMA,True),'v6':(volumes.SCHEMA,'volumes')}
cases={
 'legacy-older':(['v4'],True,'v4'), 'indexed-older':(['v5'],True,'v5'), 'physical-older':(['v6'],True,'v6'),
 'legacy-first':(['v4','v5'],True,'v4'), 'indexed-first':(['v5','v4'],True,'v5'),
 'flat-then-physical':(['v4','v6'],True,'v4'), 'indexed-lake-changed':(['v5:lake','v4'],True,'v4'),
 'volume-lake-changed':(['v6:lake','v5'],True,'v5'), 'peer-indexed':(['v5:peer'],True,'v5'),
 'peer-volume':(['v6:peer'],True,'v6'), 'draft-before-flat':(['v5:draft','v4'],True,'v4'),
 'strict-same-before-flat':(['v5:same','v4'],True,'v4'), 'eligible-same':(['v6:same'],False,'v6'),
 'strict-miss':(['v5:same'],True,None), 'all-miss':([],True,None), 'rejected-digest':(['v5:bad','v4'],True,'error')}
def exercise(item):
    name,(specs,strict,want)=item;case=stage/name;case.mkdir(exist_ok=True)
    listing=[];releases={};expected={}
    index_data=(work/'lake-manifest.json').read_bytes()
    for pos,spec in enumerate(specs):
        layout,_,variant=spec.partition(':');schema,fmt=schemas[layout]
        part_id=next(i for i in release.seed_partitions(work) if i!=part) if variant=='peer' else part
        run_id='45010588108' if variant=='same' else '45001477937';sha=current if variant=='same' else producer
        publication='ci-'+run_id+'-1';tag=release.prefix(part_id,key,True,indexed=fmt)+publication
        sub=case/str(pos);sub.mkdir(exist_ok=True)
        m=dict(schema=schema,partition=part_id,cache_key=key,producer_commit_sha=sha,publication_id=publication,
             workflow_run_id=run_id,workflow_run_attempt='1',source_ref=ref,archive_bytes=len(index_data),archive_sha256=digest(index_data))
        asset_rows=[]
        if layout!='v6':
            archive_name=release.INDEXED_ASSET if layout=='v5' else release.ASSET
            m['parts']=[dict(name=archive_name,sha256=digest(index_data),bytes=len(index_data))]
            asset_rows.append(dict(name=archive_name,size=len(index_data),digest='sha256:'+digest(index_data),id=21))
        if layout!='v4':
            m['lake_inputs_sha256']='1'*64 if variant=='lake' else lake
            m['index']=dict(name=release_index.INDEX,sha256=digest(index_data),bytes=len(index_data))
            asset_rows.append(dict(name=release_index.INDEX,size=len(index_data),digest='sha256:'+digest(index_data),id=20))
        if layout=='v6':
            m['volume_test_id']=test+'-different'
            m['volume_scope']=volumes.namespace(part_id,key,True,publication,release,test_id=m['volume_test_id'],source_ref=ref)
        mb=buffer(m);(sub/'manifest.json').write_bytes(mb)
        asset_rows.append(dict(name='manifest.json',size=len(mb),digest='sha256:'+('0'*64 if variant=='bad' else digest(mb)),id=19))
        (sub/'metadata.json').write_bytes(buffer(dict(tag_name=tag,draft=variant=='draft',assets=asset_rows)))
        listing.append(dict(tagName=tag,isDraft=variant=='draft'));releases[tag]=str(pos)
        expected[layout]=(tag,sha,digest(mb),'false' if layout=='v4' else 'true')
    (case/'case.json').write_bytes(buffer(dict(nodes=listing,releases=releases)))
    command=['python3','-B','tools/scripts/worktree/lean_cache_release.py','select-base','--mode','verification','--source-ref',ref,'--source-commit',current]
    labels=['original','candidate','rollback'];outputs=[]
    for label in labels:
        cmd=([str(exe),'select-verification-base'] if label=='candidate' else command)+(['--previous-commit-only'] if strict else [])
        op=case/(label+'.outputs');op.write_bytes(b'')
        r=subprocess.run(cmd,cwd=work,env=env|{'ROLLING_CASE':str(case),'GITHUB_OUTPUT':str(op)},capture_output=True,text=True)
        (case/(label+'.log')).write_text(r.stdout+'\n'+r.stderr)
        receipts=[json.loads(x.split(' ',1)[1]) for x in r.stdout.splitlines() if x.startswith('LEAN_CACHE_SELECT-BASE ')]
        outputs.append((r.returncode,receipts,op.read_bytes()))
    if not outputs[0]==outputs[1]==outputs[2]:raise AssertionError((name,outputs))
    code,receipts,out=outputs[0];(receipt,)=receipts
    if want=='error':assert code==2 and receipt['status']=='failed' and out==b'' and 'digest mismatch' in receipt['reason'],(name,receipt)
    elif want:
        assert code==0 and receipt['status']=='hit' and tuple(receipt[k] for k in ('tag','producer','manifest_sha256','indexed'))==expected[want],(name,receipt)
    else:assert code==0 and receipt['status']=='miss',receipt
    return dict(case=name,exit=code,receipt=receipt,outputs_sha256=digest(out),comparison=labels)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    rows=list(pool.map(exercise,cases.items()))
result=dict(source=current,producer=producer,platform=platform.platform(),partition=part,lake_inputs_sha256=lake,
    fixture='Generated legacy, indexed and physical manifests; real historical protected source, runs, Git ancestry and local Lake inputs',cases=rows)
if controller := os.environ.get('TEST_ACTION_ROOT'):
    control=Path(controller).resolve()
    choose='print YAML.load(STDIN.read).fetch("runs").fetch("steps").find {|step| step["id"] == "base"}.fetch("run")'
    workflow='.github/actions/lean-release-base/action.yml'
    old=subprocess.check_output(['git','-C',str(control),'show',os.environ['TEST_ACTION_BASE']+':'+workflow])
    new=(control/workflow).read_bytes()
    source_env=env|{'GITHUB_WORKSPACE':str(work),'RELEASE_MODE':'verification','OPERATION':'select-base',
       'PREVIOUS_COMMIT_ONLY':'true','PREVIOUS_TAG':'','PREVIOUS_SHA':'','PREVIOUS_MANIFEST':'',
       'ROLLING_CASE':str(stage/'legacy-first'),'VERIFICATION_SELECTOR':'success'}
    action_records=[]
    for label,raw,cwd,observed in [('original',old,work,'skipped'),('candidate',new,control,'success'),('rollback',old,work,'skipped')]:
        body=subprocess.check_output(['ruby','-ryaml','-e',choose],input=raw)
        out=stage/('action-'+label+'.outputs');out.write_bytes(b'')
        child=subprocess.run(['bash','-e','-u','-o','pipefail','-c',body.decode()],cwd=cwd,env=source_env|{'VERIFICATION_SELECTOR':observed,'GITHUB_OUTPUT':str(out)},text=True,capture_output=True)
        (stage/('action-'+label+'.log')).write_text(child.stdout+'\n'+child.stderr)
        assert child.returncode==0,(label,child.stderr,child.stdout)
        action_records.append(out.read_bytes())
    assert action_records[0]==action_records[1]==action_records[2]==(stage/'legacy-first/original.outputs').read_bytes()
    result['action']=dict(caller=workflow,case='legacy-first',comparisons=3,outputs_sha256=digest(action_records[0]))
(stage/'result.json').write_bytes(buffer(result));print(len(rows)*3,'general verification observations matched on',part)
