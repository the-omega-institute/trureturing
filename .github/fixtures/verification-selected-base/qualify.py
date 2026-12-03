"""Restore real Lake volumes via the fixed verification consumer, release and rollback."""
import concurrent.futures, datetime, hashlib, json, os, shutil, subprocess, sys
from pathlib import Path
work, command, stage = (Path(a).resolve() for a in sys.argv[1:])
stage.mkdir(parents=True,exist_ok=True)
scripts = work / 'tools/scripts/worktree'
fixtures = work / 'tools/tests/StrataLint.ScriptTests/Fixtures'
sys.path[:0]=[str(scripts),str(fixtures)]
import lean_cache_release as release
import lean_release_volumes as volumes
import lean_release_volume_remote as remote
import lean_artifact_inventory as inventory
from lean_seed_support import prepare_release_report, write_release_report
from lean_seed_transport_fake import FAKE_GH
from test_lean_release_volumes import VolumeReleases, run
test=VolumeReleases(); test.setUp()
source=test.project
def dig(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def save(path,value):path.write_text(json.dumps(value,sort_keys=True)+'\n')
def clone(path):subprocess.run(['git','clone','-q','--local',str(source),str(path)],check=True)
def observe(root):
    build=root/'.lake/build'
    records={p.relative_to(build).as_posix():dig(p) for p in sorted(build.rglob('*')) if p.is_file()}
    refresh=build/'.release-refreshed-at'
    if refresh.is_file():
        stamp=datetime.datetime.fromisoformat(refresh.read_text().strip())
        assert stamp.utcoffset()==datetime.timedelta(0)
        age=datetime.datetime.now(datetime.timezone.utc)-stamp
        assert datetime.timedelta(0)<=age<=datetime.timedelta(minutes=5)
        records[refresh.name]='fresh UTC timestamp'
    marker=root/'.lake/lean-release-sparse-plan.json'
    return dict(files=records,plan=json.loads(marker.read_bytes()) if marker.is_file() else None)
test.write('D5/B.lean','import D5.A\ndef valB : Nat := valA + 1\n')
test.write('Trureturing.lean','import D5.B\n')
test.write('D5/S0/Tower/GoldenGapWord.lean','import D5.B\n')
test.build()
run(source,'lake','build','@fixture/+D5.S0.Tower.GoldenGapWord:olean')
test.write('.gitignore','.lake/\nbuild/\n__pycache__/\n')
test.write('.lake/build/verification-residual','real selected predecessor\n')
test.write('lakefile.toml','name="fixture"\ndefaultTargets=["D5"]\n[[lean_lib]]\nname="D5"\nglobs=["D5.+"]\n')
for name in ['Reg','tools/lean-inspector-reg','tools/lean-inspector-interface']:
    with (source/name/'lakefile.toml').open('a') as lake: lake.write('defaultTargets=[]\nlean_lib=[]\n')
test.write('tools/lean-inspector/lakefile.toml','name="leanInspector"\n[[lean_lib]]\nname="LeanInformationAudit"\n')
test.write('tools/lean-inspector/Inspector.lean','def main : IO Unit := pure ()\n')
test.write('tools/lean-inspector/LeanInformationAudit/Contract/InputDiscovery.lean','def discover : Nat := 2\n')
test.write('tools/lean-inspector/LeanInformationAudit.lean','def configurationWitness : Nat := 3\n')
with (source/'tools/lean-inspector-reg/lakefile.toml').open('a') as lake:
    lake.write('[[require]]\nname="leanInspector"\npath="../lean-inspector"\n')
run(source,'lake','-d','tools/lean-inspector-reg','update')
test.write('lake-manifest.json',(work/'lake-manifest.json').read_text())
prepare_release_report(source)
shutil.copytree(scripts,source/'tools/scripts/worktree',dirs_exist_ok=True,ignore=shutil.ignore_patterns('__pycache__'))
for folder in ['scripts','lean-inspector']:
    for path in (work/'tools'/folder).glob('*.py'):
        shutil.copy2(path,source/'tools'/folder/path.name)
test.commit('Build the named verification modules')
write_release_report(source)
base=run(source,'git','rev-parse','HEAD').strip()
partition=release.partition_path(source); key=release.release_key(source)
publication='ci-45001477937-1';repo=release.REPO
branch='integration-ci-lean-cache-volumes-dev-31553-tests';ref='refs/heads/'+branch
testid='native31553-310894667554'
tag=release.prefix(partition,key,True,indexed='volumes')+publication
scope=remote.namespace(partition,key,True,publication,release,test_id=testid,source_ref=ref)
pool=test.area/'physical'
volumes.publish(pool,'snapshot',source,chunk_bytes=64*1024)
compact, tree=volumes.read_snapshot(pool,'snapshot')
store=stage/'github';store.mkdir(exist_ok=True)
def new_release(name):
    p=store/name;p.mkdir(exist_ok=True)
    save(p/'release.json',dict(tag_name=name,draft=False))
    return p
snap=new_release(tag)
index_file=volumes.snapshot_path(pool,'snapshot')/volumes.INDEX
shutil.copy2(index_file,snap/index_file.name)
manifest=dict(schema=remote.SCHEMA,partition=partition,cache_key=key,producer_commit_sha=base,publication_id=publication,
    workflow_run_id='45001477937',workflow_run_attempt='1',source_ref=ref,
    archive_bytes=compact['archive_bytes'],archive_sha256=compact['archive_sha256'],lake_inputs_sha256=inventory.lake_configuration(source),
    index=dict(name=index_file.name,bytes=index_file.stat().st_size,sha256=dig(index_file)),volume_scope=scope,volume_test_id=testid)
save(snap/release.MANIFEST,manifest);digest=dig(snap/release.MANIFEST)
for name in tree['volumes']:
    shutil.copy2(pool/'volumes'/name,new_release(remote.volume_prefix(scope)+name)/name)
test.write('D5/B.lean','import D5.A\ndef valB : Nat := valA + 2\n')
test.commit('Change B after publishing the base')
head=run(source,'git','rev-parse','HEAD').strip()
assert run(source,'git','merge-base',base,head).strip()==base
binpath=stage/'bin';binpath.mkdir(exist_ok=True)
wire='    sys.stdout.buffer.write(data[start:end+1])'
assert FAKE_GH.count(wire)==1
transport=FAKE_GH.replace(wire, '''    payload = data[start:end+1]
    if counter := os.environ.get("INTERRUPT_SECOND_RANGE"):
        count = pathlib.Path(counter)
        calls = int(count.read_text()) + 1 if count.exists() else 1
        count.write_text(str(calls))
        if calls == 2:
            payload = payload[:-1]
    sys.stdout.buffer.write(payload)''')
(binpath/'gh').write_text(transport);(binpath/'gh').chmod(0o755)
link=binpath/'python3'
if not link.exists():link.symlink_to(sys.executable)
ident=stage/'verification-api.json';prefix='repos/'+repo+'/'
workflow='.github/workflows/ci-publication-verify.yml'
def record(number,sha):
    return dict(id=number,run_attempt=1,path=workflow,repository=dict(full_name=repo),event='workflow_dispatch',head_sha=sha,head_branch=branch)
save(ident,{prefix+'branches/'+branch:dict(name=branch,protected=True,commit={'sha':head}),
    prefix+'actions/runs/45010588108/attempts/1':record(45010588108,head),
    prefix+'actions/runs/45001477937/attempts/1':record(45001477937,base),
    prefix+'compare/'+base+'...'+head:dict(status='ahead',merge_base_commit={'sha':base}),
    prefix+'compare/'+head+'...'+head:dict(status='identical',merge_base_commit={'sha':head})})
common=dict(GITHUB_REF=ref,GITHUB_SHA=head,GITHUB_ACTIONS='true',GITHUB_EVENT_NAME='workflow_dispatch',
    GITHUB_WORKFLOW_REF=repo+'/'+workflow+'@'+ref,GITHUB_REF_PROTECTED='true',GITHUB_REPOSITORY=repo,
    GITHUB_RUN_ID='45010588108',GITHUB_RUN_ATTEMPT='1',FAKE_REMOTE=str(store),FAKE_VERIFICATION_API=str(ident),
    LEAN_CACHE_VOLUME_TEST_ID=testid,PATH=str(binpath)+os.pathsep+os.environ['PATH'],PYTHONDONTWRITEBYTECODE='1')
def check(name):
    case=stage/name;case.mkdir(exist_ok=True)
    outputs=[]
    for label in ['old','candidate','rollback']:
        root=test.area/(name+'-'+label);clone(root)
        (root/'build/tools-releases').mkdir(parents=True)
        (root/'.lake').mkdir(exist_ok=True)
        out=case/(label+'.outputs');out.write_bytes(b'')
        env=case/(label+'.env');env.write_bytes(b'')
        context=os.environ|common|dict(GITHUB_WORKSPACE=str(root),GITHUB_OUTPUT=str(out),GITHUB_ENV=str(env),
            LEAN_CACHE_RELEASE_SPARSE='0' if name=='full' else '1')
        if name=='fallback':context['LEAN_CACHE_VOLUME_TEST_ID']=testid+'-different'
        if name=='bad-download':context['FAKE_MANIFEST_DIGEST']='sha256:'+'0'*64
        seen=observe(root)
        selected=[tag,base,digest]
        if name=='wrong-digest':selected[2]='0'*64
        if name=='wrong-producer':selected[1]='1'*40
        if name=='wrong-partition':selected[0]='different-partition'
        if name=='occupied':
            p=root/'.lake/build/protected';p.parent.mkdir();p.write_bytes(b'pre-existing');seen=observe(root)
        guard=None
        if name=='locked':
            import contextlib
            guard=release.cache_guard(root);guard.__enter__()
        cmd=([str(command),'install-verification-base',*selected] if label=='candidate' else
            [sys.executable,'-B',str(root/'tools/scripts/worktree/lean_cache_release.py'),'install-base','--repository',str(root),
               '--tag',selected[0],'--producer',selected[1],'--manifest-sha256',selected[2],
               '--mode','verification','--source-ref',ref,'--source-commit',head])
        if name=='sparse' and 'TEST_ACTION_ROOT' in os.environ:
            import textwrap
            control=Path(os.environ['TEST_ACTION_ROOT'])
            action='.github/actions/lean-release-base/action.yml'
            if label=='candidate':
                config='Meta/verification-selected-base'
                target_config=root/config
                target_config.parent.mkdir(exist_ok=True)
                shutil.copytree(control/config,target_config)
                exclude=root/'.git/info/exclude'
                with exclude.open('a') as local_ignore: local_ignore.write('\n/'+config+'/\n')
                yaml=(control/action).read_text()
                context['MISE_TRUSTED_CONFIG_PATHS']=str(target_config)
            else:
                yaml=run(control,'git','show',os.environ['TEST_ACTION_BASE']+':'+action)
            shell=textwrap.dedent(yaml.split('    - id: base\n',1)[1].split('      run: |\n',1)[1])
            context.update(VERIFICATION_SELECTOR='skipped',VERIFICATION_INSTALLER='success' if label=='candidate' else 'skipped',
                OPERATION='install-base',RELEASE_MODE='verification',PREVIOUS_COMMIT_ONLY='false',
                PREVIOUS_TAG=selected[0],PREVIOUS_SHA=selected[1],PREVIOUS_MANIFEST=selected[2])
            cmd=['bash','--noprofile','--norc','-eo','pipefail','-c',shell]
        def invoke():
            r=subprocess.run(cmd,cwd=root,env=context,capture_output=True,text=True)
            with (case/(label+'.log')).open('a') as f:f.write(r.stdout+'\n'+r.stderr)
            receipts=[(l.split(' ',1)[0],json.loads(l.split(' ',1)[1])) for l in r.stdout.splitlines() if l.startswith('LEAN_CACHE_')]
            normalized=json.loads(json.dumps(receipts).replace(str(root),'WORKSPACE'))
            return [r.returncode,normalized,out.read_text(),env.read_text().replace(str(root),'WORKSPACE'),observe(root)]
        try: outcome=invoke()
        finally:
            if guard is not None:guard.__exit__(None,None,None)
        if name in ('sparse','retry','corrupt-retry','fallback','full'):
            assert outcome[0]==0 and outcome[1][-1][1]['status']=='hit',(name,label,outcome[:3])
            assert outcome[4]['files'] and 'verification-residual' in outcome[4]['files']
            if name in ('sparse','retry','corrupt-retry'):
                plan=outcome[4]['plan']
                assert plan and 'D5.A' in plan['restore_modules'] and 'D5.B' in plan['rebuild_modules'],plan
                assert 'lib/lean/D5/A.olean' in outcome[4]['files'] and 'lib/lean/D5/B.olean' not in outcome[4]['files']
            else:assert outcome[4]['plan'] is None and 'lib/lean/D5/B.olean' in outcome[4]['files']
            if name=='retry':
                (root/'.lake/build/interruption').write_bytes(b'interrupted')
                outcome=invoke()
                assert outcome[0]==0 and 'interruption' not in outcome[4]['files']
            if name=='corrupt-retry':
                (root/'.lake/build/interruption').write_bytes(b'prior owned workspace survives')
                before=observe(root)
                counter=case/(label+'.range-count')
                context['INTERRUPT_SECOND_RANGE']=str(counter)
                env.write_bytes(b'');out.write_bytes(b'')
                outcome=invoke()
                assert int(counter.read_text())==2 and outcome[0]==2 and 'truncated Release range' in outcome[1][-1][1]['reason']
                assert not outcome[2] and not outcome[3] and outcome[4]==before
        elif name=='wrong-partition':assert outcome[0]==0 and outcome[1][-1][1]['status']=='miss' and outcome[4]==seen
        else:assert outcome[0]==2 and outcome[1][-1][1]['status']=='failed' and not outcome[2] and outcome[4]==seen,(name,label,outcome[:4])
        save(case/(label+'.json'),outcome)
        outputs.append(outcome)
    assert outputs[0]==outputs[1]==outputs[2],(name,[(x[0],x[1]) for x in outputs])
    save(case/'result.json',outputs[0])
    result=outputs[0]
    return dict(case=name,observations=3,exit=result[0],status=result[1][-1][1]['status'],files=len(result[4]['files']),
                receipts=[x[0] for x in result[1]],output_sha256=hashlib.sha256(result[2].encode()).hexdigest())
cases=('sparse','retry','corrupt-retry','full','fallback','wrong-producer','wrong-digest','wrong-partition','bad-download','occupied','locked')
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool_cases: rows=list(pool_cases.map(check,cases))
save(stage/'result.json',dict(rows=rows,producer=base,head=head,tag=tag,digest=digest,physical_volumes=len(tree['volumes']),
    action_shells=(3 if 'TEST_ACTION_ROOT' in os.environ else 0),partition=partition,toolchain=(work/'lean-toolchain').read_text().strip(),fixed_checkout=run(work,'git','rev-parse','HEAD').strip()))
print(json.dumps(rows),flush=True);test.doCleanups()
