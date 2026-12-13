from pathlib import Path
import sys,json,os,hashlib,subprocess,shutil,tempfile,platform,tarfile
candidate=Path(sys.argv[1]).resolve()
selected={'base': '1ab3db8869840fc96fe82a3744de4de4a4f2483e', 'rollback_sha': 'ed2c3c6f54ae3e4adf6c5ac08af82245008a021f', 'paths': {'Meta/module-plan/mise.toml': '5d4ed9e341200e94133cb20fc7f8d7003cb7154d96caa8cfa5c7f7a2ea9e1897', 'Meta/module-report-plan/mise.toml': '70f9b59c3b388fd9b12106c794825bea5f4825fa1736d060315f737911de3146', '.github/actions/lean-cache-shards/run.mjs': '0612843f780fa54811632c0afc04d9a4ee3a6020839bdd1cf32711198e84438a', 'Meta/tools-release.json': '7cad22b006154437b2bff522257b0ff664e43552dd51a6b060e3c0b97ff650aa', '.github/scripts/compiler-release-coordinator.py': '68c612573b5d515b51dad4bd511cbd14826da13ae6ff91402b4c66fd9127e712', '.github/workflows/ci-compiler-release-writer.yml': 'd8dd99fc2f085b85433505a8f8c700d80714646daee1c26ebf01e756731cfc5c'}, 'components': {'initial': {'profile': '5d4ed9e341200e94133cb20fc7f8d7003cb7154d96caa8cfa5c7f7a2ea9e1897', 'source': '2498cdf638cc9ec2a61164ab732bf8247dc00d41', 'release': 'compiler-cache-v0.1.0-alpha.89.pr.421', 'binaries': {'linux-aarch64': '7a2d461019b489b5057e13454842f24d0a43c47f7887cbb5f5d9efe7133aa6a7', 'macos-aarch64': 'ed55711419a60c8bac1534278f2c8325595e246558334fa216bbeb67c2af74b2'}}, 'rollback': {'profile': 'c916a961407738267e7c19a685d6d9c3d1ff8b7a8de3f886f1e57ddb0120a0bd', 'source': 'b136be257768d8c3f038ec53121390fffcb08eaf', 'release': 'compiler-cache-v0.1.0-alpha.87.pr.417', 'binaries': {'linux-aarch64': 'ce5e08d0058cdfbcacd2eb29fdd305c33a3622532008939bda045c4af459dbac', 'macos-aarch64': '557d18cdda58262b722757718903651ccad7cb31eba7d02636628073157427f0'}}, 'report': {'profile': '70f9b59c3b388fd9b12106c794825bea5f4825fa1736d060315f737911de3146', 'source': 'da21d45e3f7b4a3e9d1aca768778f7926bb96c51', 'release': 'compiler-cache-v0.1.0-alpha.72.pr.383', 'binaries': {'linux-aarch64': 'cfd3aae1bd86e3425b5c817188564c8b85abe5834ba0d6e7f99bc2f7c9959cda', 'macos-aarch64': '4460437ff990737af90850d5e08a3fb650967c529fe716206bb5a8f1e7436f99'}}}, 'rollback': '# Source b136be257768d8c3f038ec53121390fffcb08eaf\n[tools."http:trureturing-compiler-cache"]\nversion = "0.1.0-alpha.87.pr.417"\nstrip_components = 1\nbin_path = "bin"\n\n[tools."http:trureturing-compiler-cache".platforms.macos-arm64]\nurl = "https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/compiler-cache-v0.1.0-alpha.87.pr.417/trureturing-compiler-cache-macos-aarch64.tar.gz"\nchecksum = "sha256:c0e819b0be349be7b79a4ea4c0efea459bc205048625a6bd4ed2c90f849920e0"\n\n[tools."http:trureturing-compiler-cache".platforms.linux-x64]\nurl = "https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/compiler-cache-v0.1.0-alpha.87.pr.417/trureturing-compiler-cache-linux-x86_64.tar.gz"\nchecksum = "sha256:472db006b45ec90e1aadbc6ee57c9972f2192f5dcb7d4aaf79d10caa76f8190d"\n\n[tools."http:trureturing-compiler-cache".platforms.linux-arm64]\nurl = "https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/compiler-cache-v0.1.0-alpha.87.pr.417/trureturing-compiler-cache-linux-aarch64.tar.gz"\nchecksum = "sha256:967e2932a3a0f979508ffc335146d6520489db061179514b91fa51873d8511fc"\n'}
temp=Path(os.environ['RUNNER_TEMP']).resolve()
ref='the-omega-institute/trureturing'
action='.github/actions/lean-cache-shards/run.mjs'
coord='.github/scripts/compiler-release-coordinator.py'
pin='Meta/module-plan/mise.toml'
report='Meta/module-report-plan/mise.toml'
tool='tools/scripts/worktree/lean_module_cache.py'
def read(path):return json.loads(Path(path).read_bytes())
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
for name,expected in selected['paths'].items():assert sha(candidate/name)==expected,name
release=read(candidate/'Meta/tools-release.json')
archive=Path(sys.argv[2]).resolve()
assert sha(archive)==release['sha256']=='af6b7c40b8c5aa980e52ed4e3a66461e080985f64444d51d146fcc413a459285'
writer=(candidate/'.github/workflows/ci-compiler-release-writer.yml').read_text()
assert writer.count('operation: compiler-coordinate-prepare')==2
assert writer.count('cp release-workflow/'+coord+' '+coord)==2
assert 'if: github.run_attempt > 1' in writer
assert platform.machine().lower() in ('aarch64','arm64')
target='macos-aarch64' if sys.platform=='darwin' else 'linux-aarch64'
real_node=shutil.which('node')
results=[]
phases=[]
def write(name,data):
    path=Path(name)
    path.parent.mkdir(exist_ok=True,parents=True)
    if isinstance(data,bytes):path.write_bytes(data)
    elif isinstance(data,str):path.write_text(data)
    else:path.write_text(json.dumps(data))
def sh(name,data):
    write('bin/'+name,'#!/bin/sh\nset -eu\n'+data+'\n')
    Path('bin/'+name).chmod(0o755)
def cmd(*args,fail=False,extra={}):
    p=subprocess.run(args,env=env|extra,capture_output=True,text=True,timeout=120)
    if (p.returncode==0)==fail:raise RuntimeError((args[0],args[1],p.returncode,p.stderr[:3600],p.stdout[-250:]))
    return p.stderr if fail else p.stdout.strip()
def install(name,part):
    folder=Path('release-workflow',name).resolve().parent
    args=['mise','-q','-C',folder]
    add={'MISE_TRUSTED_CONFIG_PATHS':str(folder/'mise.toml'),'MISE_CEILING_PATHS':str(folder.parent),'MISE_OVERRIDE_CONFIG_FILENAMES':'mise.toml'}
    key='http:trureturing-compiler-cache'
    cmd(*args,'install',key,extra=add)
    exe=Path(cmd(*args,'which','--tool',key,'trureturing-compiler-publication',extra=add))
    assert exe.resolve().is_relative_to(root/'mise-data') and sha(exe)==part['binaries'][target]
    return exe
with tempfile.TemporaryDirectory(dir=temp) as raw:
    root=Path(raw).resolve()
    (root/'work').mkdir()
    os.chdir(root/'work')
    env=dict(PATH=str(root/'work/bin')+':'+os.environ['PATH'],GIT_CONFIG_GLOBAL='/dev/null',GIT_CONFIG_NOSYSTEM='1',GIT_ALLOW_PROTOCOL='',HOME=raw,
      GIT_AUTHOR_DATE='2026-12-12T00:00:00Z',GIT_COMMITTER_DATE='2026-12-12T00:00:00Z',
      GIT_AUTHOR_NAME='Fixture',GIT_COMMITTER_NAME='Fixture',GIT_AUTHOR_EMAIL='test@example.invalid',GIT_COMMITTER_EMAIL='test@example.invalid',
      TMPDIR=raw,PYTHONDONTWRITEBYTECODE='1',PYTHONPATH=raw+'/work/offline',GITHUB_WORKSPACE=raw+'/work',GITHUB_REPOSITORY=ref,GITHUB_REF='refs/heads/dev',
      GITHUB_REF_PROTECTED='true',STRATALINT_CACHE_WRITES='true',GITHUB_EVENT_NAME='workflow_dispatch',INPUT_KIND='compiler',RUNNER_TEMP=raw+'/work',
      GITHUB_WORKFLOW_REF=ref+'/.github/workflows/cache-release-publish.yml@refs/heads/dev',GH_TOKEN='offline',LEAN_MODULE_ACTIONS_CACHE='1',
      MISE_DATA_DIR=raw+'/mise-data',MISE_CONFIG_DIR=raw+'/mise-config',MISE_CACHE_DIR=raw+'/mise-cache',MISE_STATE_DIR=raw+'/mise-state')
    with tarfile.open(archive) as tar:tar.extractall(root/'installed',filter='data')
    assert Path(root,'installed',tool).is_file()
    for name in (coord,action):write(name,(candidate/name).read_bytes())
    write('release-workflow/'+report,(candidate/report).read_bytes())
    cmd('git','init','-q')
    cmd('git','commit','-qm','fixture','--allow-empty')
    source=cmd('git','rev-parse','HEAD')
    version='lean-modules-'+source
    sh('python3','exec "'+sys.executable+'" "$@"')
    sh('gh','''[ "$1" = api ] && [ "$2" = --allow-escape-sequences ] || exit 57
case "$3" in
  */git/matching-refs/tags/*) echo '[]' ;;
  */releases/tags/*) cat release ;;
  *) exit 42 ;;
esac''')
    sh('node','''[ "$2" = compiler-cache-list ] && [ "$3" = unit ] || exit 52
cp inventory "$4"''')
    write('offline/sitecustomize.py',"""import sys,json,os,urllib.request,io
from pathlib import Path
def audit(event,args):
    if event in ('socket.connect','socket.getaddrinfo'):raise PermissionError('isolated')
    if event=='subprocess.Popen':
        a=[str(x) for x in args[1]]
        if any(x in a for x in ('compiler-receipts','compiler-pending-shards')):
            with open('trace','a') as stream:print(json.dumps(a),file=stream)
sys.addaudithook(audit)
def api(self,req,*args,**kwargs):
    assert req.get_method()=='GET'
    u=req.full_url
    if '/git/matching-refs/tags/' in u:body=b'[]'
    elif '/releases/tags/' in u:body=Path('release').read_bytes()
    else:raise ValueError('unexpected endpoint '+u)
    class Reply(io.BytesIO):
        status=200
        headers={}
    return Reply(body)
urllib.request.OpenerDirector.open=api
""")
    write('release',dict(id=918,tag_name=version,draft=False,prerelease=False,assets=[]))
    key='1'*64
    asset='compiler-unit-'+key+'.tar.gz'
    row=dict(key=asset,asset=asset,fingerprint=key,members=['A'],artifact_kind='compiler')
    plan=dict(source=source,version=version,schema='lean-module-shards-v1',kind='compiler',mathlib='mathlib',mathlib_version='v4.29.0',lanes=[['X']],source_only=True,shards={'X':dict(members=['A'],key='v4.29.0-X.tar.gz',asset='v4.29.0-X.tar.gz',fingerprint='b'*64)},targets={'A':dict(shard='X',key='a')},inherited={},compiler_dag=dict(coherent=True,seeds=dict(rows={},owners={}),units={key:dict(row,deps=[],rank=1)}))
    write('module-plan.json',plan)
    report_exe=install(report,selected['components']['report'])
    inventory=lambda n:[dict(id=key,sha256='d'*64,bytes=n)]
    expected=dict(lanes=[0],units=[key],lane_units={'0':[key]})
    def check(test,ops):
        argv=[json.loads(x) for x in Path('trace').read_text().splitlines()]
        assert len(argv)==len(ops),(test,argv)
        for a,(op,resume) in zip(argv,ops,strict=True):
            expected_plan=Path('compiler-resume/module-plan.json' if test.startswith('refresh') else 'module-plan.json').resolve()
            if phase=='rollback':
                assert a[1:4]==[tool,op,'--plan'] and a[5]=='--output' and len(a)==(9 if resume else 7),a
                assert Path(a[4]).resolve()==expected_plan
                assert Path(a[6]).name==('pending.json' if op==pending else 'receipts.json')
                if resume:assert a[7]=='--resume-plan' and Path(a[8])==Path(a[6]).with_name('module-plan.json')
            else:
                assert a[0]==str(exe) and a[1]==op and len(a)==(4 if resume else 3),a
                assert Path(a[2]).resolve()==expected_plan
                if resume:assert a[-1]=='--resume'
        results.append(dict(phase=phase,test=test,ops=ops))
        write('trace','')
    pending='compiler-pending-shards'
    receipts='compiler-receipts'
    resume=Path('compiler-resume')
    for phase in ('initial','rollback','restored'):
        current=selected['components']['rollback' if phase=='rollback' else 'initial']
        write('release-workflow/'+pin,selected['rollback'] if phase=='rollback' else (candidate/pin).read_bytes())
        exe=install(pin,current)
        if phase=='rollback':Path('tools').symlink_to(root/'installed/tools',target_is_directory=True)
        elif Path('tools').exists():Path('tools').unlink()
        first=len(results)
        write('trace','')
        write('module-plan.json',plan)
        for attempt in (1,2):
            if resume.is_dir():shutil.rmtree(resume)
            write('inventory',inventory(30+attempt))
            write('compiler-producer/producer','one')
            cmd(real_node,action,'compiler-coordinate-prepare',extra={'GITHUB_RUN_ATTEMPT':str(attempt)})
            assert read(resume/'module-plan.json')==plan
            snap=read(resume/'pending.json')
            obtained=snap.pop('receipts')
            assert snap==expected and list(obtained)==[key] and obtained[key]['bytes']==30+attempt
            assert (resume/'compiler-producer/parent-attempt').read_text()==str(attempt)+'\n'
            assert not Path('compiler-producer').exists()
            check('prepare' if attempt==1 else 'retry',[(pending,True)])
        for legacy in (False,True):
            small=read(resume/'pending.json')
            if legacy:del small['receipts']
            write(resume/'pending.json',small)
            write('inventory',inventory(43))
            # Exercise main and its real refresh closure up to the dispatch boundary.
            inspect="""import importlib.util,sys,json,os
from pathlib import Path
spec=importlib.util.spec_from_file_location('coordinator',sys.argv[1])
c=importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
sys.argv=sys.argv[1:]
def dispatch(client,schedule,capacity,units,shards,refresh,**kw):
    assert (client,capacity,units,shards,kw)==(None,7,5,2,{'matrix':True})
    assert schedule.lanes=={0}
    assert schedule.receipts['1'*64]['bytes']==(43 if os.environ['HISTORICAL']=='1' else 32)
    first,middle=refresh('units')
    second,last=refresh('shards')
    assert middle is None and first==second and first['1'*64]['bytes']==43
    assert last=={'lanes':[0],'units':['1'*64],'lane_units':{'0':['1'*64]}}
    Path('observed').write_text('OK')
c.coordinate=dispatch
c.main()
"""
            write('offline/dispatch.py',inspect)
            sh('python3','if [ "$1" = -B ]; then shift; fi\nexec "'+sys.executable+'" -B offline/dispatch.py "$@"')
            write('observed','')
            cmd(real_node,action,'compiler-coordinate',extra={'HISTORICAL':str(int(legacy)),'COMPILER_DISPATCH_MATRICES':'true','COMPILER_MAX_ACTIVE':'7','COMPILER_UNITS_PER_BATCH':'5','COMPILER_SHARDS_PER_BATCH':'2'})
            assert Path('observed').read_text()=='OK'
            sh('python3','exec "'+sys.executable+'" "$@"')
            check('refresh-legacy' if legacy else 'refresh',[(receipts,False)]*(3 if legacy else 1)+[(pending,not legacy)])
        for bad in ('source','inventory','denied'):
            shutil.rmtree(resume,ignore_errors=True)
            write('inventory',inventory(0 if bad=='inventory' else 32))
            write('module-plan.json',plan|dict(source='a'*40,version='lean-modules-'+'a'*40) if bad=='source' else plan)
            msg=cmd(real_node,action,'compiler-coordinate-prepare',fail=True,extra={'GITHUB_RUN_ATTEMPT':'2','GITHUB_REF_PROTECTED':'false' if bad=='denied' else 'true'})
            assert not (resume/'pending.json').exists() and not (resume/'module-plan.json').exists()
            if bad=='denied':assert 'protected dev' in msg
            elif bad=='source':assert ('compiler checkout differs from plan' if phase=='rollback' else 'compiler inputs differ from the checked-out commit') in msg
            else:assert 'invalid compiler cache address' in msg
            check(bad,[] if bad=='denied' else [(pending,True)])
        assert sha(exe)==current['binaries'][target] and sha(report_exe)==selected['components']['report']['binaries'][target]
        phases.append(dict(phase=phase,compiler=sha(exe),report=sha(report_exe),cases=len(results)-first))
    write(temp/'accepted.json',dict(head=selected['base'],platform=target,phases=phases,results=results,tools=release))
    print(phases)
