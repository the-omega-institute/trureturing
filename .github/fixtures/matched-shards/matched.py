from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys

root = Path.cwd()
controls = Path(__file__).resolve().parent
cfg = json.loads((controls / 'selection.json').read_bytes())
receipt = json.loads((controls / 'ring.json').read_bytes())
reference = json.loads((controls / 'index.json').read_bytes())
role = os.environ['SHARD_SUBJECT']
phase = os.environ['SHARD_PHASE']
assert phase in ('seed', 'consume')
tmp = Path(os.environ['RUNNER_TEMP'])
output = tmp / 'matched-evidence'
output.mkdir()
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_ACTIVATE_AGGRESSIVE='1',MISE_YES='1',
                        PYTHONDONTWRITEBYTECODE='1',GITHUB_WORKSPACE=str(root),INPUT_STATE='complete',
                        QUAL_EVIDENCE=str(output))
env['INPUT_REQUIRE-COMPLETE']='true'
node=env['QUAL_NODE']
def check(*args,**opts):
    return subprocess.check_output(list(map(str,args)),cwd=root,env=opts.pop('env',env),**opts)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

head=check('git','rev-parse','HEAD',text=True).strip()
assert head==cfg[role] and check('git','rev-parse','HEAD^{tree}',text=True).strip()==cfg['trees'][head]
assert (root/'Meta/tools-release.json').exists()==(role=='candidate') and not (root/'tools').exists()
reg=root/'.config/mise/conf.d'
check('mise','-q','-C',reg,'install','http:trureturing-interface-inventory',
      env=env|dict(MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml',MISE_CEILING_PATHS=str(reg.parent)))
pin=cfg['original_pin']
archive=tmp/'trureturing-tools.tar.gz'
if role=='candidate':
    check('gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','-p',archive.name,'--output',archive)
    assert sha(archive)==pin['sha256']
    check('tar','-xzf',archive)
    cached=root/'build/tools-releases'/(pin['sha256']+'.tar.gz')
    cached.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(archive,cached)
    codec=root/'tools/scripts/worktree'
else:
    identity_profile=(root/cfg['identity_profile']).parent
    check('mise','-q','-C',identity_profile,'install','http:trureturing-compiler-cache')
    package=Path(check('mise','-q','-C',identity_profile,'where','http:trureturing-compiler-cache',text=True).strip())
    codec=package/'lib/checkpoint/tools/scripts/worktree'
    assert not archive.exists() and not (root/'build/tools-releases').exists()
assert sha(codec/'lean_actions_shards.py')=='36e67905af904710893068c4d3f93a4b65b6bd78d741c3e9efd3b16d4479c934'
sys.path.insert(0,str(codec))
import lean_actions_shards as shards
sdk=tmp/'matched-cache-sdk';sdk.mkdir()
entry=root/cfg['entry'];historical=entry.with_name('qualified-historical.mjs')
historical.write_bytes((controls/'historical-run.mjs').read_bytes())
for name in ('package.json','package-lock.json'):shutil.copy2(entry.parent/name,sdk/name)
subprocess.run(['npm','ci','--ignore-scripts','--omit=dev','--no-audit','--no-fund'],cwd=sdk,env={'PATH':env['PATH'],'HOME':env['HOME']},check=True)
profile=root/cfg['restore_profile'];current=profile.read_bytes();old=(controls/'previous.toml').read_bytes()
build=root/'.lake/build';relative=Path('lib/lean/D5/S0/Carrier/Ring.olean')
assert not build.exists() and sha(root/'D5/S0/Carrier/Ring.lean')==receipt['source']
stage=root/'build/lean-cache/shards';(stage/'payload').mkdir(parents=True,exist_ok=True)
def retired_files():
    cache = root/'build/tools-releases'
    found = list(cache.iterdir()) if cache.exists() else []
    assert not archive.exists() and not (root/'Meta/tools-release.json').exists()
    assert not (root/'tools/scripts/worktree/lean_actions_shards.py').exists()
    expected=json.loads((controls/'registered-clean-workspace.json').read_bytes())
    actual={str(path.relative_to(root)):sha(path) for path in (root/'tools').rglob('*') if path.is_file()}
    assert actual==expected, {'added':sorted(actual.keys()-expected.keys())[:16], 'missing':sorted(expected.keys()-actual.keys())[:16], 'different':sorted(p for p in actual.keys() & expected.keys() if actual[p]!=expected[p])[:16]}

    assert all(path.name=='install.lock' and not path.is_symlink() and path.is_file() and path.stat().st_size==0 for path in found), found
    return [path.name for path in found]

measured={}
def command(label, argv, expected, settings=None):
    use=env|dict(GITHUB_OUTPUT=str(output/(label+'.outputs')))|dict(settings or {})
    so,se=output/(label+'.out'),output/(label+'.err')
    with so.open('wb') as a,se.open('wb') as b:
        rc=subprocess.run(list(map(str,argv)),cwd=root,env=use,stdout=a,stderr=b,timeout=600).returncode
    # Service debug messages can contain expiring signed URLs. Retain the path and status.
    for path in (so, se):
        text=path.read_bytes()
        for name in ('GH_TOKEN','GITHUB_TOKEN','ACTIONS_RUNTIME_TOKEN','ACTIONS_ID_TOKEN_REQUEST_TOKEN'):
            secret=use.get(name)
            if secret:text=text.replace(secret.encode(),b'[redacted]')
        text=re.sub(rb'(https?://[^\s?<>"]+)\?[^\s<>"]+', rb'\1?[redacted]', text)
        path.write_bytes(text)
    measured[label]={'exit':rc,'stdout':sha(so),'stderr':sha(se)}
    if rc!=expected:
        raise RuntimeError((label,rc,so.read_text(errors='replace')[-700:],se.read_text(errors='replace')[-1300:]))
    return so.read_bytes()
def run_action(label, code, script=entry, operation='restore', **settings):
    raw=command(label,[node,script,operation],code,settings)
    assert b'inventory unavailable' not in raw
    if code:return {}
    assert b'no compatible index was found' not in raw
    return dict(line.split('=',1) for line in (output/(label+'.outputs')).read_text().splitlines() if '=' in line)
try:
    for case in ('good','missing','bad'):
        namespace=tmp/('matched-'+role+'-'+case+'-'+env['GITHUB_RUN_ID']);namespace.mkdir()
        env['LEAN_SRC_PATH']=str(namespace);os.environ.update({k:v for k,v in env.items() if k not in ('GH_TOKEN','GITHUB_TOKEN')})
        address_cmd=['mise','-q','-C',str((root/cfg['identity_profile']).parent),'exec','http:trureturing-compiler-cache','--','trureturing-compiler-cache','actions-shard-identity',root,'complete']
        identity=json.loads(command(case+'-identity',address_cmd,0))
        binding=shards.binding(root,'complete');owner=shards.current_owner(root)
        assert identity==(shards.index_addresses(binding)|{'owner':owner})
        index=stage/'index.json';record=reference|dict(owner=owner,binding=binding)
        index.write_text(json.dumps(record)+'\n');assert shards.read_index(index,binding,'complete')==record
        prefix=identity['prefix'];key=identity['snapshot_prefix']+owner['run']+'-'+owner['attempt']
        command(case+'-seed',[node,controls/'test-cache.mjs',sdk,controls,prefix,key,receipt['payload'],case],0)
        if phase=='seed':continue
        if case=='good':
            if role=='candidate':
                original=run_action('historical',0,script=historical)
                assert original['key']==key and original['available']=='1' and original['complete']=='true' and sha(build/relative)==receipt['compiler']
                build.rename(output/'original-build')
            else:
                run_action('historical',1,script=historical)
                assert b'lean_actions_shards.py' in (output/'historical.err').read_bytes()
            assert run_action('lookup',0,operation='lookup')==dict(key=key,visible='1',complete='true')
            for name,params,n,complete in (('full',{},1,True),('ring',{'INPUT_TARGETS':'D5.S0.Carrier.Ring'},1,False),('partial',{'INPUT_TARGETS':'D5.S0.Tower.GoldenGapWord'},0,False)):
                values=run_action(name,0,**params);assert values==dict(key=key,available=str(n),missing='0',complete=str(complete).lower()),values
                if n:assert sha(build/relative)==receipt['compiler'];build.rename(output/(name+'-build'))
                else:assert not build.exists()
            profile.write_bytes(old)
            run_action('rollback',1)
            assert b'actions-shard-install' in (output/'rollback.err').read_bytes() and not build.exists()
            profile.write_bytes(current)
            assert run_action('restored',0)['complete']=='true' and sha(build/relative)==receipt['compiler']
            build.rename(output/'restored-build')
        else:
            values=run_action(case,0);assert values==dict(key=key,available='0',missing='1',complete='false') and not build.exists()
        if role=='retired':
            retired_files()
    (output/'accepted.json').write_text(json.dumps(dict(head=head,tree=cfg['trees'][head],role=role,aggregate_download=archive.exists(),install_files=(retired_files() if role=='retired' else None),measurements=measured,compiler=receipt['compiler'],release=cfg['release']),indent=2)+'\n')
finally:
    historical.unlink();profile.write_bytes(current)
    (output/'measurements.json').write_text(json.dumps(measured,indent=2)+'\n')
