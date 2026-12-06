# The preceding original #235 steps leave the retired tree and its real lean-cache products in place.
restore_profile=fixture/'active/mise.toml'
tool='http:trureturing-compiler-cache'
def binary():
    call('mise','-C',restore_profile.parent,'install',tool)
    return call('mise','-C',restore_profile.parent,'which','trureturing-reference-seed','--tool',tool)
workspace=env['BENCHMARK_PREPARE_WORKSPACE']
ref=json.loads((area/'reference.json').read_bytes())
names=set(ref['names'])
omitted=set(ref['omitted'])
good=restore_profile.read_bytes()
state=host/'.lake/build/lean-inspector'
def invoke(scenario,driver,anchor=None):
    return subprocess.run([binary(),'restore',host,workspace,area/'reference.json',area/scenario,anchor or area/(scenario+'.sha256'),scenario,driver],cwd=host,env=env,capture_output=True,text=True)
def reset():
    for name in ('modules','report-candidates'):
        location=state/name
        if location.exists():shutil.rmtree(location)
def refusal(message,attempt):
    assert attempt.returncode!=0 and message in attempt.stderr,(attempt.returncode,attempt.stdout,attempt.stderr[-2500:])
    assert not (state/'modules').exists() and not (state/'report-candidates').exists()
reset()
fake=area/'wrong-anchor'
fake.write_text('f'*64+'\n')
refusal('downloaded index changed',invoke('remote','lake',fake))
restore_profile.write_bytes((fixture/'previous-restore.toml').read_bytes())
try:
    previous_run=invoke('remote','lake')
    previous_members={p.name[:-4] for p in (state/'modules').glob('*.zip')}
    if previous_run.returncode:
        assert 'installed issuer did not restore the requested report members' in previous_run.stderr and previous_members < names
    else:
        assert set(json.loads(previous_run.stdout))==previous_members==names
    reset()
    restore_profile.write_bytes((fixture/'before-registration.toml').read_bytes())
    refusal('required registration has no files after exclusions',invoke('remote','lake'))
finally:
    restore_profile.write_bytes(good)
    reset()
outputs={}
for scenario in ('remote','partial'):
    expected=names if scenario=='remote' else names-omitted
    descriptor=json.loads((area/scenario/'index.json').read_bytes())
    assert set(descriptor['targets'])==expected
    for driver in ('lake','direct'):
        reset()
        result=invoke(scenario,driver)
        assert result.returncode==0,(scenario,driver,result.stdout[-1800:],result.stderr[-5000:])
        assert set(json.loads(result.stdout))==expected
        members=sorted((state/'modules').glob('*.zip'))
        assert {p.name[:-4] for p in members}==expected
        signature=hashlib.sha256()
        for m in members:
            for f in [m, m.with_name(m.name+'.hash'), m.with_name(m.name+'.trace')]:
                signature.update(f.name.encode()+b'\0'+hashlib.sha256(f.read_bytes()).digest())
        outputs[scenario+'-'+driver]=[len(members),signature.hexdigest()]
    assert outputs[scenario+'-lake']==outputs[scenario+'-direct']
assert not (host/'Meta/tools-release.json').exists()
report=dict(platform=platform.system(),scope=len(names),source=RESTORE_SOURCE,protocol=env['GITHUB_SHA'] if 'GITHUB_SHA' in env else os.environ['GITHUB_SHA'],modes=outputs,anchor_refusal=True,rollback_restored=True,clean_release=True,withdrawn_hits=len(previous_members),previous_refused=bool(previous_run.returncode),before_registration_refused=True)
(out/'restore.json').write_text(json.dumps(report,indent=2)+'\n')
print('RESTORE_ACCEPTED '+json.dumps(report,sort_keys=True),flush=True)

