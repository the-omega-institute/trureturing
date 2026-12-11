"""Run the published actual-xi CPU experiment through the host's original Make target."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess
import sys

host, previous, fixtures, out = [Path(x).resolve() for x in sys.argv[1:]]
out.mkdir(parents=True,exist_ok=True)
spec = json.loads((fixtures/'binding.json').read_bytes())
program = 'trureturing-xi-arb'
tool = 'http:' + program
pin = Path('Meta/tools-release.json')
profile = Path('Meta/xi-arb/mise.toml')
original_report = fixtures/'archived.md'
archive = json.loads(original_report.read_text().split('```json\n')[1].split('\n```')[0])
exact = ('rational_intervals_a_b_d','input_certification','tail','witnesses','coverage','exact_counts',
         'schur_reconstruction_identity_checked_count','classification_sha256','digest_complete_for_requested_interval',
         'all_positive_integer_resolutions_classified','publication_contract')

def sha(data):
    return sha256(data).hexdigest()

def git(folder,*args):
    return subprocess.check_output(['git','-C',folder,*args],text=True).strip()

def run(stage, label, command, cwd, env):
    outcome = subprocess.run(command,cwd=cwd,capture_output=True,env=env,timeout=2400)
    dest = out/stage
    dest.mkdir(exist_ok=True)
    for name in ('stdout','stderr'):
        (dest/(label+'.'+name)).write_bytes(getattr(outcome,name))
    assert outcome.returncode==0,(stage,label,outcome.stderr[-2000:],outcome.stdout[-1200:])
    return outcome

def install(folder, stage, selected, asset, expected_source):
    assert json.loads((folder/pin).read_bytes())==selected and not (folder/'tools').exists()
    tar=scratch/(stage+'-tools.tar.gz')
    with tar.open('wb') as stream:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',
                        'repos/the-omega-institute/trureturing-tools/releases/assets/'+str(asset)],stdout=stream,check=True)
    assert sha(tar.read_bytes())==selected['sha256']
    run(stage,'installer',[sys.executable,'-I','-B',folder/'.github/scripts/install-tools.py','--archive',tar],folder,env)
    assert (folder/'tools/.release-sha256').read_text().strip()==selected['sha256']
    actual=folder/'tools/scripts/agent/xi_quantization.py'
    assert sha(actual.read_bytes())==expected_source

def env_for(stage):
    return env|{'MISE_'+name+'_DIR':str(scratch / 'mise' / stage / name) for name in ('DATA','STATE','CACHE','CONFIG')}

def make(folder,stage,selected):
    settings=env_for(stage)
    state=scratch/('records-'+stage)
    target=scratch/(stage+'-report.md')
    cmd=['make','-C',str(folder/'tools'),'xi-quantization','XI_MODE=cpu','XI_STATE='+str(state),'XI_REPORT='+str(target)]
    outcome=run(stage,'make',cmd,folder,settings)
    summary=json.loads(next(line for line in reversed(outcome.stdout.decode().splitlines()) if line.startswith('{')))
    assert summary['status']==summary['mathematical_status']=='complete'
    runtime_file=Path(summary['runtime_record']).resolve()
    assert runtime_file.parent==state.resolve()
    runtime=json.loads(runtime_file.read_bytes())
    assert runtime['mps']['executed'] is False and runtime['status']=='complete'
    for field in exact:
        assert runtime[field]==archive[field],(stage,field)
    assert set(runtime['controls'])==set(archive['controls'])
    for m,control in runtime['controls'].items():
        assert control=={k:v for k,v in archive['controls'][m].items() if k!='mps'}
    report=json.loads(target.read_text().split('```json\n')[1].split('\n```')[0])
    assert report['status']=='publication_unconfirmed' and all(report[k]==runtime[k] for k in exact)
    digest=runtime['environment'].get('xi_arb_sha256')
    assert runtime['environment']['exact_grid_sha256'] in spec['grid']['binaries'].values()
    if selected:assert digest in spec['release']['binaries'].values()
    else:assert digest is None
    (out/stage/'runtime.json').write_bytes(runtime_file.read_bytes())
    (out/stage/'report.md').write_bytes(target.read_bytes())
    script_tests=run(stage,'selftest',['make','-C',str(folder/'tools'),'xi-quantization-test'],folder,settings)
    assert b'Ran 11 tests' in script_tests.stderr and b'OK' in script_tests.stderr
    return dict(digest=runtime['classification_sha256'],binary=digest,rows=runtime['coverage']['classified_count'],
                snapshot=sha(target.read_bytes()),runtime=sha(runtime_file.read_bytes()))

assert git(host,'rev-parse','HEAD')==spec['head'] and git(previous,'rev-parse','HEAD')==spec['base']
assert not git(host,'status','--porcelain') and not git(previous,'status','--porcelain')
assert sha(original_report.read_bytes())==spec['report_sha256']
with TemporaryDirectory(prefix='xi CPU measurements ') as tmp:
    scratch=Path(tmp)
    env=os.environ|{'PYTHONDONTWRITEBYTECODE':'1','MISE_YES':'1','MISE_QUIET':'1',
                    'MISE_TRUSTED_CONFIG_PATHS':os.pathsep.join(map(str,(previous,host))),'MISE_CEILING_PATHS':str(host.parent),
                    'GPU5040_SHARED_ROOT':str(scratch/'shared'),'UV_CACHE_DIR':str(scratch/'uv-cache')}
    install(previous,'original',spec['previous'],spec['old_asset'],spec['old_source'])
    install(host,'ordinary',spec['selected'],spec['new_asset'],spec['new_source'])
    states={'original':make(previous,'original',False),'ordinary':make(host,'ordinary',True)}
    active=host/profile
    config=active.read_bytes()
    assert sha(config)==spec['profile']
    active.unlink()
    assert git(host,'diff','--name-only')==str(profile)
    states['withdrawn']=make(host,'withdrawn',False)
    active.write_bytes(config)
    states['restored']=make(host,'restored',True)
    assert states['restored']['binary']==states['ordinary']['binary']
    lock=host/pin
    lock_bytes=lock.read_bytes()
    lock.unlink()
    for path in (host/'tools',host/'build/tools-releases'):
        if path.exists():
            path.rename(scratch/('removed-'+path.name))
    assert not (host/'tools').exists() and not list((host/'build/tools-releases').glob('*.tar.gz'))
    independent=env_for('independent')
    args=['mise','-C',str(active.parent)]
    run('independent','install',args+['install',tool],host,independent)
    location=Path(run('independent','where',args+['where',tool],host,independent).stdout.decode().strip())
    binary=location/'_trureturing_xi_arb.abi3.so'
    assert sha(binary.read_bytes())==states['ordinary']['binary']
    checked=run('independent','archive',['uv','run','--python','3.12','--with','python-flint==0.8.0','python','-IB',fixtures/'archive.py',binary,previous/'tools/scripts/agent',original_report],host,independent)
    lines=[line for line in checked.stdout.splitlines() if b'certified at' in line]
    assert len(lines)==7 and any(b'128 bits, 100 digits, certified at 512 bits' in l for l in lines)
    rows=dict(precision_combinations=len(lines),sha256=sha(binary.read_bytes()))
    assert git(host,'diff','--name-only')==str(pin) and not (host/'tools').exists()
    lock.write_bytes(lock_bytes)
    assert not git(host,'status','--porcelain') and not git(previous,'status','--porcelain')
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states,independent=rows),indent=2)+'\n')
