"""Exercise the published audit via the old saved-window Make verifier and by itself."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shutil
import subprocess
import sys

host,previous,fixtures,dataset,out = [Path(v).resolve() for v in sys.argv[1:]]
out.mkdir(parents=True,exist_ok=True)
spec=json.loads((fixtures/'binding.json').read_bytes())
profile=Path('Meta/prime-slab-kernel/mise.toml')
pin=Path('Meta/tools-release.json')
program='trureturing-prime-slab-kernel'
def digest(path):return sha256(path.read_bytes()).hexdigest()
def git(folder,*cmd):return subprocess.check_output(['git','-C',folder,*cmd],text=True).strip()
def run(stage,name,cmd,cwd,env,code=0,input=None):
    folder=out/stage;folder.mkdir(parents=True,exist_ok=True)
    proc=subprocess.run(cmd,cwd=cwd,env=env,input=input,capture_output=True,timeout=3000)
    (folder/(name+'.stdout')).write_bytes(proc.stdout)
    (folder/(name+'.stderr')).write_bytes(proc.stderr)
    assert proc.returncode==code,(stage,name,proc.returncode,proc.stderr[-2000:])
    return proc.stdout
def install(folder,stage,lock,asset,sources):
    archive=scratch/(stage+'.tar.gz')
    with archive.open('wb') as stream:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream','repos/the-omega-institute/trureturing-tools/releases/assets/'+str(asset)],check=True,stdout=stream)
    assert digest(archive)==lock['sha256'] and json.loads((folder/pin).read_bytes())==lock
    run(stage,'install',[sys.executable,'-I','-B',folder/'.github/scripts/install-tools.py','--archive',archive],folder,env)
    for path,expected in sources.items():assert digest(folder/path)==expected
def settings(stage):
    return env|{'MISE_'+v+'_DIR':str(scratch/'mise'/stage/v) for v in ('CONFIG','CACHE','DATA','STATE')}
def exercise(folder,stage,selected,direct=False):
    selected_env=settings(stage)
    target=['make','--no-print-directory','-C',str(folder/'tools'),'prime-slab-verify','SLAB_FIRST=3072','SLAB_LAST=3072','SLAB_CHUNK=1','SLAB_PRECISIONS=128,256','SLAB_STATE='+str(state),'SLAB_INPUT='+str(corners),'SLAB_INPUT_SHA='+digest(corners)]
    if direct:
        resolve=['mise','-q','-C',str((folder/profile).parent),'exec','http:'+program,'--','sh','-c','command -v '+program+'.py']
        exe=run(stage,'resolve',resolve,folder,selected_env).decode().strip()
        target=['uv','run','--python','3.12','--with','torch==2.8.0','--with','numpy==2.0.2','--with','python-flint==0.8.0','python',exe,'verify','--first-box','3072','--last-box','3072','--chunk-boxes','1','--precisions','128,256','--state-dir',str(state),'--input',str(corners),'--input-sha256',digest(corners)]
    else:
        for name in ('prime-slab-search','prime-slab-device-test','prime-slab-verify'):
            make=target.copy();make[4]=name
            make.insert(1,'-n'); rendered=run(stage,'make-'+name,make,folder,selected_env)
            assert (b'command -v trureturing-prime-slab-kernel.py' in rendered)==selected
    process=run(stage,'replay',target,folder,selected_env)
    result=json.loads(process.splitlines()[-1])
    report_path=Path(result['artifact'])
    evidence=json.loads(report_path.read_bytes())
    assert result['exit_code']==evidence['exit_code']==0 and evidence['status']=='certified_window'
    assert evidence['new_gpu_raw_rows']==0 and evidence['verification_replay_rows']==25
    assert evidence['summary']['cpu_evaluated_active']==6 and evidence['summary']['completed_rows']==25
    assert digest(checkpoint)==checkpoint_sha
    binding=evidence.get('issued_kernel')
    if selected:
        assert binding['module_sha256'] in spec['release']['modules'].values() and binding['kernel_sha256']==evidence['identity']['kernel_sha256']
        assert binding['driver_sha256']==spec['release']['driver']
    else:assert binding is None
    shutil.copyfile(report_path,out/stage/'receipt.json')
    # The same state deliberately fails publication after rechecking all of its saved rows.
    summary=state/'summary.json';backup=summary.read_bytes();summary.unlink();summary.mkdir()
    try:
        result=json.loads(run(stage,'rejected',target,folder,selected_env,1 if direct else 2).splitlines()[-1])
        error=json.loads(Path(result['artifact']).read_bytes())
        assert result['exit_code']==error['exit_code']==1 and error['status']=='failed'
        assert 'IsADirectoryError' in error['error'] and error['verification_replay_rows']==25
        assert error.get('issued_kernel')==binding and digest(checkpoint)==checkpoint_sha
        shutil.copyfile(result['artifact'],out/stage/'rejection.json')
    finally:
        summary.rmdir();summary.write_bytes(backup)
    return dict(checkpoint=checkpoint_sha,identity=evidence['identity'],module=binding,summary=evidence['summary'])
assert git(host,'rev-parse','HEAD')==spec['head'] and git(previous,'rev-parse','HEAD')==spec['base']
with TemporaryDirectory(prefix='returned rows ') as tmp:
    scratch=Path(tmp)
    env=os.environ|dict(PYTHONDONTWRITEBYTECODE='1',MISE_YES='1',MISE_QUIET='1',MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),UV_CACHE_DIR=str(scratch/'uv'),GPU5040_SHARED_ROOT=str(scratch/'shared'))
    install(previous,'original',spec['previous'],spec['old_asset'],spec['old_sources'])
    install(host,'selected',spec['selected'],spec['new_asset'],spec['new_sources'])
    for checkout in (previous,host):
        assert digest(checkout/'tools/scripts/agent/prime_slab_search.py')==spec['operator']
        assert digest(checkout/'tools/scripts/agent/prime_slabs/exact.py')==spec['auditor']
    prepared=scratch/'state from original';prepared.mkdir()
    create="import sys; from pathlib import Path; sys.path.insert(0,sys.argv[1]); import test_prime_slab_search as t; t.verification_fixture(Path(sys.argv[2]))"
    run('original','prepare',['uv','run','--python','3.12','--with','torch==2.8.0','--with','numpy==2.0.2','--with','python-flint==0.8.0','python','-B','-c',create,str(previous/'tools/scripts/agent'),str(prepared)],previous,env)
    state=prepared/'run';corners=prepared/'input.json'
    checkpoint=state/'window-3072-3072/checkpoint.json';checkpoint_sha=digest(checkpoint)
    states={'original':exercise(previous,'original',False),'selected':exercise(host,'selected',True)}
    cfg=(host/profile).read_bytes();assert digest(host/profile)==spec['profile']
    (host/profile).unlink();assert git(host,'diff','--name-only')==str(profile)
    states['withdrawn']=exercise(host,'withdrawn',False)
    (host/profile).write_bytes(cfg)
    states['restored']=exercise(host,'restored',True)
    for row in states.values():
        assert row['identity']==states['original']['identity'] and row['summary']==states['original']['summary']
    assert states['selected']['module']==states['restored']['module']
    lock=host/pin;original_lock=lock.read_bytes();lock.unlink()
    for p in (host/'tools',host/'build/tools-releases'):
        if p.exists():p.rename(scratch/('retired-'+p.name))
    states['independent']=exercise(host,'independent',True,True)
    assert states['independent']['summary']==states['original']['summary']
    assert not (host/'tools').exists() and git(host,'diff','--name-only')==str(pin)
    lock.write_bytes(original_lock)
    assert not git(host,'status','--porcelain') and not git(previous,'status','--porcelain')
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states),indent=2)+'\n')
