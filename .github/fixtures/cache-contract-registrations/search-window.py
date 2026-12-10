"""Exercise the original Python GPU search and verifier against its archived window."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory

fx=Path(__file__).resolve().parent
host=Path.cwd()
work=Path(os.environ['GITHUB_WORKSPACE'])
old=work/'original/tools'
migrated=work/'trureturing-experiments/tools'
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
spec=json.loads((fx/'registration.json').read_bytes())
git=lambda *args:subprocess.check_output(['git',*args],text=True).strip()
assert git('rev-parse','HEAD^{tree}')==spec['selected_tree']
assert git('-C',migrated,'rev-parse','HEAD')==spec['experiment']
report=json.loads((fx/'slab-paper.json').read_bytes())
raw=gzip.decompress(bytes.fromhex((fx/'slab-window.hex').read_text()))
sha=lambda b:hashlib.sha256(b).hexdigest()
expected_hash='1cea755d7428cb45f0a8a5aab2ea2c5fa450eec48a53c85d023ca32362edd3c6'
classified_hash='48221af8551c0c20a9414b34c7d8b508b06945f6e848660a8417713ec10791f8'
assert sha(raw)==expected_hash
output=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations/search'
output.mkdir(parents=True,exist_ok=True)
env=os.environ|{'PYTHONDONTWRITEBYTECODE':'1'}
def call(label,cwd,mode,args):
    p=subprocess.run(['make','--no-print-directory','-C',cwd,'prime-slab-'+mode,*args],env=env,capture_output=True,timeout=1200)
    (output/(label+'.stdout')).write_bytes(p.stdout)
    (output/(label+'.stderr')).write_bytes(p.stderr)
    assert p.returncode==0,(label,p.stderr[-600:],p.stdout[-500:])
    return p.stdout
def summary(label,cwd,mode,args):
    text=call(label,cwd,mode,args)
    brief,=[json.loads(l) for l in text.splitlines() if l.startswith(b'{"artifact"')]
    result=json.loads(Path(brief['artifact']).read_bytes())
    assert result['identity']==identity and result['new_gpu_raw_rows']==0
    assert result['summary']['raw_stream_sha256']==expected_hash
    assert result['summary']['classification_stream_sha256']==classified_hash
    assert result['summary']['by_outcome']=={'negative':456,'inactive':1144}
    return result
result={}
with TemporaryDirectory(prefix='prime slab checkpoint ') as temp:
    seed=Path(temp)/'seed'
    window=seed/'window-148800-148863'
    window.mkdir(parents=True)
    common=['SLAB_FIRST=148800','SLAB_LAST=148863','SLAB_INPUT='+str(fx/'slab-input.json')]
    probe=call('historical-identity',old,'verify',common+['SLAB_STATE='+str(Path(temp)/'identity')])
    brief,=[json.loads(line) for line in probe.splitlines() if line.startswith(b'{"artifact"')]
    identity=json.loads(Path(brief['artifact']).read_bytes())['identity']
    archived_identity=report['identity']
    for key in ('schema','dependencies','kernel_sha256','input_sha256','normalization','precisions','fallback'):
        assert identity[key]==archived_identity[key]
    assert archived_identity['files'].items()<=identity['files'].items()
    for folder in (old,migrated):
        for name,digest in identity['files'].items():
            assert sha((folder/'scripts/agent'/name).read_bytes())==digest
    (output/'identity.json').write_text(json.dumps(identity,indent=2)+'\n')
    base=dict(schema=identity['schema'],identity=identity,first_box=148800,last_box=148863)
    cp='window-148800-148863/checkpoint.json'
    (seed/cp).write_text(json.dumps(base|{'chunks':[]}))
    header=base|{'provenance':dict(source='historical GPU replay',raw_sha256=sha(raw))}
    (window/'raw-148800-148863.jsonl').write_bytes(json.dumps(header).encode()+b'\n'+raw)
    # The old operator writes a real complete checkpoint by recovering all 1600 slots.
    historical=summary('historical-recover',old,'search',common+['SLAB_STATE='+str(seed)])
    assert historical['recovered_gpu_raw_rows']==1600
    fingerprint=sha((seed/cp).read_bytes())
    for stage,cwd in [('selected',migrated),('rollback',old),('restored',migrated)]:
        state=Path(temp)/stage
        shutil.copytree(seed,state)
        args=common+['SLAB_STATE='+str(state)]
        for mode in ('search','verify'):
            receipt=summary(stage+'-'+mode,cwd,mode,args)
            if mode=='verify':assert receipt['verification_replay_rows']==1600
            assert sha((state/cp).read_bytes())==fingerprint
            result[stage+'-'+mode]=dict(raw=expected_hash,classified=classified_hash,
                                       checkpoint=fingerprint,rows=1600,outcome=receipt['summary']['by_outcome'])
    call('original-tests',migrated,'test',[])
    checks=call('original-mutations',migrated,'mutation-test',['SLAB_STATE='+str(Path(temp)/'mutations')])
    mutation,=[json.loads(l) for l in checks.splitlines() if l.startswith(b'{"artifact"')]
    assert mutation['passed'] and mutation['mutations']>0
    result['mutations']=mutation['mutations']
(output/'accepted.json').write_text(json.dumps(result,indent=2)+'\n')
