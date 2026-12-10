"""Reaudit the original GPU window on a retired checkout, using the actual root Make target."""
import gzip, hashlib, json, os, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory

fx = Path(__file__).resolve().parent
spec = json.loads((fx/'registration.json').read_bytes())
release = spec['kernel']
assert subprocess.check_output(['git','rev-parse','HEAD^{tree}'],text=True).strip()==spec['selected_tree']
assert not Path('tools').exists() and not Path('Meta/tools-release.json').exists()
pin=Path('Meta/prime-slab-kernel/mise.toml')
out=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations/kernel'
out.mkdir()
paper=json.loads((fx/'slab-paper.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
rows=gzip.decompress(bytes.fromhex((fx/'slab-window.hex').read_text()))
assert sha(rows)==release['metal']['raw_sha256']
identity=paper['identity']|{'python':sys.version.split()[0]}
assert identity['kernel_sha256']=='1305d0a1c9afd3d986f0d435ec3e8205d916ae951ff84420183e7ba1861b3e9d'
source=pin.read_bytes()
summary={}
with TemporaryDirectory() as tmp:
    root=Path(tmp).resolve()
    state=root/'saved';window=state/'window-148800-148863';window.mkdir(parents=True)
    cp=window/'checkpoint.json'
    base=dict(schema=identity['schema'],identity=identity,first_box=148800,last_box=148863)
    cp.write_text(json.dumps(base|{'chunks':[]}))
    header=dict(base,provenance=dict(source='historical GPU replay',raw_sha256=sha(rows)))
    (window/'raw-148800-148863.jsonl').write_bytes(json.dumps(header).encode()+b'\n'+rows)
    args=['SLAB_FIRST=148800','SLAB_LAST=148863','SLAB_STATE='+str(state),'SLAB_INPUT='+str(fx/'slab-input.json')]
    for stage in ('selected','withdrawn','restored'):
        env=os.environ|{'MISE_'+k+'_DIR':str(root/stage/k) for k in ('DATA','CACHE','STATE','CONFIG')}
        env.update(MISE_TRUSTED_CONFIG_PATHS=str(Path.cwd()),MISE_QUIET='1',MISE_YES='1',PYTHONDONTWRITEBYTECODE='1')
        if stage=='withdrawn':pin.unlink();env['MISE_OFFLINE']='1'
        else:pin.write_bytes(source)
        for target in ('search','verify'):
            r=subprocess.run(['make','--no-print-directory','prime-slab-'+target,*args],env=env,capture_output=True,timeout=1800)
            (out/(stage+'-'+target+'.log')).write_bytes(r.stdout+r.stderr)
            if stage=='withdrawn':
                assert r.returncode and r.stderr and not r.stdout.strip().startswith(b'{"artifact"')
                continue
            assert r.returncode==0,(stage,target,r.stderr[-900:])
            brief=json.loads(next(l for l in r.stdout.splitlines() if l.startswith(b'{"artifact"')))
            receipt=json.loads(Path(brief['artifact']).read_bytes())
            assert receipt['identity']==identity and receipt['new_gpu_raw_rows']==0
            assert receipt['issued_kernel']['kernel_sha256']==identity['kernel_sha256']
            assert receipt['issued_kernel']['module_sha256'] in release['modules'].values()
            assert receipt['issued_kernel']['driver_sha256']==release['driver']
            counts=receipt['summary']
            assert counts['raw_stream_sha256']==release['metal']['raw_sha256'] and counts['classification_stream_sha256']==release['metal']['classified_sha256']
            if stage=='selected' and target=='search':assert receipt['recovered_gpu_raw_rows']==1600
            if target=='verify':assert receipt['verification_replay_rows']==1600
            summary[stage+'-'+target]=dict(raw=counts['raw_stream_sha256'],classified=counts['classification_stream_sha256'],outcome=counts['by_outcome'],component=receipt['issued_kernel'])
        if stage=='selected':expected=sha(cp.read_bytes())
        assert sha(cp.read_bytes())==expected
assert not subprocess.check_output(['git','status','--porcelain'])
(out/'accepted.json').write_text(json.dumps(summary,indent=2)+'\n')
