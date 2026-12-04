"""Exercise the public emitter from a real blueprint in the aggregate-free host checkout."""
from pathlib import Path
import base64
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tomllib

host = Path.cwd()
out = Path(os.environ['RUNNER_TEMP'])/'retired-emit-results'
out.mkdir(exist_ok=True)
sha = os.environ['TEST_HOST_CANDIDATE']
profile = Path('Meta/scribe-emit/mise.toml')
source = Path('Blueprint/D5/S3/Arith/Additive/HooshmandQuestion332.scribe.cs')
markdown = source.with_suffix('').with_suffix('.md')
report = Path('.lake/build/stratalint/scoped-lean-report.json')
manifest = out/'fixture.paths'
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'SCRIBE_DOTNET':str(Path(shutil.which('dotnet')).resolve())}
def digest(buf):
    return hashlib.sha256(buf).hexdigest()
def git(*args):
    return subprocess.check_output(['git',*args])
def write(name,v):
    p=out/name
    t=p.with_suffix('.part');t.write_text(json.dumps(v,indent=2)+'\n');t.replace(p)
base_pin=git('show',sha+':'+str(profile))
baseline=git('show',sha+':'+str(markdown))
assert git('rev-parse','HEAD').decode().strip()==sha
assert len(baseline)==3774 and digest(baseline)=='5fd4ab23226672ffa0c94d960aed3959ab5963074348f258777536fa4882aeff'
assert git('show',sha+':'+str(source))==source.read_bytes()
manifest.write_bytes(os.fsencode(source)+bytes([0]))
cases=json.loads(os.environ['EMIT_CASES'])
rows=[]
def paths():
    return {n:Path(n).exists() for n in ['Meta/tools-release.json','tools','build/tools-releases','tools/.release-sha256','tools/scripts/report/report-supervisor.sh','tools/scripts/report/report-consumer.sh']}
reg=Path('.config/mise/conf.d/reg-interface.toml')
base_reg=git('show',sha+':'+str(reg))
for name,supplied,reg_supplied in cases:
    reg_pin=base64.b64decode(reg_supplied)
    reg.write_bytes(reg_pin)
    pin=base64.b64decode(supplied)
    if name in ('installed-pair','aggregate-present'):
        assert pin==base_pin
    assert not any(paths().values()), (name,paths())
    if name=='aggregate-present':
        aggregate_pin=git('show',sha+'^:Meta/tools-release.json')
        Path('Meta/tools-release.json').write_bytes(aggregate_pin)

    profile.write_bytes(pin)
    original_input=b'<!-- regenerate the historical emitter fixture -->\n'+baseline
    markdown.write_bytes(original_input)
    for extra in ['', '.sha256','.input.attestation','.provenance.json','.materials.zip']:
        Path(str(report)+extra).unlink(missing_ok=True)
    changed=set(git('diff','--name-only').decode().splitlines())
    assert changed==({str(markdown)} | ({str(profile)} if pin!=base_pin else set()) | ({str(reg)} if reg_pin!=base_reg else set())),(name,changed)
    try:
        trace=out/(name+'.log')
        with trace.open('wb') as f:
            rc=subprocess.run(['make','--debug=v','emit','PATHS='+str(manifest)],stdout=f,stderr=subprocess.STDOUT,env=env).returncode
        produced=markdown.read_bytes()
        (out/(name+'.md')).write_bytes(produced)
        lines=trace.read_text(errors='replace').splitlines()
        errors=[t[-1000:] for t in lines if any(k in t.lower() for k in ['error','not found','no such','missing','failed','bannedsymbols','e_ci','install-tools:','does not exist'])]
        uses=[t[-500:] for t in lines if any(k in t for k in ['lean-report-prepare','lean-report-scoped','report-consumer','report-supervisor','install-tools','install-reg-interface','prepare-full'])]
        state=paths()
        tools=sorted(str(p) for p in Path('tools').rglob('*') if p.is_file()) if state['tools'] else []
        artifacts={str(x):{'bytes':x.stat().st_size,'sha256':digest(x.read_bytes())} for x in report.parent.glob(report.name+'*') if x.is_file()}
        row=dict(mode=name,revision=sha,source_digest=digest(source.read_bytes()),pin=tomllib.loads(pin.decode())['tools']['http:trureturing-scribe'],exit=rc,output=digest(produced),bytes=len(produced),changed=produced!=original_input,canonical=produced==baseline,report=artifacts,aggregate=state,generated_tools=tools,diagnostics=errors[-16:],dependencies=uses[-30:])
        rows.append(row)
        write('results.json',dict(sha=sha,platform=platform.system(),rows=rows))
        print(name,'exit',rc,'output',row['output'],'report',list(artifacts),errors[-3:],flush=True)
        if name=='aggregate-present':
            assert state['Meta/tools-release.json']
        else:
            assert not state['Meta/tools-release.json'] and not state['tools/.release-sha256'] and not list(Path('build/tools-releases').glob('*.tar.gz'))
        if rc==0:
            assert produced==baseline and artifacts[str(report)]['bytes']>0
        else:
            assert errors and produced==original_input
    finally:
        markdown.write_bytes(baseline);profile.write_bytes(base_pin);reg.write_bytes(base_reg)
        if name=='aggregate-present':Path('Meta/tools-release.json').unlink()
    # Remove only generated aggregate-free workspace projections for the next case.
    for rel,leaf in [('tools','generated-source'),('build/tools-releases','generated-download-directory')]:
        src=Path(rel)
        if src.exists():
            src.rename(out.parent/(name+'-'+leaf))
assert not git('status','--porcelain')
for row in rows:
    if row['mode'] in ('installed-pair','aggregate-present'):
        assert row['exit']==0 and row['canonical'] and row['report'][str(report)]['bytes']>0,row['mode']
    else:
        assert row['exit']==2 and not row['canonical'] and any(('interface inventory failed' if row['mode']=='reg-rollback' else 'missing prebuilt producer') in x for x in row['diagnostics']),row['mode']
