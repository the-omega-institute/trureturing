import filecmp
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

module = 'D5/S3/ConceptDynamics/InformationEscapeHierarchy/StructuralArena.lean'
root = Path.cwd()
area = Path(os.environ['RUNNER_TEMP']) / 'frozen-comparison'
area.mkdir()
state_dir = root / 'Golden/Frozen/state'
record = state_dir / (module + '.json')
config = Path('Meta/frozen-refresh/mise.toml')
fixture = Path(sys.argv[1])
baseline = config.read_bytes()
candidate = (fixture / 'mise.toml').read_bytes()
original = json.loads(record.read_bytes())
fields = ('libraries', 'axioms', 'strict_omega')
start = {'statement_id': original['statement_id'], 'declarations': [
    {k:v for k,v in declaration.items() if k not in fields} for declaration in original['declarations']]}
def encoded(value):
    return (json.dumps(value, separators=(',',':'), ensure_ascii=False)+'\n').encode()
def sha(data):
    return hashlib.sha256(data).hexdigest()
source = encoded(start)
print(f"module={module} statement={original['statement_id']} declarations={len(start['declarations'])}", flush=True)
state_dir.rename(area / 'all-records')
record.parent.mkdir(parents=True)
record.write_bytes(source)
shim = area / 'bin'
shim.mkdir()
shutil.copyfile(fixture/'observe-dotnet', shim/'dotnet')
(shim/'dotnet').chmod(0o755)
shutil.copyfile(fixture/'observe-bash', shim/'bash')
(shim/'bash').chmod(0o755)
env = os.environ.copy()
env.update(FROZEN_REAL_DOTNET=shutil.which('dotnet'), PATH=str(shim)+os.pathsep+env['PATH'])
assert 'STRATALINT_SCOPED_REPORT_DRIVER' not in env and 'STRATALINT_REPORT_FACT_SELECTION' not in env
def invoke(label, okay, match):
    capture = area / label
    capture.mkdir()
    with (capture/'make.log').open('wb') as log:
        run = subprocess.run(['make','frozen-refresh'], env={**env, 'FROZEN_REPORT_CAPTURE':str(capture)}, stdout=log, stderr=subprocess.STDOUT)
    output = (capture/'make.log').read_text(errors='replace')
    print(f"{label} rc={run.returncode}\n"+'\n'.join(output.splitlines()[-14:]), flush=True)
    assert (run.returncode == 0) == okay and match in output, f"{label} failed contract; see full make.log"
    return run.returncode
receipts = {}
for version, contents in [('original',baseline),('candidate',candidate),('rollback',baseline)]:
    if version == 'candidate':
        tools_pin = Path('Meta/tools-release.json')
        current = json.loads(tools_pin.read_bytes())
        paired = json.loads((fixture/'tools-release.json').read_bytes())
        assert current['source_sha'] == 'a7985b1df1fda32edec2877343d7bd0494961163'
        assert paired['source_sha'] == '527fe0f7dfa0129d568fca64ac5091faa5df7361'
        tools_pin.write_bytes((fixture/'tools-release.json').read_bytes())
    config.write_bytes(contents)
    subprocess.run(['mise','trust','Meta/frozen-refresh/mise.toml'],check=True)
    record.write_bytes(source)
    receipt = {}
    decls = tomllib.loads(contents.decode())['tools']['http:trureturing-frozen-refresh']
    print(f"version={version} pin={decls['version']} hash={sha(contents)}", flush=True)
    receipt['success'] = invoke(version,True,'FROZEN_REFRESH_OK selectors=1')
    callers = [json.loads(line) for line in (area/version/'measurement-callers.jsonl').read_text().splitlines()]
    assert len(callers) == 1, callers
    assert ('measure-dependencies' in callers[0]) == (version == 'candidate'), callers
    assert ('frozen-dependencies.sh' in callers[0]) == (version != 'candidate'), callers
    data = record.read_bytes()
    annotated = json.loads(data)
    assert annotated['statement_id'] == start['statement_id']
    assert [{k:v for k,v in d.items() if k not in fields} for d in annotated['declarations']] == start['declarations']
    measured = sum(any(k in d for k in fields) for d in annotated['declarations'])
    assert measured > 0
    (area/version/'state.json').write_bytes(data)
    before = record.stat().st_mtime_ns
    invoke(version+'-repeat',True,'FROZEN_REFRESH_OK selectors=1')
    assert record.read_bytes()==data and record.stat().st_mtime_ns==before
    rejected = {**start,'statement_id':'sha256:'+'0'*64}
    record.write_bytes(encoded(rejected))
    receipt['pin'] = invoke(version+'-bad-pin',False,'pin or declaration inventory does not match')
    assert record.read_bytes()==encoded(rejected)
    link=state_dir/'Bad.lean.json'
    link.symlink_to(record)
    receipt['symlink'] = invoke(version+'-symlink',False,'FROZEN_REFRESH_INVALID state path')
    link.unlink()
    record.unlink()
    receipt['empty'] = invoke(version+'-empty',True,'FROZEN_REFRESH_OK selectors=0')
    (area / version / 'receipt.json').write_text(json.dumps(receipt,sort_keys=True))
    receipts[version]=receipt
    print(f"{version} measured={measured} unchanged_mtime_ns={before} state_sha256={sha(data)}", flush=True)
    for path in sorted((area/version).glob('report.json*')):
        print(f'{version} {path.name} {sha(path.read_bytes())}', flush=True)
for name in ('state.json','report.json','report.json.materials.zip','report.json.provenance.json','report.json.input.attestation','report.json.sha256','receipt.json'):
    old=(area/'original'/name).read_bytes()
    for version in ('candidate','rollback'):
        assert (area/version/name).read_bytes()==old, f'{name} differs for {version}'
print('FROZEN_COMPARISON_OK',flush=True)
