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
config = Path('Meta/report-prepare/mise.toml')
tools_pin = Path('Meta/tools-release.json')
prior_config = config.read_bytes() if config.is_file() else None
fixture = Path(sys.argv[1])
original_tools = tools_pin.read_bytes()
new_tools = (fixture / 'tools-release.json').read_bytes()
assert json.loads(original_tools)['source_sha'] == '527fe0f7dfa0129d568fca64ac5091faa5df7361'
assert json.loads(new_tools)['source_sha'] == 'e34a010050edab74859b5be9730c19234cac1bb6'
candidate = (fixture / 'mise.toml').read_bytes()
assert prior_config is None or prior_config == candidate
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
env = os.environ.copy()
env.update(FROZEN_REAL_DOTNET=shutil.which('dotnet'), PATH=str(shim)+os.pathsep+env['PATH'])
assert 'STRATALINT_SCOPED_REPORT_DRIVER' not in env and 'STRATALINT_REPORT_FACT_SELECTION' not in env
targets = module.removesuffix('.lean').replace('/','.')
def invoke(label, okay, match, *, command=None, overrides=None, trace=False):
    command = command or ['make','frozen-refresh']
    if trace:
        command = ['strace','-f','-qq','-e','trace=execve','-s','280','-o',str(area/(label+'.execve')), *command]
    capture = area / label
    capture.mkdir()
    with (capture/'make.log').open('wb') as log:
        run = subprocess.run(command, env={**env, **(overrides or {}), 'FROZEN_REPORT_CAPTURE':str(capture)}, stdout=log, stderr=subprocess.STDOUT)
    output = (capture/'make.log').read_text(errors='replace')
    print(f"{label} rc={run.returncode}\n"+'\n'.join(output.splitlines()[-14:]), flush=True)
    assert (run.returncode == 0) == okay and match in output, f"{label} failed contract; see full make.log"
    if trace:
        log = area / (label+'.execve')
        calls = []
        unfinished = set()
        for line in log.open():
            if '/trureturing-report-prepare",' in line or ('<... execve resumed>' in line and line.split()[0] in unfinished):
                pid = line.split()[0]
                if '<unfinished ...>' in line:
                    unfinished.add(pid)
                elif line.rstrip().endswith('= 0'):
                    calls.append(line)
                    unfinished.discard(pid)
                else:
                    unfinished.discard(pid)
        log.unlink()
        assert bool(calls) == label.startswith('candidate'), (label, calls)
        (capture/'prepare-execution.txt').write_text(''.join(calls))
        print(f'{label} verified prepare executions={len(calls)}', flush=True)
    return run.returncode
receipts = {}
for version in ('original','candidate','rollback'):
    if version != 'original':
        tools_pin.write_bytes(new_tools)
    if version == 'candidate':
        config.parent.mkdir(parents=True, exist_ok=True)
        config.write_bytes(candidate)
        subprocess.run(['mise','trust',str(config)],check=True)
    elif version == 'rollback':
        if prior_config is None:
            config.unlink()
        else:
            assert config.read_bytes() == prior_config
            tools_pin.write_bytes(original_tools)
    record.write_bytes(source)
    subprocess.run(['make','install-tools'], check=True)
    subprocess.run(['make','-C','tools','dotnet','DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj'], check=True)
    assert Path(env['STRATALINT_LEAN_PRODUCER_DLL']).is_file()
    print(f"version={version} tools_source={json.loads(tools_pin.read_bytes())['source_sha']} prepare_profile={config.is_file()}", flush=True)
    # Pin activation and the guarded compilation are both observed through the normal Make entry.
    # Direct evidence of exec distinguishes working compilation from incidental cache hits.
    prepare = ['make','lean-report-prepare','LEAN_TARGETS='+targets]
    receipt = {}
    receipt['prepare'] = invoke(version+'-prepare',True,'',command=prepare,trace=True)
    receipt['option'] = invoke(version+'-option',False,'argument --targets: expected one argument',command=['make','lean-report-prepare','LEAN_TARGETS=--help'])
    receipt['bad_dll'] = invoke(version+'-bad-dll',False,'missing prebuilt Lean producer DLL',command=prepare,overrides={'STRATALINT_LEAN_PRODUCER_DLL':'relative.dll'})
    receipt['equals_option'] = invoke(version+'-literal-option',False,'argument --targets: expected one argument',command=['python3','-B','tools/lean-inspector/build_inputs.py','prepare','--targets=--help'])
    receipt['success'] = invoke(version,True,'FROZEN_REFRESH_OK selectors=1',trace=True)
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
