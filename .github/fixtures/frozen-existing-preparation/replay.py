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
shutil.copyfile(fixture/'observe-python', shim/'python3')
(shim/'python3').chmod(0o755)
shutil.copyfile(fixture/'observe-bash',shim/'bash')
(shim/'bash').chmod(0o755)
env = dict(os.environ, FROZEN_REAL_PYTHON=shutil.which('python3'))
env.update(FROZEN_REAL_DOTNET=shutil.which('dotnet'), PATH=str(shim)+os.pathsep+env['PATH'])
assert 'STRATALINT_SCOPED_REPORT_DRIVER' not in env and 'STRATALINT_REPORT_FACT_SELECTION' not in env
def invoke(label, okay, match):
    capture = area / label
    capture.mkdir()
    command = ['make', 'frozen-refresh']
    traced = label in ('original', 'candidate', 'rollback')
    if traced:
        command = ['strace', '-f', '-qq', '-e', 'trace=execve', '-s', '280', '-o', str(capture/'execve.log'), *command]
    with (capture/'make.log').open('wb') as log:
        run = subprocess.run(command, env={**env, 'FROZEN_REPORT_CAPTURE':str(capture)}, stdout=log, stderr=subprocess.STDOUT)
    output = (capture/'make.log').read_text(errors='replace')
    print(f"{label} rc={run.returncode}\n"+'\n'.join(output.splitlines()[-14:]), flush=True)
    assert (run.returncode == 0) == okay and match in output, f"{label} failed contract; see full make.log"
    if traced:
        trace = capture / 'execve.log'
        calls, waiting = [], set()
        with trace.open() as lines:
            for line in lines:
                pid = line.split()[0]
                if '/trureturing-report-prepare",' in line or (pid in waiting and '<... execve resumed>' in line):
                    if '<unfinished ...>' in line:
                        waiting.add(pid)
                    else:
                        waiting.discard(pid)
                        if line.rstrip().endswith('= 0'):
                            calls.append(line)
        trace.unlink()
        assert len(calls) == 1, (label, calls)
        (capture/'native-prepare.txt').write_text(''.join(calls))
        observed = capture/'python-prepare.jsonl'
        bridges = observed.read_text().splitlines() if observed.exists() else []
        assert len(bridges) == (0 if label == 'candidate' else 1), (label, bridges)
        print(f'{label} native preparations={len(calls)} Python prepare calls={len(bridges)}', flush=True)
    return run.returncode

config.write_bytes(candidate)
subprocess.run(['mise','trust','Meta/frozen-refresh/mise.toml'],check=True)
# The candidate is #93; preserve the original state before its ordinary refresh.
capture=area/'candidate'
invoke('candidate',True,'FROZEN_REFRESH_OK selectors=1')
(capture/'before-state.json').write_bytes(source)
(capture/'state.json').write_bytes(record.read_bytes())
assert sha(record.read_bytes())=='546f265cd128706b75ab3f508439e8ccb6e5640b09a8a9d4d157a1446cc61670'
assert sha((capture/'report.json').read_bytes())=='0ae06a59f71a60cc05c14fdcc57da98b7d000ade6d92801919928711b8bc4543'
request=capture/'request.json'
raw=json.loads((capture/'raw-response.json').read_bytes())
outer=json.loads((capture/'measurement-caller.json').read_bytes())
assert outer[-2].endswith('/request.json') and outer[-1].endswith('/response.json'),outer
assert 'measure-dependencies' in outer or 'tools/scripts/agent/frozen-dependencies.sh' in outer,outer
subprocess.run([*outer[:-2],str(request),str(capture/'response.json')],env=os.environ,check=True)
response=json.loads((capture/'response.json').read_bytes())
assert json.loads(request.read_bytes())==[module[:-5].replace('/','.')]
assert len(raw)==len(response)==1 and raw[0]['module']==response[0]['module']==module[:-5].replace('/','.')
assert raw[0]['declarations']==response[0]['declarations']
assert all(response[0][k]==v for k,v in raw[0].items())
before_state=json.loads(source);after=json.loads(record.read_bytes())
assert len(before_state['declarations'])==len(after['declarations'])==76
assert [{k:v for k,v in i.items() if k not in fields} for i in after['declarations']]==before_state['declarations']
assert all('libraries' in i and 'axioms' in i for i in after['declarations'])
print('MEASUREMENT_ARTIFACT_OK',len(response[0]['declarations']),flush=True)
