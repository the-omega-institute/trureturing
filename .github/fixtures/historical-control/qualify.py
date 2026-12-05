"""Prepare and review the historical issuer around the original workflow steps."""
import base64
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys

area = Path(os.environ['RUNNER_TEMP'])
mode = os.environ['CASE']
scope = int(os.environ['SCOPE'])
work = Path(os.environ['GITHUB_WORKSPACE'])
fixture = Path(__file__).parent
data = json.loads((fixture/'cases.json').read_bytes())
row = data['modes'][mode]
sample = data['samples'][str(scope)]
manifests = ('changed', 'roots', 'documents', 'targets')

def run(*args, cwd=work):
    return subprocess.check_output([str(a) for a in args], cwd=cwd)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def append(variable, value):
    with Path(os.environ['GITHUB_ENV']).open('a') as f:
        f.write(f'{variable}={value}\n')

if sys.argv[1] == 'select':
    assert run('git', 'rev-parse', 'HEAD').decode().strip() == sample['head']
    assert run('git', 'rev-parse', 'HEAD^1').decode().strip() == sample['base']
    candidate = work/'benchmark-candidate'
    assert run('git','rev-parse','HEAD',cwd=candidate).decode().strip() == row['candidate']
    if mode == 'retired':
        run('git','rm','--sparse','Meta/tools-release.json',cwd=candidate)
        run('git','-c','user.email=fixture@invalid','-c','user.name=Fixture','commit','-qm','Withdraw the aggregate from this selected checkout',cwd=candidate)
        assert run('git','diff','--name-only','HEAD^','HEAD',cwd=candidate).decode().splitlines() == ['Meta/tools-release.json']
    sha = run('git','rev-parse','HEAD',cwd=candidate).decode().strip()
    append('CANDIDATE_SHA', sha)
    if row['cgroup']:
        shutil.copyfile(fixture/'report-resource-service.py',area/'report-resource-service.py')
elif sys.argv[1] == 'reference':
    assert os.environ['ACTUAL_PROTOCOL'] == row['source']
    bench = area/'bench'
    for name in manifests:
        (bench/name).write_bytes(base64.b64decode(sample['bytes'][name]))
        assert digest(bench/name) == sample['outputs'][name]
    if mode == 'retired':
        (work/'Meta/tools-release.json').unlink()
    else:
        shutil.copyfile(area/'benchmark-candidate/Meta/tools-release.json',work/'Meta/tools-release.json')
    assert not (work/'tools').exists()
    # Only the shutdown helper is reused, without the mutating candidate shutdown.
    (area/'stop-build-servers.py').write_bytes((fixture/'stop-build-servers.py').read_bytes())
elif sys.argv[1] == 'verify':
    assert os.environ['ACTUAL_PROTOCOL'] == row['source']
    protocol = area/'benchmark-historical-protocol'
    assert run('git','rev-parse','HEAD',cwd=protocol).decode().strip() == row['source']
    assert run('git','rev-parse','HEAD').decode().strip() == sample['head']
    scripts = ['scoped_report.py'] + (['request_cgroup.py','cgroup_launch.c'] if row['cgroup'] else [])
    for n in scripts:
        assert digest(area/n) == row['hashes'][n] == digest(protocol/'tools/benchmarks'/n)
    assert json.loads((work/'Meta/tools-release.json').read_bytes())['source_sha'] == data['historical']['source_sha']
    assert (work/'tools/.release-sha256').read_text().strip() == data['historical']['sha256']
    binary = Path(os.environ['STRATALINT_LEAN_PRODUCER_DLL'])
    assert binary == work/'tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll'
    assert binary.stat().st_size > 0
    invocation = subprocess.run(['dotnet',str(binary)],cwd=work,capture_output=True,text=True)
    assert invocation.returncode == 2 and 'LEAN_PRODUCER_FAILED' in (invocation.stdout + invocation.stderr)
    assert json.loads((area/'historical/plan.json').read_bytes())['base'] == sample['base']
    outputs = {k: digest(area/'historical'/k) for k in manifests}
    assert outputs == sample['outputs']
    print('HISTORICAL_CONTROL_ACCEPTED '+json.dumps(dict(mode=mode,scope=scope,system=platform.system(),machine=platform.machine(),candidate=os.environ['CANDIDATE_SHA'],production=data['head'],source=row['source'],scripts={k:digest(area/k) for k in scripts},historical=sample['head'],dll=digest(binary),outputs=outputs),sort_keys=True),flush=True)

