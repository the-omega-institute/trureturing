"""Acquire the hash-pinned archives named by each historical host, then run the focused caller comparison."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tomllib
import urllib.request
fixture=Path(__file__).resolve().parent
registered=Path.cwd()
lane=os.environ['CALLER_LANE']
config=json.loads((fixture/(lane+'-candidate.json')).read_bytes())
landing=json.loads((fixture/'installations.json').read_bytes())[lane]['installed']
temp=Path(os.environ['RUNNER_TEMP'])
evidence=temp/'live-callers';evidence.mkdir(exist_ok=True)
assets=temp/'supervisor-archives';assets.mkdir(exist_ok=True)
for revision in [config['head'],config['rollback']]:
    raw=subprocess.check_output(['git','show',revision+':'+config['profile']])
    table=tomllib.loads(raw.decode())['tools']['http:trureturing-report-supervisor']
    pin=table['platforms'][('macos' if sys.platform=='darwin' else 'linux')+'-arm64']
    with urllib.request.urlopen(pin['url'],timeout=90) as stream:data=stream.read(32*1024*1024+1)
    assert len(data)<=32*1024*1024
    sha=hashlib.sha256(data).hexdigest();assert pin['checksum']=='sha256:'+sha
    (assets/(sha+'.tar.gz')).write_bytes(data)
out=evidence/'comparison.json'
subprocess.run([sys.executable,fixture/'caller-flow.py','--candidate',fixture/(lane+'-candidate.json'),'--host-repo',registered,
                '--tools-repo',registered/'caller-tools','--upstream-repo',registered/'caller-upstream',
                '--assets',assets,'--landing',landing,'--live-helper',fixture/'live-contract.py',
                '--temp-root',temp/'live-caller-work','--output',out],check=True)
results=json.loads(out.read_bytes())
assert results['lane']==lane and results['system']==platform.system() and len(results['cases'])==16
assert all(v['matched'] for v in results['comparisons'].values())
