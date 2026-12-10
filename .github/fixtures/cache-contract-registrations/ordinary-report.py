"""Measure the two live FILEMAP entry points with the ordinary aggregate installed."""
import base64
import json
import os
import platform
import subprocess
from hashlib import sha256
from pathlib import Path

host = Path.cwd()
fixture = host.parent/'controls/.github/fixtures/cache-contract-registrations'
spec = json.loads((fixture/'ordinary-report-binding.json').read_bytes())
out = Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'
out.mkdir()
env = os.environ | {'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),'MISE_ACTIVATE_AGGRESSIVE':'1'}
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
assert git('rev-parse','HEAD') == spec['base']
assert sha256((host/'Meta/tools-release.json').read_bytes()).hexdigest() == spec['lock']
installed = subprocess.run(['make','install-tools'],env=env,capture_output=True,check=True)
(out/'install.stdout').write_bytes(installed.stdout)
(out/'install.stderr').write_bytes(installed.stderr)
observations = {}
for label in ('previous','without-165','without-164','without-both','restored'):
    git('checkout','-q','--detach',spec['base'])
    control = spec['probes'][label]
    if control['patch']:
        patch = out.parent/(label+'.ordinary.patch')
        patch.write_bytes(base64.b64decode((fixture/control['patch']).read_bytes(),validate=True))
        git('apply','--index','--',str(patch))
        git('-c','user.name=Qualification','-c','user.email=qualification@localhost','commit','-qm','Measure ordinary '+label)
    assert git('rev-parse','HEAD^{tree}') == control['tree']
    measured = {}
    for route,argv in [('direct',['make','filemap-conform']),('registered',['make','ci-unit','UNIT=filemap'])]:
        result = subprocess.run(argv,env=env,capture_output=True)
        key = label+'-'+route
        (out/(key+'.stdout')).write_bytes(result.stdout)
        (out/(key+'.stderr')).write_bytes(result.stderr)
        lines = (result.stdout+b'\n'+result.stderr).splitlines()
        findings = sorted(row.decode() for row in lines if row.startswith(b'FILEMAP-'))
        measured[route] = dict(exit=result.returncode,findings=findings)
    observations[label] = dict(tree=control['tree'],routes=measured)
assert observations['previous'] == observations['restored']
assert all(observations[k]['routes'][a]['exit'] == 0 or observations[k]['routes'][a]['findings'] for k in observations for a in ('direct','registered')), observations
(out/'ordinary-report-rows.json').write_text(json.dumps(observations,indent=2)+'\n')
(out/'accepted.json').write_text(json.dumps(dict(arch=platform.machine(),states={},probes=observations),indent=2)+'\n')
