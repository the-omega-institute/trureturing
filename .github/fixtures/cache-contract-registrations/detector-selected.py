"""Compare the old workflow and the host's installed detector on the same Git tree."""
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import sys

fx = Path(__file__).resolve().parent
spec = json.loads((fx/'registration.json').read_bytes())
ref = spec['detector']
host = Path.cwd()
out = Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'/'detector'
out.mkdir()
env = os.environ | dict(PYTHONDONTWRITEBYTECODE='1',MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_YES='1')
def git(*args):
    return subprocess.check_output(['git',*args])
assert git('rev-parse','HEAD^{tree}').decode().strip() == spec['selected_tree']
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
for file,digest in ref['digests'].items():
    assert sha256((fx/file).read_bytes()).hexdigest() == digest
author = subprocess.run([sys.executable,'-B',fx/'author/test_ci_detect.py','-v'],env=env,capture_output=True)
(out/'author.log').write_bytes(author.stdout+author.stderr)
assert author.returncode == 0 and b'\nOK\n' in author.stderr

config = 'Meta/ci-unit-definition'
pin = host/config/'mise.toml'
registry = host/'Meta/ci-units.json'
orig = pin.read_bytes()
canonical = registry.read_bytes()
assert sha256(orig).hexdigest() == ref['profile']
files = out/'changed-paths'
action = out/'actions-output'
native = ['mise','-C',config,'exec','http:chrono-ci','http:trureturing-ci-detect','--','/usr/bin/env','-C',str(host),'trureturing-ci-detect']
legacy = [sys.executable,'-B',str(fx/'ci_detect.py'),'--changed',str(files),'--contract']
base = spec['base']
env.update(GITHUB_OUTPUT=str(action),CI_BASE=base)
first = git('rev-parse','HEAD^').decode().strip()
head = git('rev-parse','HEAD').decode().strip()
ranged = subprocess.run([sys.executable,'-B',fx/'ci_contract.py','--repository',host,'--base',first,'--head',head,'--output',files],env=env,capture_output=True)
assert ranged.returncode == 0 and files.read_bytes() == b'Meta/FILEMAP.toml\0',ranged.stderr
manifest = b''.join(f'notes/input-{i}\0'.encode() for i in range(3001))
cases = {'actual-delta':files.read_bytes(), 'no-changes':b'', 'registry':b'Meta/ci-units.json\0',
         'documentation':b'README.md\0','lean':b'D5/S3/Analytic/Chebyshev/PositivityThreshold.lean\0',
         'after-3000':manifest+b'Meta/ci-units.json\0','bad-tail':manifest+b'bad tail',
         'not-utf8':b'\xff\0','bad-registry':b'README.md\0'}
checks = {}
prefix = b'prior=kept\n'
for state, profile in [('selected',orig),('rollback',(fx/'detector-previous.toml').read_bytes()),('restored',orig)]:
    pin.write_bytes(profile)
    checks[state] = {}
    for case,raw in cases.items():
        files.write_bytes(raw)
        registry.write_bytes(b'{}' if case=='bad-registry' else canonical)
        event = 'pull_request' if case in ('actual-delta','lean','after-3000') else 'push'
        items = {}
        for mode,command in [('historical',legacy),('native',native+[str(files)])]:
            label=state+'-'+case+'-'+mode
            action.write_bytes(prefix)
            proc=subprocess.run(command,env=env|{'GITHUB_EVENT_NAME':event},capture_output=True)
            output=action.read_bytes()
            for name,content in [('stdout',proc.stdout),('stderr',proc.stderr),('actions',output)]:
                (out/(label+'.'+name)).write_bytes(content)
            items[mode]=(proc.returncode,output)
            if case in ('bad-tail','not-utf8','bad-registry'):
                assert proc.returncode==2 and output==prefix,(label,proc.returncode,proc.stderr[-1200:])
            else:
                assert proc.returncode==0 and output.startswith(prefix+b'hits='),(label,proc.returncode,proc.stderr[-1200:])
                report=json.loads(proc.stdout.decode().removeprefix('CI_SELECTION '))
                assert report['candidate']==spec['selected_tree'] and report['base']==base
                assert report['purpose']==('pull-request' if event=='pull_request' else 'push')
                assert report['contract_revision']==sha256(canonical).hexdigest()
                if mode=='historical':
                    expected_report=report
                else:
                    assert report==expected_report,(case,expected_report,report)
        assert items['historical']==items['native'],(case,items)
        checks[state][case]=[items['native'][0],sha256(items['native'][1]).hexdigest()]
    registry.write_bytes(canonical)
    probe=subprocess.run(native+['--current','judge-recipe'],env=env,capture_output=True)
    assert probe.returncode==(2 if state=='rollback' else 0),probe.stderr
    (out/(state+'-judge-recipe.stdout')).write_bytes(probe.stdout)
    (out/(state+'-judge-recipe.stderr')).write_bytes(probe.stderr)
assert checks['selected']==checks['rollback']==checks['restored']
assert (out/'selected-judge-recipe.stdout').read_bytes()==(out/'restored-judge-recipe.stdout').read_bytes()
assert not git('status','--porcelain') and not (host/'tools').exists()
(out/'verified.json').write_text(json.dumps(dict(tree=spec['selected_tree'],cases=checks,author=ref['author'],profile=ref['profile'])))
