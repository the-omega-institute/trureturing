"""Run the public host entries with the issued Tools pin, its predecessor and its restoration."""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess

control = Path(__file__).resolve().parent
contract = json.loads((control / 'contract.json').read_bytes())
out = Path(os.environ['RUNNER_TEMP']) / 'tower-pin-evidence'
out.mkdir()
host = Path.cwd()
env = os.environ | {'MISE_TRUSTED_CONFIG_PATHS': str(host), 'MISE_CEILING_PATHS': str(host.parent),
                    'MISE_ACTIVATE_AGGRESSIVE': '1', 'SCRIBE_DOTNET': shutil.which('dotnet'),
                    'PYTHONDONTWRITEBYTECODE': '1'}
pin = Path('Meta/tools-release.json')
checker = Path('Meta/filemap-producer/mise.toml')
member = Path('tools/TOWER.yaml')
commands = {'install': ['make','install-tools'], 'selftest': ['make','selftest'],
            'installed-selftest': ['make','-C','tools','selftest'],
            'direct': ['make','filemap-conform'], 'registered': ['make','ci-unit','UNIT=filemap']}
sha = lambda raw: hashlib.sha256(raw).hexdigest()


def git(*args):
    return subprocess.check_output(['git', *args])


def measure(label, name, expected=0):
    run = subprocess.run(commands[name], capture_output=True, env=env, timeout=1800)
    for stream in ('stdout', 'stderr'):
        (out / (label + '-' + name + '.' + stream)).write_bytes(getattr(run,stream))
    assert run.returncode == expected, (label, name, run.stdout[-700:], run.stderr[-1200:])
    return {'exit':run.returncode, 'stdout':sha(run.stdout), 'stderr':sha(run.stderr)}


def check(label, head, selected):
    git('checkout', '-q', '--detach', head)
    assert not git('status','--porcelain') and json.loads(pin.read_bytes()) == selected
    result = {name:measure(label, name) for name in commands}
    assert Path('tools/.release-sha256').read_text().strip() == selected['sha256']
    with (Path('build/tools-releases') / (selected['sha256'] + '.tar.gz')).open('rb') as archive:
        assert hashlib.file_digest(archive, 'sha256').hexdigest() == selected['sha256']
    present = contract['number'] == 299 or selected == contract['previous']
    assert member.is_file() == present
    if present:
        assert sha(member.read_bytes()) == contract['tower_digest']
    for command in ('selftest','installed-selftest'):
        stdout = (out / (label + '-' + command + '.stdout')).read_bytes()
        assert b'SELFTEST PASS' in stdout and b'tower=pass' in stdout
    for command in ('direct','registered'):
        for stream in ('stdout','stderr'):
            assert not any(line.startswith(b'FILEMAP-') for line in (out / (label + '-' + command + '.' + stream)).read_bytes().splitlines())
    assert not git('status','--porcelain')
    return {'head':head,'pin':selected,'contains_tower':present,'commands':result}


def main():
    assert platform.machine() in ('aarch64','arm64')
    candidate, base = contract['head'], contract['base']
    assert git('rev-parse','HEAD').decode().strip() == candidate
    assert git('diff','--name-only',base,candidate).decode().splitlines() == [str(pin)]
    git('update-ref','refs/remotes/origin/dev',base)
    rows = {}
    for label, ref, selected in [('original',base,contract['previous']),('selected',candidate,contract['new']),
                                 ('rollback',base,contract['previous']),('restored',candidate,contract['new'])]:
        rows[label] = check(label, ref, selected)
    for command in ('selftest','installed-selftest'):
        outputs = {(out / (label+'-'+command+'.stdout')).read_bytes() for label in rows}
        assert len(outputs) == 1
    if contract['number'] == 302:
        before = checker.read_bytes()
        lines = before.splitlines(keepends=True)
        binding, = [line for line in lines if line.startswith(b'TRURETURING_FILEMAP_ADMISSION_TOWER_SHA256 =')]
        assert contract['tower_digest'].encode() in binding
        checker.write_bytes(before.replace(binding,b'',1))
        git('add','--',str(checker))
        git('-c','user.name=Host qualification','-c','user.email=qualification@invalid','commit','-qm','Withdraw the TOWER binding')
        empty = b'FILEMAP-PATTERN-EMPTY tools/TOWER.yaml: non-run-local FILEMAP pattern matches no tracked repository path'
        denied = {}
        for command in ('direct','registered'):
            denied[command] = measure('withdrawn',command,2)
            lines = [s for stream in ('stdout','stderr') for s in (out / ('withdrawn-'+command+'.'+stream)).read_bytes().splitlines() if s.startswith(b'FILEMAP-')]
            assert lines == [empty], lines
        rows['withdrawn'] = dict(commands=denied)
        git('checkout','-q','--detach',candidate)
        for command in ('direct','registered'):
            measure('binding-restored',command)
    assert not git('status','--porcelain') and git('rev-parse','HEAD').decode().strip()==candidate
    (out / 'result.json').write_text(json.dumps(dict(contract=contract, states=rows, controller=os.environ['GITHUB_SHA']),indent=2)+'\n')


if __name__ == '__main__':
    main()
