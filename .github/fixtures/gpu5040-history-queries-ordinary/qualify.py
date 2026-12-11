"""Install both versions of the operator guide and execute each documented read-only query."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import sqlite3
import subprocess
import sys

host, previous, fixtures, out = [Path(arg).resolve() for arg in sys.argv[1:]]
out.mkdir(parents=True, exist_ok=True)
spec = json.loads((fixtures / 'binding.json').read_bytes())
program = 'trureturing-gpu5040-history'
tool = 'http:' + program
guide_path = Path('tools/scripts/agent/gpu5040/README.md')
profile_path = Path('Meta/gpu5040-history/mise.toml')
pin_path = Path('Meta/tools-release.json')
def sha(data):
    return sha256(data).hexdigest()

def git(folder, *args):
    return subprocess.check_output(['git', '-C', folder, *args], text=True).strip()

def record(stage, label, run):
    folder = out / stage
    folder.mkdir(exist_ok=True)
    for stream in ('stdout','stderr'):
        (folder / (label + '.' + stream)).write_bytes(getattr(run, stream))
    return {'exit':run.returncode, 'stdout':sha(run.stdout), 'stderr':sha(run.stderr)}

def execute(argv, cwd, env):
    return subprocess.run(argv, cwd=cwd, env=env, capture_output=True, timeout=480)

def install_package(folder, stage, expected, asset):
    assert json.loads((folder / pin_path).read_bytes()) == expected
    assert not (folder / 'tools').exists()
    archive = scratch / (stage + '.tar.gz')
    with archive.open('wb') as dest:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',
                        'repos/the-omega-institute/trureturing-tools/releases/assets/' + str(asset)], stdout=dest, check=True)
    assert sha(archive.read_bytes()) == expected['sha256']
    installer = folder / '.github/scripts/install-tools.py'
    installed = execute([sys.executable,'-I','-B',installer,'--archive',archive], folder, env)
    receipt = record(stage, 'installer', installed)
    assert installed.returncode == 0, installed.stderr
    assert (folder / 'tools/.release-sha256').read_text().strip() == expected['sha256']
    return receipt

def independent_home(stage):
    config = {f'MISE_{key}_DIR':str(scratch/stage/key.lower()) for key in ('DATA','CACHE','STATE','CONFIG')}
    return env | config

def binary(stage, environment):
    args = ['mise', '-C', str((host / profile_path).parent)]
    selected = execute(args + ['install', tool], host, environment)
    record(stage, 'install-reader', selected)
    assert selected.returncode == 0, selected.stderr
    which = execute(args + ['which','--tool',tool,program], host, environment)
    assert which.returncode == 0, which.stderr
    executable = Path(which.stdout.decode().strip())
    actual = sha(executable.read_bytes())
    assert actual in spec['release']['binaries'].values()
    return executable, actual

def commands(guide, selector):
    return [line for line in guide.splitlines() if line.startswith(selector) and '--history-db "$HISTORY"' in line]

def queries(stage, cwd, selected_lines, environment, withdrawn=False):
    assert len(selected_lines) == 3
    response = {}
    for label, line, count in zip(('completed', 'dimension', 'post-conversion'), selected_lines, (1,2,4)):
        run = execute(['bash','-eu','-o','pipefail','-c',line], cwd, environment)
        response[label] = record(stage, label, run)
        if withdrawn:
            assert run.returncode != 0 and not run.stdout and run.stderr, (label,run)
        else:
            assert run.returncode == 0 and not run.stderr,(stage,label,run.stderr)
            result = json.loads(run.stdout)
            assert len(result['trials']) == count
            assert result['verifications'] == list(reversed(samples))
    assert sha(database.read_bytes()) == original_db and not Path(str(database) + '-wal').exists()
    return response

assert git(host, 'rev-parse','HEAD') == spec['head']
assert git(previous, 'rev-parse','HEAD') == spec['base']
assert not git(host,'status','--porcelain') and not git(previous,'status','--porcelain')
with TemporaryDirectory(prefix='GPU5040 operator ledger ') as tmp:
    scratch = Path(tmp)
    database = scratch/'operator history.sqlite3'
    env = os.environ | {'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_QUIET':'1',
                        'MISE_YES':'1','MISE_CEILING_PATHS':str(host.parent),'GPU5040_SHARED_ROOT':str(scratch),
                        'HISTORY':str(database),'PYTHON':sys.executable,'TOOL':str(guide_path.parent)}
    old_install = install_package(previous, 'original', spec['previous'], spec['old_asset'])
    new_install = install_package(host, 'ordinary', spec['selected'], spec['new_asset'])
    old_guide = (previous / guide_path).read_bytes()
    new_guide = (host / guide_path).read_bytes()
    assert sha(old_guide) == spec['old_guide'] and sha(new_guide) == spec['new_guide']
    old_lines = commands(old_guide.decode(), '"$PYTHON" -B "$TOOL/trial_history.py"')
    active_lines = commands(new_guide.decode(), 'mise -C Meta/gpu5040-history ')
    sys.path.insert(0, str((previous / guide_path).parent))
    from trial_history import DDL
    samples = []
    evidence = previous / 'Evidence/D5/S3/Quantum'
    certs = sorted(evidence.glob('Gpu5040*.result.json'))
    assert len(certs) == 6
    with sqlite3.connect(database) as db:
        db.executescript(DDL)
        db.execute('PRAGMA user_version=1')
        for certificate in certs:
            content = json.loads(certificate.read_bytes())
            verification = content['verification']
            assert verification['source'] == 'history.sqlite3 / verifications, selected by candidate_sha256'
            row = dict(candidate_sha256=content['candidate_sha256'],status=verification['status'],
                       result=verification['result'],updated_utc=verification['updated_utc'])
            samples.append(row)
            db.execute('INSERT INTO verifications VALUES(?,?,?,?)',
                       (row['candidate_sha256'],row['status'],json.dumps(row['result'],sort_keys=True),row['updated_utc']))
        for i,(dim,status) in enumerate([(13,'completed'),(24,'running'),(13,'interrupted'),(55,'failed')]):
            descriptor = json.dumps({'dimension':dim,'seed':i},separators=(',',':'),sort_keys=True)
            db.execute('INSERT INTO trials VALUES(?,?,?,?,?,?,?,?,?,?,?)',
                       (str(i),descriptor,status,'/observations/'+str(i),i,'{}',None,'{}','t','t',None))
    original_db = sha(database.read_bytes())
    results = {'original':queries('original', previous, old_lines, env)}
    binaries = {}
    selected = independent_home('installed')
    executable, binaries['ordinary'] = binary('ordinary', selected)
    results['ordinary'] = queries('ordinary', host, active_lines, selected)
    registry = execute([sys.executable,'-B', fixtures/'registry.py',(previous/guide_path).parent,evidence,executable], host, selected)
    extra = record('ordinary','registry',registry)
    assert registry.returncode == 0, registry.stderr
    assert len(registry.stdout.splitlines()) == 11
    # Archive the exact commands before withdrawing the package that carries the operator guide.
    (out/'installed-guide.md').write_bytes(new_guide)
    lock = host / pin_path
    pinned = lock.read_bytes()
    lock.unlink()
    for path in (host/'tools', host/'build/tools-releases'):
        if path.exists():
            path.rename(scratch/('parked-'+path.name))
    assert not (host/guide_path).exists() and not list((host/'build/tools-releases').glob('*.tar.gz'))
    active = host/profile_path
    config = active.read_bytes()
    assert sha(config) == spec['profile']
    isolated = independent_home('independent')
    _, binaries['independent'] = binary('independent', isolated)
    results['independent'] = queries('independent', host, active_lines, isolated)
    active.unlink()
    assert set(git(host,'diff','--name-only').splitlines()) == {str(pin_path), str(profile_path)}
    results['withdrawn'] = queries('withdrawn', host, active_lines, independent_home('withdrawn') | {'MISE_OFFLINE':'1'}, True)
    active.write_bytes(config)
    restored = independent_home('restored')
    _, binaries['restored'] = binary('restored', restored)
    results['restored'] = queries('restored', host, active_lines, restored)
    assert results['original'] == results['ordinary'] == results['independent'] == results['restored']
    assert len(set(binaries.values())) == 1 and not (host/'tools').exists()
    lock.write_bytes(pinned)
    assert not git(host,'status','--porcelain') and not git(previous,'status','--porcelain')
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],old_install=old_install,new_install=new_install,
                results=results,binaries=binaries,registry=extra,db=original_db,
                verification_candidates=[row['candidate_sha256'] for row in samples]),indent=2)+'\n')
