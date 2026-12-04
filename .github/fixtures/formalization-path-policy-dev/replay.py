"""Read the documented sources in a clean checkout and compare with the installed historical judge."""
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import subprocess
import tomllib

out = Path(os.environ['RUNNER_TEMP']) / 'capacity-results'
out.mkdir()
root = Path.cwd()
guide = Path('skills/codex-formalize/SKILL.md')
old_location = 'tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.cs'
revs = {key: os.environ['HOST_' + key.upper()] for key in ('base','head','retired','rollback')}
names = {'RepositoryPathPolicy.cs', 'RepositoryPathPolicy.Paths.cs', 'RepositoryPathPolicy.Reg.cs', 'RepositoryPathPolicy.ExperimentalMaterials.cs'}
rows = {}
def git(*args):
    return subprocess.check_output(['git', *args], text=True).strip()
def checkout(ref):
    git('switch', '--quiet', '--detach', revs[ref])
    assert not git('status', '--porcelain')
def inspect(label, damaged=False):
    doc = guide.read_text()
    if '`' + old_location + '`' in doc:
        original = Path(old_location)
        paths = list(original.parent.glob('RepositoryPathPolicy*.cs')) if original.exists() else []
    else:
        code, = [block for block in re.findall(r'```sh\n(.*?)\n\s*```', doc, re.S) if 'engine_package=$(mise ' in block]
        env = os.environ.copy()
        if damaged:
            env.update(MISE_CACHE_DIR=str(out/'bad-cache'), MISE_DATA_DIR=str(out/'bad-data'))
        call = subprocess.run(['/bin/sh','-c',code],env=env,capture_output=True)
        (out/(label+'.stderr')).write_bytes(call.stderr)
        if damaged:
            assert call.returncode and b'Checksum mismatch' in call.stderr and b'sha256:'+b'0'*64 in call.stderr
            assert not call.stdout.strip()
            rows[label] = dict(exit=call.returncode)
            return
        assert call.returncode == 0, call.stderr
        paths = [Path(line) for line in call.stdout.decode().splitlines()]
        assert paths and all(path.is_absolute() and not path.is_relative_to(root) for path in paths)
        assert '`Meta/FILEMAP.toml`' in doc and '`Meta/domains.yaml`' in doc
    hashes = {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in paths}
    if paths:
        assert set(hashes)==names and len(paths)==len(names)
        code = next(p for p in paths if p.name=='RepositoryPathPolicy.cs').read_text()
        assert 'policy.Manifest.Match(' in code and 'policy.Domains.TryGetValue(' in code
        assert Path('Meta/domains.yaml').is_file() and tomllib.loads(Path('Meta/FILEMAP.toml').read_text())
    rows[label] = dict(sources=hashes)
def empty_checkout():
    assert all(not Path(path).exists() for path in ('tools','Meta/tools-release.json','build/tools-releases'))
assert git('diff','--name-only',revs['base'],revs['head']) == str(guide)
assert git('diff','--name-only',revs['retired'],revs['rollback']) == str(guide)
checkout('rollback')
empty_checkout()
inspect('rollback')
assert not rows['rollback']['sources']
checkout('retired')
inspect('cold')
inspect('warm')
pin = Path('Meta/scribe-emit/mise.toml')
raw = pin.read_bytes()
digest = tomllib.loads(raw.decode())['tools']['http:trureturing-scribe']['checksum']
assert raw.count(digest.encode())==1
try:
    pin.write_bytes(raw.replace(digest.encode(), b'sha256:' + b'0'*64))
    inspect('wrong-checksum', damaged=True)
finally:
    pin.write_bytes(raw)
empty_checkout()
checkout('base')
inspect('historical-empty')
assert not rows['historical-empty']['sources']
subprocess.run(['make','install-tools'],check=True)
pin_data = json.loads(Path('Meta/tools-release.json').read_bytes())
archive = Path('build/tools-releases') / (pin_data['sha256'] + '.tar.gz')
assert hashlib.sha256(archive.read_bytes()).hexdigest() == pin_data['sha256']
inspect('historical-installed')
checkout('head')
inspect('ordinary')
assert rows['cold']==rows['warm']==rows['ordinary']==rows['historical-installed']
(out/'results.json').write_text(json.dumps(dict(**revs, rows=rows, platform=platform.system(), tools=pin_data),indent=2)+'\n')
