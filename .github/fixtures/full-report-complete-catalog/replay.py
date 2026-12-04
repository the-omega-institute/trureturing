"""Compile the complete, unedited report declaration on the retired checkout."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

root = Path.cwd()
out = Path(os.environ['RUNNER_TEMP']) / 'test-scope-replay'
out.mkdir()
def git(*args):
    return subprocess.check_output(['git', *args])

def write(name, value):
    (out / name).write_text(json.dumps(value, indent=2) + '\n')

def disk():
    return shutil.disk_usage(root).free

head = git('rev-parse', 'HEAD').decode().strip()
assert head == os.environ['TEST_HOST_CANDIDATE']
assert not git('status', '--porcelain')
for name in ('tools', 'Meta/tools-release.json', 'build/tools-releases'):
    assert not (root / name).exists(), name
decl = Path('lean-report-inputs.json')
assert decl.read_bytes() == git('show', 'HEAD:lean-report-inputs.json')
assert json.loads(decl.read_bytes())['report_modules'] == {
    'include': [{'pattern': 'Trureturing.lean', 'optional': False},
                {'pattern': 'D5/**/*.lean', 'optional': True},
                {'pattern': 'Reg/**/*.lean', 'optional': True}], 'exclude': []}
paths = [os.fsdecode(p) for p in git('ls-files', '-z', '--', 'Trureturing.lean', 'D5', 'Reg').split(b'\0') if p.endswith(b'.lean')]
assert len(paths) > 30000 and 'D5/S3/Arith/EuclidLemma.lean' in paths
def inventory():
    groups = [Path('.lake/build/lib/lean'), Path('.lake/build/reg/lib/lean')]
    return {p.relative_to(g).as_posix() for g in groups if g.is_dir() for p in g.rglob('*.olean')}

expected = {str(Path(path).with_suffix('.olean')) for path in paths}
before = expected & inventory()
env = os.environ | {'LAKE_ARTIFACT_CACHE':'false', 'LAKE_RESTORE_ARTIFACTS':'false',
                    'STRATALINT_CACHE_WRITES':'false', 'STRATALINT_ACCEPT_COLD_BUILD':'1'}
for key in ('LEAN_TARGETS','STRATALINT_LEAN_BUILD_TARGETS','STRATALINT_LEAN_PRODUCER_DLL'):
    env.pop(key, None)
args = ['make','lean-report-prepare','FULL_BUILD=1']
plan = subprocess.check_output(['make','-n',*args[1:]], env=env)
assert b'prepare-full' in plan and b'.github/scripts/install-tools.py' not in plan
write('start.json', {'head':head, 'declaration_sha256':hashlib.sha256(decl.read_bytes()).hexdigest(),
                     'git_registered_sources':len(paths), 'initial_objects':len(before),
                     'free_disk_bytes':disk(), 'cpus':len(os.sched_getaffinity(0)), 'command':args})
print((out/'start.json').read_text(), flush=True)
assert not before, sorted(before)[:10]
started = time.monotonic()
with (out/'make.log').open('wb') as log:
    proc = subprocess.run(args, env=env, stdout=log, stderr=subprocess.STDOUT)
missing = sorted(expected - inventory())
write('missing.json', missing)
write('result.json', {'head':head, 'exit':proc.returncode, 'expected_host_modules':len(expected),
                      'missing_host_objects':len(missing), 'remaining_disk_bytes':disk(),
                      'duration_seconds':time.monotonic()-started, 'aggregate_pin':Path('Meta/tools-release.json').exists(),
                      'aggregate_archives':list(map(str, Path('build/tools-releases').glob('*.tar.gz')))})
print((out/'result.json').read_text(), flush=True)
if proc.returncode:
    print((out/'make.log').read_text(errors='replace')[-1500:], flush=True)
    raise SystemExit(proc.returncode)
assert not missing, missing[:10]
assert decl.read_bytes() == git('show', 'HEAD:lean-report-inputs.json')
assert not Path('Meta/tools-release.json').exists() and not list(Path('build/tools-releases').glob('*.tar.gz'))
