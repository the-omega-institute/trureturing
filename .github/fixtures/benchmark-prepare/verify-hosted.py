"""Replay the production prepare step against each independently planned historical checkout."""

import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import textwrap


fixtures = Path(__file__).resolve().parent
root = Path(os.environ['GITHUB_WORKSPACE'])
temp = Path(os.environ['RUNNER_TEMP'])
host = root / 'historical'
controller = root / 'controller'
area = temp / 'bench'
out = root / 'prepare-evidence'
workflow = controller / '.github/workflows/ci-scoped-report-benchmark.yml'
env = dict(os.environ, GH_TOKEN=os.environ['GH_TOKEN'], REQUESTED_SHA='', GITHUB_WORKSPACE=str(host),
           MISE_ACTIVATE_AGGRESSIVE='1', MISE_TRUSTED_CONFIG_PATHS=f'{temp}:{root}',
           LEAN_NUM_THREADS='1', FULL_BUILD='0',
           STRATALINT_ACCEPT_COLD_BUILD='1', LAKE_ARTIFACT_CACHE='false',
           MSBUILDDISABLENODEREUSE='1', DOTNET_CLI_USE_MSBUILD_SERVER='0', UseSharedCompilation='false')
expected, = [row for row in json.loads((fixtures / 'accepted.json').read_bytes())['rows']
             if row['scope'] == int(env['SCOPE'])]
measure = runpy.run_path(str(fixtures / 'verify-metrics.py'))


def run(*args, cwd=host, **kwargs):
    return subprocess.run(args, cwd=cwd, env=env, check=True, **kwargs)


def git(*args, cwd=host):
    return run('git', *args, cwd=cwd, stdout=subprocess.PIPE, text=True).stdout.strip()


def step(name, *, label=None, failure=None):
    raw = workflow.read_text().split(f'      - name: {name}\n', 1)[1].split('\n      - ', 1)[0]
    body = textwrap.dedent(raw.split('        run: |\n', 1)[1])
    path = out / ((label or name.replace(' ', '-')) + '.log')
    with path.open('wb') as log:
        result = subprocess.run(['bash', '-e', '-o', 'pipefail', '-c', body],
                                cwd=host, env=env, stdout=log, stderr=subprocess.STDOUT)
    if failure:
        assert result.returncode != 0 and not (area / 'report-prepare.json').exists(), name
        assert failure in path.read_text(), failure
    else:
        result.check_returncode()


def no_aggregate():
    assert not (host / 'Meta/tools-release.json').exists()
    assert not (host / 'tools').exists()
    assert not list((host / 'build/tools-releases').glob('*.tar.gz'))


assert git('rev-parse', 'HEAD') == expected['head']
assert git('rev-parse', 'HEAD^1') == expected['base']
assert not (controller / 'Meta/tools-release.json').exists()
assert not git('ls-tree', 'HEAD', '--', 'Meta/tools-release.json', cwd=controller)
selected = git('rev-parse', 'HEAD', cwd=controller)
assert selected == env['GITHUB_SHA']
area.mkdir()
out.mkdir()
tool_controller = temp / 'benchmark-controller'
tool_controller.symlink_to(controller, target_is_directory=True)
run('git', 'rm', '--', 'Meta/tools-release.json')

profile = controller / 'Meta/benchmark-producer-inputs'
projector = run('mise', '-C', str(profile), 'exec', 'http:trureturing-benchmark-producer-inputs',
                '--', 'which', 'trureturing-benchmark-producer-inputs',
                stdout=subprocess.PIPE, text=True).stdout.strip()
shutil.copyfile(controller / 'lean-report-inputs.json', host / 'lean-report-inputs.json')
args = [str(controller), selected, str(host), expected['head']]
paths = run(projector, *args, stdout=subprocess.PIPE, text=True).stdout.splitlines()
assert len(paths) == expected['source_files'], paths
with (host / 'Meta/FILEMAP.toml').open('w') as stream:
    run(projector, 'paired-filemap', *args, stdout=stream)
targets = (' '.join(expected['targets']) + '\n').encode()
assert hashlib.sha256(targets).hexdigest() == expected['outputs']['targets']
(area / 'targets').write_bytes(targets)
no_aggregate()
measure['check_inventory'](fixtures / 'prepare-original-metrics.json')

# The same host step preinstalls the exact profiles used in production.
env['GITHUB_ENV'] = str(temp / 'prepare-env')
step('Install the independently released preparation workspace and driver')
for row in Path(env['GITHUB_ENV']).read_text().splitlines():
    key, value = row.split('=', 1)
    env[key] = value
step('Install the pinned Lean toolchain')
lean_path = Path(env['GITHUB_PATH'])
if lean_path.is_file():
    env['PATH'] = os.pathsep.join(lean_path.read_text().splitlines() + [env['PATH']])
dependency = controller / 'Meta/publication-dependency-cache'
run('mise', '-C', str(dependency), 'exec', 'http:trureturing-dependency-cache', '--',
    '/usr/bin/env', '-C', str(host), 'trureturing-dependency-cache', 'restore',
    '--repository', str(host), '--dependency-key', '', '--dependency-outcome', '')

# Fetch pinned external Mathlib objects before measuring the report program.
mathlib, = [p for p in json.loads((host/'lake-manifest.json').read_bytes())['packages'] if p['name']=='mathlib']
assert mathlib['rev']=='56a005855ea17e0b0958f73ec801ae140b0a1679'
mathlib_dir=host/'.lake/packages/mathlib'
# Resolve only the pinned Lake package checkout and cache executable.
run('lake','exe','cache','get', 'Mathlib')
assert git('rev-parse','HEAD',cwd=mathlib_dir)==mathlib['rev']
mathlib_root=mathlib_dir/'.lake/build/lib/lean/Mathlib'
assert (mathlib_root/'Init.olean').is_file()
assert not (host/'.lake/build/lean-inspector/producer/bin/reportWorkspace').exists()
(out/'prerequisite.json').write_text(json.dumps(dict(package='mathlib',revision=mathlib['rev'],
    cache_command=['lake','exe','cache','get','Mathlib'],report_workspace_before=False)))

prepare = 'Prepare shared compiler inputs and time the candidate report additions'
reader = host / '.lake/build/lean-inspector/producer/bin/reportWorkspace'
assert not reader.exists()
def carry(label):
    # The exported configuration belongs to the next request in production.
    # Retain its identity and vacate the output paths for the next measurement.
    config = area / 'prepared-lake-config'
    assert config.is_dir() and not config.is_symlink()
    names = sorted(str(p.relative_to(config)) for p in config.rglob('*') if p.is_file())
    assert names, 'empty prepared Lake configuration'
    (out / (label + '-config.json')).write_text(json.dumps(names))
    config.rename(temp / ('export-' + label))
    (area / 'report-prepare.json').unlink()
step(prepare, label='cold')
measure['check_measurement'](area / 'report-prepare.json', 1)
shutil.copyfile(area / 'report-prepare.json', out / 'cold.json')
carry('cold')
before = reader.stat()
no_aggregate()
step(prepare, label='warm')
measure['check_measurement'](area / 'report-prepare.json', 0)
shutil.copyfile(area / 'report-prepare.json', out / 'warm.json')
carry('warm')
after = reader.stat()
assert (before.st_ino, before.st_ctime_ns, before.st_size) == (after.st_ino, after.st_ctime_ns, after.st_size)
no_aggregate()

binding = host / 'Meta/ReportProducers/lean-build-lock.json'
hidden = out / binding.name
binding.rename(hidden)
try:
    step(prepare, label='withdrawn', failure='required registration has no files')
finally:
    hidden.rename(binding)
no_aggregate()
driver = controller / 'Meta/report-prepare/mise.toml'
published = driver.read_bytes()
try:
    driver.write_bytes((fixtures / 'previous-prepare.toml').read_bytes())
    run('mise', '-C', str(driver.parent), 'install', 'http:trureturing-report-prepare')
    step(prepare, label='previous', failure='usage: trureturing-report-prepare --targets ROOTS | --full')
finally:
    driver.write_bytes(published)
no_aggregate()
step(prepare, label='restored')
measure['check_measurement'](area / 'report-prepare.json', 0)
shutil.copyfile(area / 'report-prepare.json', out / 'restored.json')
carry('restored')
no_aggregate()
import platform
summary = dict(system=platform.system(),machine=platform.machine(),scope=expected['scope'], historical=expected['head'], issuer=selected,
               targets_sha256=expected['outputs']['targets'], source_files=len(paths),
               report_workspace_sha256=hashlib.sha256(reader.read_bytes()).hexdigest(),
               cold=1, warm=0, withdrawn_rejected=True, previous_preparer_rejected=True,restored=True)
(out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
