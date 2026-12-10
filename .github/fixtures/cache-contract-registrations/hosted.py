"""Record the source Make result for the same Tools and consumer revisions as the issued Lean assembly."""
import json
import os
from pathlib import Path
import platform
import subprocess
from xml.etree import ElementTree

host = Path.cwd()
producer = host.parent / 'tools-source'
settings = host.parent / 'controls/.github/fixtures/cache-contract-registrations/lean-test-inputs.json'
spec = json.loads(settings.read_bytes())
out = Path(os.environ['RUNNER_TEMP']) / 'cache-contract-registrations'
out.mkdir()


def git(repo, *argv):
    return subprocess.check_output(['git', '-C', repo, *argv], text=True).strip()


assert git(host, 'rev-parse', 'HEAD') == spec['host']
assert git(producer, 'rev-parse', 'HEAD') == spec['producer']
assert not (host / 'tools').exists()
(host / 'Meta/tools-release.json').unlink()
git(host, 'fetch', '--no-tags', '--depth=1', str(producer), spec['producer'])
git(host, 'restore', '--source=' + spec['producer'], '--staged', '--worktree', '--', 'tools')
assert git(host, 'diff', '--cached', spec['producer'], '--', 'tools') == ''
assert git(host, 'diff', '--', 'tools') == ''
project = 'tools/tests/StrataLint.Lean.Tests/StrataLint.Lean.Tests.csproj'
assert (host / 'lean-toolchain').read_text().strip() == (producer / 'lean-toolchain').read_text().strip()
for tool in ('lean', 'lake'):
    assert Path(subprocess.check_output(['elan', 'which', tool], cwd=host, text=True).strip()).is_file()
args = ['make', '--no-print-directory', '-C', 'tools', 'test', 'TEST_PROJECT=' + project]
env = os.environ | {'TEST_RESULTS_DIRECTORY': str(out/'trx')}
for name in ('CI_DOTNET_PREPARED', 'CI_DOTNET_EVIDENCE_PREPARED', 'TEST_FILTER', 'MAKEFLAGS', 'MFLAGS', 'MAKEOVERRIDES'):
    env.pop(name, None)
with (out/'make.log').open('wb') as console:
    result = subprocess.run(args, env=env, stdout=console, stderr=subprocess.STDOUT)
trx, = (out/'trx').glob('invocation.*/*.trx')
doc = ElementTree.parse(trx)
methods = {row.attrib['id']: Path(row.find('{*}TestMethod').attrib['codeBase']) for row in doc.findall('.//{*}UnitTest')}
results = {}
for row in doc.findall('.//{*}UnitTestResult'):
    key = row.attrib['testId']
    assert key not in results and methods[key].name == 'StrataLint.Lean.Tests.dll'
    assert methods[key].is_relative_to(host/'tools/tests/StrataLint.Lean.Tests/bin')
    results[key] = [row.attrib['testName'], row.attrib['outcome']]
assert len(results) == 111, (result.returncode, len(results))
assert result.returncode == (2 if any(row[1]=='Failed' for row in results.values()) else 0)
system = {'Darwin':'macos-26', 'Linux':'ubuntu-24.04-arm'}[platform.system()]
history = spec['history'][system]
report = {'source':spec['producer'], 'host':spec['host'], 'command':args, 'exit':result.returncode, 'tests':results,
          'counts':{outcome:sum(r[1]==outcome for r in results.values()) for outcome in {r[1] for r in results.values()}},
          'added':sorted(results.keys()-history.keys()), 'removed':sorted(history.keys()-results.keys())}
(out/'measured.json').write_text(json.dumps(report, indent=2)+'\n')
print(system, report['counts'], result.returncode)
