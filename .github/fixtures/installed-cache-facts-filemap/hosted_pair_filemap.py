"""Run the published pair in full and aggregate-free checkouts of the fixed host."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import xml.etree.ElementTree as ET

repository = Path.cwd()
results = Path(os.environ['RESULT_DIR'])
results.mkdir(parents=True, exist_ok=True)
base, candidate = os.environ['BASE_SHA'], os.environ['CANDIDATE_SHA']
retired = json.loads(os.environ['RETIRED_PATHS'])
facts = {'ActionsSeedsValidateRestoreAndSnapshotMaterial',
         'ActionsInputPartitionUsesPinnedGenerationAndElanKey',
         'PrPreparationActivatesOnlyForSourceHeadOrActualMerge'}


def git(work, *args):
    return subprocess.check_output(['git', '-C', work, *args], text=True).strip()


def invoke(work, output, args, env):
    outcome = subprocess.run(args, cwd=work, env=env, capture_output=True)
    for channel in ('stdout','stderr'):
        (results / (output + '.' + channel)).write_bytes(getattr(outcome,channel))
    if outcome.returncode != 0:
        print(output, outcome.returncode, outcome.stderr.decode(errors='replace')[-2000:], flush=True)
    return outcome


def measure(work, label, cold):
    env = os.environ | {'MISE_TRUSTED_CONFIG_PATHS':str(work),
                        'MISE_CEILING_PATHS':str(work.parent),
                        'TEST_RESULTS_DIRECTORY':str(results / (label + '-tests'))}
    state = {'committed':git(work,'rev-parse','HEAD')}
    if cold:
        git(work,'rm','--quiet','--','Meta/tools-release.json')
        git(work,'-c','user.name=Cache publication fixture','-c','user.email=fixture@localhost',
            'commit','--quiet','-m','Measure FILEMAP after removing the aggregate pin')
        assert not (work / 'tools').exists()
    else:
        pin = json.loads((work / 'Meta/tools-release.json').read_bytes())
        install = invoke(work, label+'-install', ['python3','-I','-B','.github/scripts/install-tools.py'], env)
        assert install.returncode == 0
        state['pin'] = pin
        test = invoke(work, label+'-tests',
                      ['make','-C','tools','test','TEST_PROJECT=tools/tests/StrataLint.Cache.Tests/StrataLint.Cache.Tests.csproj',
                       'TEST_FILTER=FullyQualifiedName~StrataLint.Cache.Tests.LeanCachePublishTests'], env)
        assert test.returncode == 0
        trx, = (results / (label+'-tests')).rglob('*.trx')
        observed = {row.attrib['testName'].split('.')[-1]:row.attrib['outcome']
                    for row in ET.parse(trx).findall('.//{*}UnitTestResult')}
        assert observed == dict.fromkeys(facts,'Passed')
        state.update(facts=observed,trx_sha256=hashlib.sha256(trx.read_bytes()).hexdigest())
    findings = {}
    for entry, command in [('filemap',['make','filemap-conform']),('unit',['make','ci-unit','UNIT=filemap'])]:
        run = invoke(work, label+'-'+entry, command, env)
        items = sorted(line for line in run.stdout.decode().splitlines() if line.startswith('FILEMAP-'))
        assert bool(run.returncode) == cold and bool(items) == cold
        findings[entry] = items
    assert findings['filemap'] == findings['unit']
    if cold:
        assert not (work/'tools').exists() and not (work/'build/tools-releases').exists()
    state['findings'] = findings['filemap']
    return state


assert git(repository,'rev-parse','HEAD') == candidate
assert git(repository,'rev-parse','HEAD^') == base
with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as temporary:
    records = {}
    for phase, source in [('previous',base),('candidate',candidate)]:
        for cold in [True,False]:
            name = phase + ('-without-aggregate' if cold else '-installed')
            location = Path(temporary) / name
            git(repository,'worktree','add','--quiet','--detach',str(location),source)
            records[name] = measure(location, name, cold)
            git(repository,'worktree','remove','--force',str(location))
original=set(records['previous-without-aggregate']['findings'])
current=set(records['candidate-without-aggregate']['findings'])
expected={f'FILEMAP-PATTERN-EMPTY {path}: non-run-local FILEMAP pattern matches no tracked repository path' for path in retired}
assert original-current == expected and not current-original
assert records['candidate-installed']['pin']['sha256'] == os.environ['ARCHIVE_SHA256']
assert records['previous-installed']['pin']['sha256'] == os.environ['PREVIOUS_SHA256']
report={'candidate':candidate, 'base':base, 'removed':sorted(expected), 'results':records}
(results/'verified.json').write_text(json.dumps(report,indent=2)+'\n')
print('Verified the three original facts on both installed archives and both Make entries in all four checkouts.')
