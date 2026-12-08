"""Run the two documented host commands against the release, its predecessor and the aggregate."""
from pathlib import Path
import hashlib
import json
import os
import re
import shlex
import subprocess
import tempfile
import tomllib

CONTRACT = {'pin': {'version': 'v0.1.1-pr.226.346.g0a658f91eff9', 'sha256': '52225403dac10bdc180239ddd139fea5f1e82e6efff4ef2bf6fef929096b8a40', 'source_sha': '0a658f91eff9817229c49edb17493205a8c4a109', 'previous_pin': 'f94ffae69f8115af5ffe8852b4308e24e834afdd'}, 'script': 'f4298a8d0037d19b987fb9896e13ebf195e7273cfdbd6b34c4623c73ce01593c', 'callers': ['agents/adversary.md', 'docs/develop/spec/golden-ledger-repo-spec.md'], 'results': {'standing-clause': {'path': 'Library/notes/zhao2026cfmpincidence.md', 'theorem': '10.1', 'exit': 0, 'stdout': 'fe18c92d89adba64c7de596ff852ba632343b1805aa1085a72a0dad4c3c936b5', 'stderr': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'}, 'long-source': {'path': 'Library/ContinuousObservables/mullerududec2012signedcoupling.md', 'theorem': '5.1', 'exit': 0, 'stdout': '3fe1715a666b003563daf3669db0d4b12c4bb8a875ff724435a560c517f5fe13', 'stderr': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'}, 'missing-file': {'path': 'Library/missing-review-source.md', 'theorem': '10.1', 'exit': 2, 'stdout': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855', 'stderr': '5bdfebc2ef2f701c66c86fb85ac64a68467709b25b13f7766e848fa362bcb180'}, 'missing-section': {'path': 'Library/notes/zhao2026cfmpincidence.md', 'theorem': '99999.1', 'exit': 3, 'stdout': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855', 'stderr': '6c59a2d7e8c57a0ed915d991d1f8515d0a73837753bffea93585473ca08faa91'}, 'missing-theorem': {'path': 'Library/notes/zhao2026cfmpincidence.md', 'theorem': '10.99999', 'exit': 4, 'stdout': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855', 'stderr': '6787bb47bff93ffe71b398300a9c692399c8e3188c2c75307fbc82a3e068fa83'}}, 'release': {'source': '0433032c0fb07825b3110202cc2ee66cde4165ea', 'tag': 'research-readouts-v0.1.0-alpha.3.pr.178', 'release': 'https://github.com/the-omega-institute/trureturing-harness-ci/releases/tag/research-readouts-v0.1.0-alpha.3.pr.178', 'files': {'linux-aarch64': {'job': 147155842691, 'url': 'https://github.com/the-omega-institute/trureturing-harness-ci/actions/runs/47970728559/job/147155842691', 'zip': 'sha256:d92fe123c51dfb81ca41be0ea69a63dc3a988fe6e9aa78529058c1e2e74dd9c3', 'asset': 'trureturing-research-readouts-linux-aarch64.tar.gz', 'sha256': 'dc718a8718b114f30230023566b300da720c1e2e02a233b5e252405108e4f577', 'binary_sha256': 'b52671a43733c35417c746c4686a393426c9c31972a94f05fd62e9e654d6abfd', 'proofs': [], 'log_sha256': '34e0f35300526caca318b08e4fa6dfe472dc0d09766c59776155b3cf1e94ade0', 'download': 'https://github.com/the-omega-institute/trureturing-harness-ci/releases/download/research-readouts-v0.1.0-alpha.3.pr.178/trureturing-research-readouts-linux-aarch64.tar.gz'}, 'linux-x86_64': {'job': 147155842309, 'url': 'https://github.com/the-omega-institute/trureturing-harness-ci/actions/runs/47970728559/job/147155842309', 'zip': 'sha256:6ec118aeafb2c9929ff3b2f38ba0d320eb6e0e25edc122514fddce46cfb0f820', 'asset': 'trureturing-research-readouts-linux-x86_64.tar.gz', 'sha256': '79d97b78621bb494c77a3255223f8865297011c752d701b935542134718ad26f', 'binary_sha256': 'e42b1aaac55e15a99478da96a67d61ee5d9cc15abc036cb64a609d0a9889674c', 'proofs': [4], 'log_sha256': 'bb46e5586d71f82a906cf7f19c51a55f98a1551f465ce7c549f66e286388f0e5', 'download': 'https://github.com/the-omega-institute/trureturing-harness-ci/releases/download/research-readouts-v0.1.0-alpha.3.pr.178/trureturing-research-readouts-linux-x86_64.tar.gz'}, 'macos-aarch64': {'job': 147155842709, 'url': 'https://github.com/the-omega-institute/trureturing-harness-ci/actions/runs/47970728559/job/147155842709', 'zip': 'sha256:dcda230ce1f99bb7bc50cddc28cdbcc46902c9c52049ecd71dc2ccaaea18f1cb', 'asset': 'trureturing-research-readouts-macos-aarch64.tar.gz', 'sha256': '3f983dc8f7d8bcf7b36e3a7f6fb24a51faba9e463a92dfc1e66582761795178d', 'binary_sha256': '5b8748741f9f8d6e134c4f9bc7e63a8bdcc7c9c92bf1a3abf8dc3b6028e9f41b', 'proofs': [4], 'log_sha256': '78444c6b31131f83b0f643835f67d47d76af16056fc90311c50611ae6fb000f6', 'download': 'https://github.com/the-omega-institute/trureturing-harness-ci/releases/download/research-readouts-v0.1.0-alpha.3.pr.178/trureturing-research-readouts-macos-aarch64.tar.gz'}}, 'harness': {'id': 47970728267, 'check_suite_id': 129688703278, 'run_attempt': 1, 'html_url': 'https://github.com/the-omega-institute/trureturing-harness-ci/actions/runs/47970728267', 'head_sha': '0433032c0fb07825b3110202cc2ee66cde4165ea', 'conclusion': 'success', 'name': 'Harness setup'}, 'build': {'id': 47970728559, 'check_suite_id': 129688703622, 'run_attempt': 1, 'html_url': 'https://github.com/the-omega-institute/trureturing-harness-ci/actions/runs/47970728559', 'head_sha': '0433032c0fb07825b3110202cc2ee66cde4165ea', 'conclusion': 'success', 'name': 'Research readouts'}, 'previous': 'research-readouts-v0.1.0-alpha.2.pr.5', 'previous_source': 'f2dc143704a5bdfd03c7e4156f94a6050261873b'}}
DEFAULT_INPUT = {'issues': [{'issue': {'html_url': 'https://github.com/the-omega-institute/trureturing/issues/1', 'body': 'Existing preregistration issue', 'created_at': '2026-01-01T00:00:00Z', 'updated_at': '2026-01-01T00:00:00Z'}, 'comments': [{'html_url': 'https://github.com/the-omega-institute/trureturing/issues/1#issuecomment-2', 'body': '```research-prereg-v1\n{"event": {"statement": "P(n)", "quantifiers": "For every natural number n"}, "deadline": "2026-01-01T03:00:00Z", "scoring_rule": {"name": "binary-brier", "version": 1}, "surprise_threshold": 0.25, "predictions": [{"seat": "predictor-a", "model_family": "family-a", "event": {"statement": "P(n)", "quantifiers": "For every natural number n"}, "probability": 0.75}]}\n```', 'created_at': '2026-01-01T00:00:00Z', 'updated_at': '2026-01-01T00:00:00Z'}, {'html_url': 'https://github.com/the-omega-institute/trureturing/issues/1#issuecomment-1', 'body': '```research-terminal-v1\n{"event": {"statement": "P(n)", "quantifiers": "For every natural number n"}, "execution_started_at": "2026-01-01T01:00:00Z", "status": "proved", "settled_at": "2026-01-01T02:00:00Z", "evidence": {"url": "https://github.com/the-omega-institute/trureturing/pull/101", "excerpt": "Existing mathematical settlement evidence."}, "shape_evidence": {"url": "https://github.com/the-omega-institute/trureturing/pull/101", "excerpt": "proof_shape: content"}}\n```', 'created_at': '2026-01-01T02:00:00Z', 'updated_at': '2026-01-01T02:00:00Z'}]}], 'evidence': [{'html_url': 'https://github.com/the-omega-institute/trureturing/pull/101', 'body': 'proof_shape: content\nExisting mathematical settlement evidence.', 'created_at': '2026-01-01T02:00:00Z', 'updated_at': '2026-01-01T02:00:00Z'}]}
PROFILE = '.config/mise/conf.d/research-readouts.toml'
TOOL = 'http:trureturing-research-readouts'
BINARY = 'trureturing-research-readouts'
OLD_SCRIPT = 'tools/scripts/agent/section-context.sh'
NEW = ['mise', '--quiet', 'exec', TOOL, '--', BINARY, 'section-context']
temp = Path(os.environ['RUNNER_TEMP'])
out = temp / 'section-evidence'
out.mkdir()
states = json.loads(os.environ['SECTION_STATES'])
mode = os.environ['SECTION_MODE']

def digest(blob):
    return hashlib.sha256(blob).hexdigest()

def observe(host, env, args, stem, stdin=None):
    run = subprocess.run(args, cwd=host, env=env, input=stdin, capture_output=True)
    for stream in ('stdout', 'stderr'):
        (out / (stem+'.'+stream)).write_bytes(getattr(run, stream))
    return run, {'argv':args,'exit':run.returncode,'stdout':digest(run.stdout),'stderr':digest(run.stderr)}

def documented(host, path, historical):
    candidates = re.findall(r'`([^`\n]*section-context[^\n`]*)`', (host/path).read_text())
    command, = candidates
    fields = shlex.split(command)
    assert fields[-2:] in (['<source.md>', '<定理号>'], ['<源文件.md>', '<定理号>'])
    expected = ([OLD_SCRIPT] if path.startswith('agents/') else ['bash', OLD_SCRIPT]) if historical else NEW
    assert fields[:-2] == expected
    return fields[:-2]

def exercise(host, env, state):
    full = state.startswith('historical-')
    original = state == 'historical-before'
    prior = original or state == 'withdrawn'
    assert not (host/'tools').exists()
    assert (host/'Meta/tools-release.json').exists() == full
    if full:
        assert json.loads((host/'Meta/tools-release.json').read_bytes()) == CONTRACT['pin']
    result = {'filemap': {}, 'callers': {}}
    if state in ('historical-before','historical-after','retired-after'):
        for name, args in [('direct', ['make','filemap-conform']), ('registered',['make','ci-unit','UNIT=filemap'])]:
            run, obs = observe(host, env, args, state+'-'+name)
            findings = sorted({row.decode() for data in (run.stdout,run.stderr) for row in data.splitlines() if row.startswith(b'FILEMAP-')})
            obs['findings'] = findings
            print(state,name,run.returncode,len(findings),flush=True)
            assert run.returncode == (0 if full else 2)
            if full: assert not findings
            else:
                assert any(row.startswith('FILEMAP-PATTERN-EMPTY '+OLD_SCRIPT+':') for row in findings),[r for r in findings if 'section-context' in r]
                if mode == 'fixed': assert len(findings) == 471
            result['filemap'][name] = obs
        assert result['filemap']['direct']['findings'] == result['filemap']['registered']['findings']
    if full:
        assert digest((host/OLD_SCRIPT).read_bytes()) == CONTRACT['script']
    else:
        assert not (host/'tools').exists()
    text = (host/PROFILE).read_text()
    selected = tomllib.loads(text)['tools'][TOOL]
    release = CONTRACT['release']
    assert 'research-readouts-v'+selected['version'] == (release['previous'] if prior else release['tag'])
    assert '# Source '+(release['previous_source'] if prior else release['source'])+'\n' in text
    subprocess.run(['mise','install',TOOL],cwd=host,env=env,check=True)
    executable = subprocess.check_output(['mise','exec',TOOL,'--','which',BINARY],cwd=host,env=env,text=True).strip()
    result['binary'] = digest(Path(executable).read_bytes())
    platform = 'macos-aarch64' if os.uname().sysname == 'Darwin' else 'linux-aarch64'
    if not prior:
        assert result['binary'] == release['files'][platform]['binary_sha256']
    run, obs = observe(host,env,['make','research-readouts','AS_OF=2026-01-01T04:00:00Z'],state+'-default',json.dumps(DEFAULT_INPUT).encode())
    assert run.returncode == 0, run.stderr
    unit, = json.loads(run.stdout)['units']
    assert unit['scores'][0]['brier'] == '1/16' and unit['mode'] == 'p2'
    result['default'] = obs
    for i,path in enumerate(CONTRACT['callers']):
        args = documented(host,path,original)
        cases = {}
        for name, expected in CONTRACT['results'].items():
            command = args + [expected['path'],expected['theorem']]
            run, obs = observe(host,env,command,state+'-caller'+str(i)+'-'+name)
            if state == 'withdrawn':
                assert run.returncode == 2 and not run.stdout and b'section-context' in run.stderr, run.stderr
            else:
                assert all(obs[k] == expected[k] for k in ('exit','stdout','stderr')), (name,obs,expected,run.stderr[:300])
            cases[name] = obs
        result['callers'][path] = cases
    if not full: assert not (host/'tools').exists()
    return result

report = {}
for state, ref in states.items():
    with tempfile.TemporaryDirectory(dir=temp) as folder:
        host = Path(folder)/'host'
        subprocess.run(['git','worktree','add','--quiet','--detach',host,ref],check=True)
        try:
            assert not subprocess.check_output(['git','status','--porcelain'],cwd=host)
            env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=folder,MISE_ACTIVATE_AGGRESSIVE='1')
            report[state] = exercise(host,env,state)
        finally:
            subprocess.run(['git','worktree','remove','--force',host],check=True)
assert len({row['default']['stdout'] for row in report.values()}) == 1
assert report['historical-before']['binary'] == report['withdrawn']['binary'] != report['restored']['binary']
(out/'results.json').write_text(json.dumps(dict(states=states,mode=mode,runner=os.uname().sysname,arch=os.uname().machine,observations=report),indent=2)+'\n')
