"""Run the reviewed archive and released planner on the same historical inputs."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

workspace = Path(os.environ['GITHUB_WORKSPACE'])
temp = Path(os.environ['RUNNER_TEMP'])
original = workspace / 'historical'
standalone = temp / 'released-host'
controller = workspace / 'controller'
reviewed = workspace / 'reviewed'
out = workspace / 'evidence'
out.mkdir()
before = out / 'archive'
before.mkdir()
after = out / 'released'
scope = int(os.environ['SCOPE'])
history = os.environ['HISTORY']
issuer = os.environ['REVIEWED']
host = os.environ['HOST']
env = os.environ | {
    'MISE_TRUSTED_CONFIG_PATHS': os.pathsep.join(map(str, (workspace, temp))),
    'MISE_CEILING_PATHS': os.pathsep.join(map(str, (workspace, temp))),
    'MISE_ACTIVATE_AGGRESSIVE': '1',
    'SCRIBE_DOTNET': shutil.which('dotnet'),
}


def run(*command, repo=original, **kwargs):
    return subprocess.check_output(list(map(str, command)), cwd=repo, env=env, **kwargs)


def git(repo, *command):
    return run('git', *command, repo=repo)


def resolve(profile, tool, executable):
    path = Path(run('mise', '-C', controller/profile, 'exec', 'http:' + tool, '--',
                    'which', executable).decode().strip())
    assert path.is_file(), path
    return path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


assert git(original, 'rev-parse', 'HEAD').decode().strip() == history
assert git(reviewed, 'rev-parse', 'HEAD').decode().strip() == issuer
base = git(original, 'rev-parse', 'HEAD^1').decode().strip()
pin = json.loads((reviewed/'Meta/tools-release.json').read_bytes())
fixture = controller/'.github/fixtures/reviewed-plan'
assert json.loads((fixture/'candidates.json').read_bytes())[issuer] == pin['source_sha']
git(original, 'worktree', 'add', '-q', '--detach', standalone, history)

planner = resolve('Meta/benchmark-producer-inputs', 'trureturing-benchmark-producer-inputs', 'trureturing-benchmark-producer-inputs')
ci = resolve('Meta/local-ci-paths', 'chrono-ci', 'chrono-ci')
scribe = resolve('Meta/ci-unit-definition', 'trureturing-scribe-lean-inputs', 'trureturing-scribe')
changes = temp/'historical-changes'
run(ci, 'worktree-paths', base, changes, repo=standalone)

manifests = ('Meta/FILEMAP.toml', 'lean-report-inputs.json')
for path in manifests:
    for repo in (original, standalone):
        shutil.copyfile(reviewed/path, repo/path)
shutil.copyfile(reviewed/'Meta/tools-release.json', original/'Meta/tools-release.json')
run('make', 'install-tools')
run('make', '-C', 'tools', 'dotnet', 'DOTNET_PROJECT=tools/StrataLint.Scribe/StrataLint.Scribe.csproj')
run('python3', '-B', 'tools/benchmarks/scoped_report.py', 'plan', '--scope', scope, '--area', before)
archive_sha = (original/'tools/.release-sha256').read_text().strip()
assert archive_sha == pin['sha256']

# Obtain the registered component bindings without changing the candidate's two manifests.
added = run(planner, controller, host, standalone, history, repo=standalone).decode().splitlines()
for path in manifests:
    assert (standalone/path).read_bytes() == (reviewed/path).read_bytes(), path
(standalone/'Meta/tools-release.json').unlink()
for path in ('tools', 'build/tools-releases', 'Meta/tools-release.json'):
    assert not (standalone/path).exists(), path
result = dict(scope=scope, history=history, base=base, reviewed=issuer, controller=host,
              tools=pin['source_sha'], archive_sha256=archive_sha, added=added,
              overlay={p:digest(reviewed/p) for p in manifests},
              planner=digest(planner), expected=json.loads((before/'plan.json').read_bytes()))
(out/'comparison.json').write_text(json.dumps(result, indent=2)+'\n')
run(planner, 'plan', scope, changes, scribe, after, repo=standalone)
expected = result['expected']
actual = json.loads((after/'plan.json').read_bytes())
assert actual == expected, (actual, expected)
assert len(actual['targets']) == (28 if scope == 373 else 20) and not actual['programs']
hashes = {}
for name in ('changed', 'roots', 'documents', 'targets'):
    assert (before/name).read_bytes() == (after/name).read_bytes(), name
    hashes[name] = digest(after/name)
result.update(matches=hashes, targets=len(actual['targets']))
(out/'comparison.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps({k: result[k] for k in ('reviewed','scope','matches','targets')}))
