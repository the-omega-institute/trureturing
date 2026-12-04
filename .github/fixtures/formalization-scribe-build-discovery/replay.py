"""Build both Scribe test projects via their registered sources and read their discovered tests."""
import hashlib
import json
import os
import platform
import re
import subprocess
import tomllib
from pathlib import Path


root = Path.cwd()
out = Path(os.environ['RUNNER_TEMP']) / 'managed-build-results'
out.mkdir()
base = os.environ['HOST_BASE']
retired = os.environ['HOST_RETIRED']
project = Path('tools/tests/StrataLint.Scribe.Tests/StrataLint.Scribe.Tests.csproj')
assets = {}


def read(*args, cwd=root):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def run(label, args, cwd):
    log = out / (label + '.log')
    with log.open('wb') as stream:
        proc = subprocess.run(args, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT)
    return proc.returncode, log


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def exercise(label, directory):
    assets[label] = record = {'inputs': {}}
    registry = json.loads(Path('Meta/engineering-projects.json').read_bytes())
    products = {p['path']: directory/Path(p['path']).parent/'bin/Release/net10.0'/(p['assembly']+'.dll')
                for p in registry['projects'] if (directory/p['path']).is_file()}
    record['preexisting_products'] = sorted(name for name, path in products.items() if path.is_file())
    inputs = directory / project.parent
    for path in sorted(inputs.rglob('*')):
        if path.is_file() and 'bin' not in path.relative_to(inputs).parts and 'obj' not in path.relative_to(inputs).parts:
            record['inputs'][path.relative_to(inputs).as_posix()] = digest(path)
    if label == 'historical':
        rc, _ = run(label + '-build', ['make', '-C', 'tools', 'dotnet', 'DOTNET_PROJECT=' + str(project)], directory)
    else:
        rc, _ = run(label + '-restore', ['dotnet', 'restore', project, '--locked-mode'], directory)
        if rc == 0:
            rc, _ = run(label + '-build', ['dotnet', 'build', project, '--no-restore', '--configuration', 'Release', '--warnaserror'], directory)
    record['build_exit'] = rc
    if rc:
        return
    record['projects'] = {name:digest(path) for name,path in products.items() if path.is_file()}
    assert str(project) in record['projects'] and str(project) not in record['preexisting_products']
    rc, log = run(label + '-discovery', ['dotnet','test',project,'--no-build','--no-restore','-c','Release','--list-tests'], directory)
    record['discovery_exit'] = rc
    if rc == 0:
        lines = log.read_text(errors='replace').splitlines()
        start = lines.index('The following Tests are available:')
        tests = [line.strip() for line in lines[start+1:] if re.match(r'^\s+\S',line)]
        if not tests:
            raise ValueError(f'Discovery produced no named Scribe tests in {label}')
        record['tests'] = sorted(tests)


assert read('git','rev-parse','HEAD') == retired
assert read('git','diff','--name-only',base,retired) == 'Meta/tools-release.json'
assert not Path('tools').exists() and not Path('build/tools-releases').exists()
profile = 'Meta/scribe-emit'
tool = 'http:trureturing-scribe'
pin = tomllib.loads(Path(profile,'mise.toml').read_text())['tools'][tool]
subprocess.run(['mise','-C',profile,'install',tool],check=True)
installed = Path(read('mise','-C',profile,'where',tool))
assert installed.is_dir() and not installed.is_relative_to(root)
exercise('independent', installed)
assert not Path('tools').exists() and not Path('build/tools-releases').exists()
read('git','switch','--quiet','--detach',base)
subprocess.run(['make','install-tools'],check=True)
historic = json.loads(Path('Meta/tools-release.json').read_bytes())
assert digest(Path('build/tools-releases', historic['sha256']+'.tar.gz')) == historic['sha256']
exercise('historical', root)
summary = dict(platform=platform.system(),sdk=read('dotnet','--version'),base=base,retired=retired,
               independent_pin=pin,historical_pin=historic,results=assets)
(out/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
assert all(row.get('build_exit')==row.get('discovery_exit')==0 and row.get('tests') for row in assets.values())
