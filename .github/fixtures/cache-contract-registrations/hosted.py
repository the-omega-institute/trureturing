"""Run original consumer cases with each installed helper present, removed and restored."""
from hashlib import file_digest, sha256
from pathlib import Path
from xml.etree import ElementTree
import json
import os
import platform
import subprocess
import tarfile

host = Path.cwd()
controls = host.parent/'controls/.github/fixtures/cache-contract-registrations'
spec = json.loads((controls/'support-replay.json').read_bytes())
platform_id = {'Darwin':'macos-26','Linux':'ubuntu-24.04-arm'}[platform.system()]
temp = Path(os.environ['RUNNER_TEMP'])
out = temp/'cache-contract-registrations'
out.mkdir()
install = temp/'support-admission'
install.mkdir()
asset = spec['assets'][platform_id]
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip() == spec['host']
subprocess.run(['git','rm','--','Meta/tools-release.json'],check=True)
assert not (host/'tools').exists() and not (host/'build/tools-releases').exists()
subprocess.run(['gh','release','download',spec['tag'],'-R','the-omega-institute/trureturing-harness-ci',
                '-p',asset['name'],'-D',str(temp)],check=True)
archive = temp/asset['name']
with archive.open('rb') as stream:
    assert file_digest(stream,'sha256').hexdigest() == asset['sha256']
with tarfile.open(archive) as package:
    package.extractall(install,filter='data')
native = install/'trureturing-admission'
binaries = install/'project-tests/assemblies'
assert native.is_file()
results = {}
failures = {}

def exercise(helper, entry):
    desired = entry['platforms'][platform_id]
    library = binaries/(helper+'.dll')
    assert sha256(library.read_bytes()).hexdigest() == desired['helper']
    project = entry['suite']
    suite = binaries/(project+'.dll')
    args = [native,'project-test',f'tools/tests/{project}/{project}.csproj','--filter','FullyQualifiedName='+entry['method']]
    def run(phase):
        folder = out/helper/phase
        folder.mkdir(parents=True)
        with (folder/'console').open('wb') as log:
            process = subprocess.run(args,cwd=host,env=os.environ|{'TEST_RESULTS_DIRECTORY':str(folder)},stdout=log,stderr=subprocess.STDOUT,timeout=300)
        cases = {}
        messages = (folder/'console').read_bytes()
        for path in folder.rglob('*.trx'):
            data = path.read_bytes()
            messages += data
            xml = ElementTree.fromstring(data)
            sources = {u.attrib['id']:Path(u.find('{*}TestMethod').attrib['codeBase']) for u in xml.findall('.//{*}UnitTest')}
            for result in xml.findall('.//{*}UnitTestResult'):
                key = result.attrib['testId']
                assert key not in cases and sources[key] == suite
                cases[key]=[result.attrib['testName'],result.attrib['outcome']]
        return {'exit':process.returncode,'tests':cases,'names_helper':helper.encode() in messages}
    present = run('present')
    assert present['exit'] == 0 and present['tests'] == desired['cases'],present
    held = temp/(helper+'.withheld')
    library.rename(held)
    try:
        missing = run('withdrawn')
    finally:
        held.rename(library)
    restored = run('restored')
    assert sha256(library.read_bytes()).hexdigest() == desired['helper']
    assert restored['exit'] == 0 and restored['tests'] == present['tests'], restored
    assert missing['exit'] != 0 and missing['names_helper'],missing
    assert all(v[1]!='Passed' for v in missing['tests'].values()),missing
    return dict(ordinals=entry['ordinals'],sha256=desired['helper'],present=present,withdrawn=missing,restored=restored)
for helper,entry in spec['cases'].items():
    try:
        results[helper] = exercise(helper,entry)
    except (AssertionError, OSError, ValueError, subprocess.SubprocessError) as error:
        failures[helper] = str(error)
    print(helper, 'passed' if helper in results else failures[helper], flush=True)
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
(out/'measured.json').write_text(json.dumps(dict(host=spec['host'],source=spec['source'],asset=asset,results=results,failures=failures),indent=2))
assert not failures,failures
