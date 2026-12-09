"""Run the original managed fixture and capture cleanup from the installed component."""
from pathlib import Path
import base64
import hashlib
import json
import os
import platform
import runpy
import subprocess
import sys
import tarfile
import tomllib
import xml.etree.ElementTree as ET

phases = ('before', 'adopted', 'rollback', 'restored')
program = 'trureturing-cache-publish-contracts'
profile = 'Meta/cache-publish-contracts/mise.toml'
lock = 'Meta/tools-release.json'
method = 'StrataLint.LeanCacheScript.Tests.LeanBuildLockScriptTests.BuildExclusionSpansWorktreesAndPreservesFailureAndCancellation'
project = 'tools/tests/StrataLint.LeanCacheScript.Tests/StrataLint.LeanCacheScript.Tests.csproj'
caller = str(Path(project).parent / 'LeanBuildLockScriptTests.cs')

def digest(data):
    return hashlib.sha256(data).hexdigest()

def results(raw):
    rows = ET.fromstring(raw).findall('.//{*}UnitTestResult')
    entries = {r.attrib['testId']: (r.attrib['testName'], r.attrib['outcome']) for r in rows}
    assert len(entries) == len(rows) == 8
    return entries

def cleanup_result(rows, old):
    assert set(rows) == {'live-group','exited-unreaped','living-descendant'}
    for mode in ('live-group','living-descendant'):
        r = rows[mode]
        assert r['error'] is None and r['already_waited'] and r['stdin_closed'] and r['stdout_closed']
        assert r['exit'] == (-9 if mode == 'live-group' else 2)
    assert rows['living-descendant']['worker_exited']
    zombie = rows['exited-unreaped']
    assert zombie['error'] == ({'type':'PermissionError','errno':1} if old else None)
    assert zombie['exit'] == 2 and all(zombie[key] == (not old) for key in ('already_waited','stdin_closed','stdout_closed'))

def verify(contract, observed, read):
    assert observed['head'] == contract['head'] and observed['aggregate'] == contract['aggregate']
    assert set(observed['phases']) == set(phases)
    assert (observed['system'], observed['machine']) in {('Darwin','arm64'),('Linux','aarch64')}
    for phase in phases:
        old = phase in ('before','rollback')
        pin = contract['old' if old else 'new']
        item = observed['phases'][phase]
        assert item['profile'] == digest(pin['recipe'].encode()) and item['module'] == pin['module']
        assert item['command'] == ['make','-C','tools','test','TEST_PROJECT='+project,'TEST_FILTER=FullyQualifiedName='+method]
        raw = read(item['trx'])
        assert item['trx_sha256'] == digest(raw) and item['output_sha256'] == digest(read(phase+'/make.log'))
        entries = results(raw)
        assert {k:v[0] for k,v in entries.items()} == contract['cases']
        assert item['exit'] == 0 and {v[1] for v in entries.values()} == {'Passed'}, (phase,item['exit'],entries)
        if observed['system'] == 'Darwin':
            cleanup_result(item['cleanup'],old)
        else:
            assert item['cleanup'] is None

def main():
    inputs = Path(__file__).resolve().parent
    contract = json.loads((inputs/'contract.json').read_bytes())
    host = Path.cwd()
    out = Path(os.environ['RUNNER_TEMP'])/'build-lock-results'
    out.mkdir()
    assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip() == contract['head']
    assert (host/profile).read_text() == contract['new']['recipe']
    assert digest((host/lock).read_bytes()) == contract['aggregate']
    exercise = contract.get('reviewed_package')
    if exercise:
        frozen = inputs/'reviewed-tools.tar.gz'
        endpoint = 'repos/the-omega-institute/trureturing/contents/'+exercise['path']+'?ref='+exercise['controller']
        metadata = json.loads(subprocess.check_output(['gh', 'api', endpoint]))
        assert metadata['type'] == 'file' and metadata['path'] == exercise['path']
        blob_url = 'repos/the-omega-institute/trureturing/git/blobs/' + metadata['sha']
        blob = json.loads(subprocess.check_output(['gh', 'api', blob_url]))
        assert blob['encoding'] == 'base64' and blob['sha'] == metadata['sha']
        raw = base64.b64decode(''.join(blob['content'].splitlines()), validate=True)
        assert metadata['size'] == blob['size'] == len(raw)
        assert hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == blob['sha']
        frozen.write_bytes(raw)
        assert digest(frozen.read_bytes()) == exercise['sha256']
        assert not (host/'tools').exists()
        with tarfile.open(frozen) as archive:
            assert len(archive.getmembers()) == exercise['members']
            archive.extractall(host,filter='data')
    else:
        subprocess.run([sys.executable,'.github/scripts/install-tools.py','--archive-only'],check=True)
    assert digest((host/caller).read_bytes()) == contract['caller']
    assert not (host/Path(project).parent/'Fixtures/lean_build_lock_contract.py').exists()
    env = os.environ | {'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_ACTIVATE_AGGRESSIVE':'1'}
    cmd = ['make','-C','tools','test','TEST_PROJECT='+project,'TEST_FILTER=FullyQualifiedName='+method]
    observed = {'head':contract['head'],'aggregate':contract['aggregate'],'system':platform.system(),'machine':platform.machine(),'phases':{}}
    for phase in phases:
        pin = contract['old' if phase in ('before','rollback') else 'new']
        folder = out/phase
        folder.mkdir()
        chosen = host/profile
        chosen.write_text(pin['recipe'])
        entry, = tomllib.loads(chosen.read_text())['tools'].values()
        assert entry['checksum'] == 'sha256:'+pin['asset_sha256']
        tool = ['mise','-C',str(chosen.parent)]
        subprocess.run(tool+['install','http:'+program],env=env,check=True)
        binary = Path(subprocess.check_output(tool+['which',program],env=env,text=True).strip()).resolve(strict=True)
        module = binary.parent.parent/'lib/lean_build_lock_contract.py'
        assert digest(module.read_bytes()) == pin['module']
        cleanup = None
        if platform.system() == 'Darwin':
            run_cleanup = runpy.run_path(str(inputs/'lifecycle.py'))['probe']
            clean = runpy.run_path(str(module))['LeanBuildLockTests'].cleanup_process
            cleanup = {state:run_cleanup(clean,state) for state in ('live-group','exited-unreaped','living-descendant')}
            (folder/'cleanup.json').write_text(json.dumps(cleanup,indent=2)+'\n')
        with (folder/'make.log').open('wb') as log:
            proc = subprocess.run(cmd,env=env|{'TEST_RESULTS_DIRECTORY':str(folder/'trx')},stdout=log,stderr=subprocess.STDOUT)
        original, = (folder/'trx').rglob('*.trx')
        observed['phases'][phase] = {'exit':proc.returncode,'command':cmd,'trx':str(original.relative_to(out)),
            'trx_sha256':digest(original.read_bytes()),'output_sha256':digest((folder/'make.log').read_bytes()),
            'profile':digest(chosen.read_bytes()),'module':digest(module.read_bytes()),'cleanup':cleanup}
        (out/'result.json').write_text(json.dumps(observed,indent=2)+'\n')
    assert (host/profile).read_text() == contract['new']['recipe'] and digest((host/lock).read_bytes()) == contract['aggregate']
    verify(contract,observed,lambda path:(out/path).read_bytes())

if __name__ == '__main__':
    main()
