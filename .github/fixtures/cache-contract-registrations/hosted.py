from hashlib import sha256
from io import BytesIO
from pathlib import Path
import json, os, platform, subprocess, sys, tarfile, tomllib, urllib.request
host = Path.cwd()
producer = host.parent/'tools-source'
fixtures = host.parent/'controls/.github/fixtures/cache-contract-registrations'
out = Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'
out.mkdir(exist_ok=True)
spec = json.loads((fixtures/'frozen-inputs.json').read_bytes())
def head(path):
    return subprocess.check_output(['git','-C',path,'rev-parse','HEAD'],text=True).strip()
assert (head(host),head(producer))==(spec['consumer'],spec['source'])
driver=producer/spec['path']
assert sha256(driver.read_bytes()).hexdigest()==spec['driver']
subprocess.run([sys.executable,producer/'.github/scripts/install-fixture.py',host],check=True)
profile=host/'Meta/frozen-membership/mise.toml'
assert not profile.exists()
contents=(fixtures/'frozen-reference-profile.toml').read_bytes()
assert sha256(contents).hexdigest()==spec['profile']
profile.parent.mkdir(parents=True,exist_ok=True)
profile.write_bytes(contents)
binding=tomllib.loads(contents.decode())['tools']['http:trureturing-frozen-refresh']
assert binding['version']=='0.1.0-alpha.10.pr.203'
asset=binding['platforms']['macos-arm64' if platform.system()=='Darwin' else 'linux-arm64']
with urllib.request.urlopen(asset['url'],timeout=180) as source:
    payload=source.read()
assert asset['checksum']=='sha256:'+sha256(payload).hexdigest()
with tarfile.open(fileobj=BytesIO(payload)) as archive:
    entry,=[f for f in archive if f.isfile() and Path(f.name).name=='trureturing-frozen-refresh']
    binary_digest=sha256(archive.extractfile(entry).read()).hexdigest()
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_ACTIVATE_AGGRESSIVE='1',FROZEN_SHARD_DRIVER=str(driver),PYTHONPATH=str(fixtures))
tool=['mise','-C',profile.parent]
subprocess.run(tool+['install','http:trureturing-frozen-refresh'],env=env,check=True)
exe=Path(subprocess.check_output(tool+['which','--tool','http:trureturing-frozen-refresh','trureturing-frozen-refresh'],env=env,text=True).strip())
assert sha256(exe.read_bytes()).hexdigest()==binary_digest
states={}
for phase in ('selected','rollback','restored'):
    if phase=='rollback':profile.unlink()
    if phase=='restored':profile.write_bytes(contents)
    target=out/phase;target.mkdir()
    log=target/'shard.log'
    with log.open('wb') as output:
        rc=subprocess.run([sys.executable,producer/'.github/scripts/test-suites.py','contract','frozen'],cwd=host,
            env=env|{'FROZEN_SHARD_OUTPUT':str(target)},stdout=output,stderr=subprocess.STDOUT).returncode
    data=log.read_bytes()
    if rc:raise RuntimeError(phase+': '+data[-6000:].decode(errors='replace'))
    available=['+ mise --quiet -C Meta/frozen-membership exec http:trureturing-frozen-refresh','+ tools/scripts/agent/frozen-dependencies.sh ']
    counts=[sum(line.startswith(marker.encode()) for line in data.splitlines()) for marker in available]
    assert counts==([0,5] if phase=='rollback' else [5,0]),counts
    captured=[]
    for i in range(1,6):
        request,targetfile=target/(str(i)+'-request.json'),target/(str(i)+'-response.json')
        names,rows=json.loads(request.read_bytes()),json.loads(targetfile.read_bytes())
        assert names==[r['module'] for r in rows]
        captured.append((names,rows))
    if phase=='selected':first=captured
    else:assert captured==first
    states[phase]=dict(exit=rc,direct=counts,requests=[v[0] for v in captured],output=[sha256((target/(str(i)+'-response.json')).read_bytes()).hexdigest() for i in range(1,6)])
(out/'measured.json').write_text(json.dumps(dict(source=spec['source'],host=spec['consumer'],profile=spec['profile'],binary=binary_digest,states=states),indent=2)+'\n')
