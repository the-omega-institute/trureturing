from pathlib import Path
from hashlib import sha256
import json,os,subprocess,sys,tomllib

host=Path.cwd()
producer=host.parent/'tools-source'
fixtures=host.parent/'controls/.github/fixtures/cache-contract-registrations'
out=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'
out.mkdir(exist_ok=True)
spec=json.loads((fixtures/'frozen-inputs.json').read_bytes())
def head(repo):
    return subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
assert (head(host),head(producer))==(spec['consumer'],spec['source'])
profile=host/'Meta/frozen-refresh/mise.toml'
assert not profile.exists()
profile.parent.mkdir(parents=True,exist_ok=True)
contents=(fixtures/'frozen-reference-profile.toml').read_bytes()
profile.write_bytes(contents)
make=host/'Makefile'
previous=b'\nfrozen-refresh:\n\t@/bin/bash tools/scripts/agent/frozen-refresh.sh\n'
data=make.read_bytes()
assert data.count(previous)==1
recipe=(fixtures/'frozen-reference-recipe.mk').read_bytes()
make.write_bytes(data.replace(previous,b'\nfrozen-refresh:\n'+recipe+b'\n'))
inspector=host/'.config/mise/conf.d/lean-inspector.toml'
assert not inspector.exists()
inspector.parent.mkdir(parents=True,exist_ok=True)
inspector.write_bytes((fixtures/'inspector-profile.toml').read_bytes())
assert sha256(inspector.read_bytes()).hexdigest()==spec['inspector']
subprocess.run(['git','add','--','Makefile','Meta/frozen-refresh/mise.toml','.config/mise/conf.d/lean-inspector.toml'],cwd=host,check=True)
subprocess.run(['git','-c','user.name=Qualification','-c','user.email=qualification@localhost','commit','-qm','Bind the published frozen refresh to its historical mathematical consumer'],cwd=host,check=True)
assert sha256(contents).hexdigest()==spec['profile']
tool=tomllib.loads(contents.decode())['tools']['http:trureturing-frozen-refresh']
assert tool['version']=='0.1.0-alpha.3.pr.88'
subprocess.run([sys.executable,producer/'.github/scripts/install-fixture.py',host],check=True)
driver='tools/tests/StrataLint.Lean.Tests/FrozenDependencies/run.py'
assert sha256((producer/driver).read_bytes()).hexdigest()==spec['driver']
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_ACTIVATE_AGGRESSIVE':'1'}
subprocess.run(['mise','install','http:trureturing-lean-report'],env=env,cwd=host,check=True)
mise=['mise','-C',profile.parent]
subprocess.run(mise+['install','http:trureturing-frozen-refresh'],env=env,check=True)
exe=Path(subprocess.check_output(mise+['which','trureturing-frozen-refresh','--tool','http:trureturing-frozen-refresh'],env=env,text=True).strip())
digest=sha256(exe.read_bytes()).hexdigest()
assert any(p['checksum']=='sha256:'+digest for p in tool['platforms'].values())
markers=['FROZEN_REFRESH_OK selectors=1','pin or declaration inventory does not match the current report','MergedForward.json','MergedReverse.json','LEDGER_ALIGN selectors_considered=1 changed=0 added=1']
states={}
for phase in ('selected','rollback','restored'):
    if phase=='rollback':profile.unlink()
    if phase=='restored':profile.write_bytes(contents)
    log=out/(phase+'.log')
    with log.open('wb') as stream:
        rc=subprocess.run([sys.executable,producer/'.github/scripts/test-suites.py','contract','frozen'],cwd=host,env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
    data=log.read_bytes()
    if rc:raise RuntimeError(phase+': '+data[-5000:].decode(errors='replace'))
    assert str(producer/driver).encode() in data
    calls={s:data.splitlines().count(s.encode()) for s in ['+ make frozen-refresh','+ tools/scripts/agent/frozen-refresh.sh']}
    assert list(calls.values())==([0,2] if phase=='rollback' else [2,0]),calls
    counts={s:data.count(s.encode()) for s in markers};assert all(counts.values())
    states[phase]=dict(exit=rc,log=sha256(data).hexdigest(),calls=calls,markers=counts)
(out/'measured.json').write_text(json.dumps(dict(source=spec['source'],host=spec['consumer'],profile=spec['profile'],binary=digest,states=states),indent=2)+'\n')
