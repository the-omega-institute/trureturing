"""Run the host guide's two commands against its installed release and original Tools archive."""
from hashlib import sha256
from pathlib import Path
import io
import json
import os
import subprocess
import sys
import tarfile
import tempfile
import tomllib

host, output = map(lambda v:Path(v).resolve(),sys.argv[1:])
guide=(host/'CLAUDE.md').read_text()
folder=host/'Meta/operator-completion'
tool='http:trureturing-operator-await'
cmd=['mise','-C',str(folder),'exec',tool,'--','trureturing-operator-await']
assert all(f'-- trureturing-operator-await {verb}' in guide for verb in ('make','seat'))
env=os.environ|{'MISE_CEILING_PATHS':str(folder.parent)}
subprocess.run(['mise','-C',str(folder),'trust'],env=env,check=True)
subprocess.run(['mise','-C',str(folder),'install','-q',tool],env=env,check=True)
profile=(folder/'mise.toml').read_bytes()
source=profile.decode().splitlines()[0].removeprefix('# Source ')
assert len(source)==40
registry=tomllib.loads((host/'Meta/FILEMAP.toml').read_text())['files']
assert sum(v['pattern']=='Meta/operator-completion/mise.toml' for v in registry)==1
pin=json.loads((host/'Meta/tools-release.json').read_bytes())
repository='the-omega-institute/trureturing-tools'
route='repos/'+repository+'/releases/'
def api(path, binary=False):
    command=['gh','api','--allow-escape-sequences']
    if binary: command+=['-H','Accept: application/octet-stream']
    return subprocess.check_output(command+[route+path])
release=json.loads(api('tags/'+pin['version']))
asset,=[v for v in release['assets'] if v['name']=='trureturing-tools.tar.gz']
archive=api('assets/'+str(asset['id']),True)
assert asset['digest']=='sha256:'+sha256(archive).hexdigest()=='sha256:'+pin['sha256']
with tempfile.TemporaryDirectory(prefix='research operator ') as tmp:
    tmp=Path(tmp)
    legacy=tmp/'old.sh'
    with tarfile.open(fileobj=io.BytesIO(archive)) as bundle:
        entry,=[m for m in bundle if m.name.removeprefix('./')=='tools/scripts/agent/await.sh']
        assert entry.isfile() and entry.mode&0o111
        legacy.write_bytes(bundle.extractfile(entry).read())
    log=tmp/'make log'
    log.write_text('starting\nEXIT=0\nEXIT=2\n')
    flight='a'*24
    attempt=tmp/'consensus-rnd/sshx'/flight/'attempt-2'
    attempt.mkdir(parents=True);(attempt/'result.json').write_text('{}')
    (attempt/'status.json').write_text('{"reason_code":"SENTINEL_MISSING"}')
    env|={'TMPDIR':str(tmp),'AWAIT_DEADLINE':'0'}
    cases=[(['make',str(log)],0,'EXIT=2'),(['make',str(tmp/'absent')],124,'state=deadline'),
           (['seat',flight,'2'],0,'"reason_code":"SENTINEL_MISSING"'),(['seat',flight],124,'state=deadline'),
           (['unsupported'],2,'usage:'),(['seat'],1,'flight-id'),(['make'],1,'logfile')]
    results={}
    def run(prefix,args):
        return subprocess.run(prefix+args,cwd=host,env=env,capture_output=True,text=True,timeout=12)
    for name,prefix in [('archive',['bash',str(legacy)]),('selected',cmd)]:
        if name=='selected':
            (host/'Meta/tools-release.json').rename(tmp/'historical-host-pin.json')
            assert not (host/'tools').exists()
        results[name]=[]
        for args,code,marker in cases:
            result=run(prefix,args)
            assert result.returncode==code and marker in (result.stdout+result.stderr),(name,args,result)
            results[name].append([code,marker])
    disabled=folder.with_name('held-operator-completion')
    folder.rename(disabled)
    try:
        rejected=run(cmd,['make',str(log)])
        assert rejected.returncode!=0
    finally:
        disabled.rename(folder)
    restored=run(cmd,['make',str(log)])
    assert restored.returncode==0 and restored.stdout.rstrip().endswith('EXIT=2')
    assert not (host/'Meta/tools-release.json').exists() and not (host/'tools').exists()
    (tmp/'historical-host-pin.json').rename(host/'Meta/tools-release.json')
    assert results['selected']==results['archive']
    head=subprocess.check_output(['git','-C',host,'rev-parse','HEAD'],text=True).strip()
    output.write_text(json.dumps(dict(host=head,source=source,profile=sha256(profile).hexdigest(),archive=pin['sha256'],
        historical_entry=sha256(legacy.read_bytes()).hexdigest(),cases=results,rollback=rejected.returncode,restored=restored.returncode),indent=2)+'\n')
