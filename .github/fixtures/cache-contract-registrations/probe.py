"""Compare the installed FILEMAP adapter on the live checkout and with the former Tools provider withdrawn."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import tomllib

fx=Path(__file__).resolve().parent
spec=json.loads((fx/'qualification.json').read_bytes())
out=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'
out.mkdir(exist_ok=True)
guard=Path('Meta/filemap-producer/mise.toml')
compiler=Path('Meta/actions-shard-identity/mise.toml')
action=Path('.github/actions/lean-cache-shards/run.mjs')
system={'Darwin':'macos-arm64','Linux':'linux-arm64'}[platform.system()]
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(Path.cwd()),MISE_ACTIVATE_AGGRESSIVE='1',PYTHONDONTWRITEBYTECODE='1')
rows={}
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
def change(label,pairs):
    for dest,source in pairs:
        data=(fx/source).read_bytes()
        assert sha256(data).hexdigest()==spec['inputs'][source]
        dest.write_bytes(data)
    git('add','--',str(guard),str(compiler),str(action))
    if git('diff','--cached','--name-only'):
        git('-c','user.name=Qualification','-c','user.email=qualification@localhost','commit','-qm',label)
def exercise(label,refusal=False):
    results={}
    for name,args in [('direct',['filemap-conform']),('registered',['ci-unit','UNIT=filemap'])]:
        run=subprocess.run(['make',*args],stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env)
        raw=run.stdout+b'\n'+run.stderr
        (out/(label+'-'+name+'.log')).write_bytes(raw)
        findings=sorted(x.decode() for x in raw.splitlines() if x.startswith(b'FILEMAP-'))
        err=f'Meta/actions-shard-identity/mise.toml: expected the issued {system} compiler cache'.encode()
        if refusal:
            assert run.returncode!=0 and err in raw and not findings,(label,name,raw[-2600:])
        else:
            assert b'INFRASTRUCTURE_FAILURE' not in raw and run.returncode==(2 if findings else 0),(label,name,raw[-2600:])
        results[name]=dict(exit=run.returncode,findings=findings,digest=sha256(raw).hexdigest())
    assert results['direct']['findings']==results['registered']['findings']
    rows[label]=dict(tree=git('rev-parse','HEAD^{tree}'),checks=results,
                     checker=tomllib.loads(guard.read_text())['tools']['http:trureturing-ci-check']['version'],
                     compiler=tomllib.loads(compiler.read_text())['tools']['http:trureturing-compiler-cache']['version'])
    print(label,[x['exit'] for x in results.values()],len(results['direct']['findings']),flush=True)
    return results['direct']['findings']
assert git('rev-parse','HEAD')==spec['base']
old=guard.read_bytes()
original=compiler.read_bytes()
assert sha256(old).hexdigest()==spec['inputs']['old.toml']
historical=exercise('live-original')
change('Select the released FILEMAP checker',[(guard,'new.toml')])
assert git('rev-parse','HEAD^{tree}')==spec['selected_tree']
assert exercise('live-selected')==historical
change('Restore the previous checker',[(guard,'old.toml')])
assert exercise('live-rollback')==historical
change('Restore the selected checker',[(guard,'new.toml')])
assert exercise('live-restored')==historical
git('rm','--','Meta/tools-release.json')
git('-c','user.name=Qualification','-c','user.email=qualification@localhost','commit','-qm','Withdraw the aggregate Tools pin in the replay')
git('clean','-fdx','--','tools')
for version in ('38','43','45'):
    change('Select compiler '+version,[(action,'action-'+version+'.mjs'),(compiler,'compiler-'+version+'.toml'),(guard,'new.toml')])
    accepted=exercise('withdrawn-'+version)
    change('Roll back just the checker',[(guard,'old.toml')])
    rejected=version!='38'
    rollback=exercise('withdrawn-rollback-'+version,rejected)
    if not rejected:assert rollback==accepted
    change('Restore just the checker',[(guard,'new.toml')])
    assert exercise('withdrawn-restored-'+version)==accepted
(out/'accepted.json').write_text(json.dumps(dict(arch=platform.machine(),base=spec['base'],source=spec['source'],selected_tree=spec['selected_tree'],states=rows),indent=2)+'\n')
