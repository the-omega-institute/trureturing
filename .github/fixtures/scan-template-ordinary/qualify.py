"""Run the foreground pilot and completed-box resume on the installed host, then withdraw the aggregate."""
from datetime import datetime, timedelta, timezone
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
import json
import os
import shutil
import sqlite3
import subprocess
import sys

host, historical, fixtures, theory, out = [Path(x).resolve() for x in sys.argv[1:]]
out.mkdir(parents=True,exist_ok=True)
spec=json.loads((fixtures/'binding.json').read_bytes())
pin=Path('Meta/tools-release.json')
profile=Path('Meta/scan-template/mise.toml')
program='trureturing-scan-template'
tool='http:'+program
entry='tools/scripts/agent/scan-template-check.py'
def digest(path):
    with path.open('rb') as stream:
        import hashlib
        return hashlib.file_digest(stream,'sha256').hexdigest()
def dump(value):return json.dumps(value,sort_keys=True,separators=(',',':'))
def git(root,*args):return subprocess.check_output(['git','-C',root,*args],text=True).strip()
def run(stage,name,args,cwd,settings,expected=0):
    place=out/stage
    place.mkdir(exist_ok=True)
    log=place/(name+'.stdout')
    err=place/(name+'.stderr')
    with log.open('wb') as stdout, err.open('wb') as stderr:
        response=subprocess.run(args,cwd=cwd,env=settings,stdout=stdout,stderr=stderr,timeout=2200)
    if response.returncode!=expected:
        raise RuntimeError((stage,name,response.returncode,err.read_bytes()[-2400:],log.read_bytes()[-1200:]))
    return log.read_text()
def env_for(stage):
    return env|{'MISE_'+key+'_DIR':str(scratch/'mise'/stage/key) for key in ('DATA','CACHE','STATE','CONFIG')}
def install(folder,stage,selected,asset,hashes):
    assert json.loads((folder/pin).read_bytes())==selected and not (folder/'tools').exists()
    package=scratch/(stage+'.tar.gz')
    with package.open('wb') as stream:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream','repos/the-omega-institute/trureturing-tools/releases/assets/'+str(asset)],stdout=stream,check=True)
    assert digest(package)==selected['sha256']
    run(stage,'install',[sys.executable,'-I','-B',folder/'.github/scripts/install-tools.py','--archive',package],folder,env)
    assert (folder/'tools/.release-sha256').read_text().strip()==selected['sha256']
    assert all(digest(folder/path)==expected for path,expected in hashes.items())
def evaluate(stage,command,cwd,settings):
    # The predecessor's executable interface consumes a path relative to the caller.
    names={'projected-8420':'published scan fields.json','documented-control':'repeated candidates.json','selftest':'--selftest'}
    readings={}
    for name,arg in names.items():
        record=spec['readings'][name]
        stdout=run(stage,name,command+[arg],cwd,settings,record['exit'])
        assert sha256(stdout.encode()).hexdigest()==record['stdout']
        readings[name]=record
    summary=run(stage,'compatibility',[sys.executable,'-B',fixtures/'compare.py',command[0],historical/entry],cwd,settings)
    assert 'PASS scan preflight' in summary
    return readings
assert git(host,'rev-parse','HEAD')==spec['head'] and git(historical,'rev-parse','HEAD')==spec['base']
assert git(theory,'rev-parse','HEAD')==spec['theory']['head']
with TemporaryDirectory(prefix='theory scan ') as tmp:
    scratch=Path(tmp)
    inputs=scratch/'seat inputs';inputs.mkdir()
    for name,target in [('wave-83.json','published scan fields.json'),('documented-control.json','repeated candidates.json')]:
        shutil.copyfile(fixtures/name,inputs/target)
    env=os.environ|dict(PYTHONDONTWRITEBYTECODE='1',MISE_YES='1',MISE_QUIET='1',
                        MISE_TRUSTED_CONFIG_PATHS=os.pathsep.join([str(host),str(theory)]),MISE_CEILING_PATHS=str(host.parent))
    install(historical,'original',spec['previous'],spec['old_asset'],spec['old_sources'])
    install(host,'ordinary',spec['selected'],spec['new_asset'],spec['new_sources'])
    assert os.access(historical/entry,os.X_OK) and os.access(host/entry,os.X_OK)
    states={};binaries={}
    config=host/profile;raw=config.read_bytes()
    assert digest(config)==spec['profile']==digest(theory/profile)
    for name,checkout,selected in [('original',historical,False),('ordinary',host,True),('withdrawn',host,False),('restored',host,True)]:
        if name=='withdrawn':
            config.unlink()
            assert git(host,'diff','--name-only')==str(profile)
        if name=='restored':config.write_bytes(raw)
        settings=env_for(name)
        states[name]=evaluate(name,[checkout/entry],inputs,settings)
        if selected:
            binary=Path(run(name,'which',['mise','-C',str(config.parent),'which','--tool',tool,program],host,settings).strip())
            assert digest(binary) in spec['release']['binaries'].values()
            binaries[name]=digest(binary)
        else:
            assert not Path(settings['MISE_DATA_DIR']).exists()
    assert binaries['ordinary']==binaries['restored']
    lock=host/pin;lock_bytes=lock.read_bytes();lock.unlink()
    for path in (host/'tools',host/'build/tools-releases'):
        if path.exists():path.rename(scratch/('removed-'+path.name))
    settings=env_for('independent')
    base=['mise','-C',str(config.parent)]
    run('independent','install',base+['install',tool],host,settings)
    binary=Path(run('independent','which',base+['which','--tool',tool,program],host,settings).strip())
    assert digest(binary)==binaries['ordinary']
    independent=evaluate('independent',[binary],inputs,settings)
    assert not (host/'tools').exists() and git(host,'diff','--name-only')==str(pin)
    settings=env_for('theory')
    dest=theory/'scan input with spaces.json'
    command=['make','--no-print-directory','scan-template-check','SCAN_RESULT='+dest.name]
    for name,relative,code in [('pass','published scan fields.json',0),('reject','repeated candidates.json',2)]:
        shutil.copyfile(inputs/relative,dest)
        result=run('theory',name,command,theory,settings,code)
        assert sha256(result.encode()).hexdigest()==spec['readings']['projected-8420' if name=='pass' else 'documented-control']['stdout']
    dest.unlink();lock.write_bytes(lock_bytes)
    assert all(not git(path,'status','--porcelain') for path in (host,historical,theory))
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states,binaries=binaries,independent=independent,theory=spec['theory']),indent=2)+'\n')
