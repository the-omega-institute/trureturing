"""Exercise the registered Omega entry and hosted scope writer using their ordinary inputs."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,tempfile
host=Path.cwd();out=Path(os.environ['ADMISSION_RESULTS']).resolve();out.mkdir(parents=True,exist_ok=True)
refs={k:os.environ['ADMISSION_'+k.upper()] for k in ('base','head','rollback')}
def git(*args,cwd=host):return subprocess.check_output(['git',*args],cwd=cwd).decode().strip()
assert git('diff','--name-only',refs['head'],refs['rollback'])=='Meta/omega-changed-paths/mise.toml'
env=os.environ.copy()
for var in ('CI_CHANGED_PATHS_FILE','OMEGA_SCOPE_FILE','CI_EXPECTED_BASE'):env.pop(var,None)
env.update(PYTHONDONTWRITEBYTECODE='1',MISE_ACTIVATE_AGGRESSIVE='1')
script='.github/scripts/omega-consumer.py';rows=[]
def execute(folder,mode,stage,operation,case,file):
    prefix=out/f'{mode}-{stage}-{operation}-{case}'
    variables=env|{'MISE_TRUSTED_CONFIG_PATHS':str(folder),'MISE_CEILING_PATHS':str(folder.parent),'CI_CHANGED_PATHS_FILE':str(file)}
    scope=prefix.with_suffix('.scope');targets=prefix.with_suffix('.targets')
    args=['make','ci-unit','UNIT=omega-consumer'] if operation=='unit' else [sys.executable,'-B',script,'--changed',str(file),'--write-scope',str(scope),'--cache-targets',str(targets)]
    result=subprocess.run(args,cwd=folder,env=variables,capture_output=True)
    prefix.with_suffix('.stdout').write_bytes(result.stdout);prefix.with_suffix('.stderr').write_bytes(result.stderr)
    success=stage=='candidate' or (stage=='original' and mode=='installed')
    expected=0 if success and case in ('README','empty') else (2 if operation=='unit' else 1)
    row=dict(mode=mode,stage=stage,operation=operation,case=case,exit=result.returncode,
             checks=[json.loads(x[9:]) for x in result.stdout.splitlines() if x.startswith(b'CI_CHECK ')],
             scope=json.loads(scope.read_bytes()) if scope.is_file() else None,targets=targets.read_text() if targets.is_file() else None)
    rows.append(row); print(mode,stage,operation,case,result.returncode,flush=True)
    assert result.returncode==expected,(row,result.stderr[-1400:])
    if not expected and operation=='write-scope':assert row['scope']=={'consumers':[],'verify_release':False} and row['targets']==''
    if not expected and operation=='unit':assert row['checks'][-1]['check']=='omega-consumer' and row['checks'][-1]['status']=='success'
    if mode=='unbundled':assert not (folder/'tools').exists() and not (folder/'build/tools-releases').exists()
files={'README':b'README.md\0','empty':b'','malformed':b'README.md','missing':None}
for name,value in files.items():
    if value is not None:(out/(name+'.paths')).write_bytes(value)
for mode in ('unbundled','installed'):
    with tempfile.TemporaryDirectory(prefix='omega-scope-host-') as tmp:
        checkout=Path(tmp)/'host';git('worktree','add','--detach','--quiet',str(checkout),refs['base'])
        try:
            for stage,key in [('original','base'),('candidate','head'),('rollback','rollback')]:
                git('switch','--quiet','--detach',refs[key],cwd=checkout)
                if mode=='unbundled':
                    pin=checkout/'Meta/tools-release.json';pin.unlink()
                try:
                    if mode=='installed' and stage=='original':
                        log=subprocess.run(['make','install-tools'],cwd=checkout,env=env|{'MISE_TRUSTED_CONFIG_PATHS':str(checkout)},capture_output=True)
                        (out/'install.stdout').write_bytes(log.stdout);(out/'install.stderr').write_bytes(log.stderr);log.check_returncode()
                    for op in (('write-scope',) if mode=='unbundled' else ('write-scope','unit')):
                        for case in (files if stage!='rollback' else ('README',)):
                            execute(checkout,mode,stage,op,case,out/(case+'.paths'))
                finally:
                    if mode=='unbundled':git('restore','--','Meta/tools-release.json',cwd=checkout)
        finally:
            git('worktree','remove','--force',str(checkout))
p=out/'results.part';p.write_text(json.dumps(dict(refs=refs,rows=rows),indent=2)+'\n');p.replace(out/'results.json')
