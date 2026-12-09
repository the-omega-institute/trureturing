"""Run the workflow's scoped Make command with both published pins and withdraw each independently."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,tempfile
control=Path(__file__).resolve().parent
root=Path.cwd()
result=Path(os.environ['TRIAL_RESULT']);result.mkdir(parents=True,exist_ok=True)
selection=json.loads((control/'selection.json').read_bytes())
scope='D5.S3.Quantum.AURICOmega.RationalBlochTetrahedron'
command=['make','lean-report-prepare','LEAN_TARGETS='+scope]
olean=root/'.lake/build/lib/lean'/(scope.replace('.','/')+'.olean')
pin=root/'Meta/tools-release.json';cache=root/'build/tools-releases';installed=root/'tools'
rows={}
def git(*args):return subprocess.check_output(['git',*args],cwd=root)
def record(label,row):
    rows[label]=row
    (result/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
def run(label,cmd,env):
    with (result/(label+'.stdout')).open('wb') as out,(result/(label+'.stderr')).open('wb') as err:
        return subprocess.run(cmd,cwd=root,env=env,stdout=out,stderr=err).returncode
def binding(revision):
    git('checkout','-q','--detach',selection[revision])
    with tempfile.NamedTemporaryFile() as f:
        env=os.environ|dict(MISE_ACTIVATE_AGGRESSIVE='1',MISE_OVERRIDE_CONFIG_FILENAMES='mise.toml',MISE_CEILING_PATHS=str(root/'Meta'),MISE_TRUSTED_CONFIG_PATHS=os.pathsep.join(map(str,[root/'Meta/analysis-managed-lean',root/'Meta/analysis-managed-lean-selector'])),GITHUB_ENV=f.name,GITHUB_WORKSPACE=str(root))
        subprocess.run(['bash','-eu',control/'select-managed.sh'],cwd=root,env=env,check=True)
        key,path=f.read().decode().strip().split('=',1)
        assert key=='STRATALINT_LEAN_PRODUCER_DLL' and Path(path).is_file()
        return os.environ|{key:path}
def make(label,revision,*,error=None,invalid=False,retired=False):
    env=binding(revision)
    declared=pin.read_bytes()
    if retired:pin.unlink()
    try:
        if invalid:
            code=run(label+'-invalid',command,env|dict(STRATALINT_LEAN_PRODUCER_DLL='relative.dll'))
            assert code==2 and 'missing prebuilt Lean producer DLL: relative.dll' in (result/(label+'-invalid.stderr')).read_text()
        olean.unlink(missing_ok=True)
        code=run(label,command,env)
        if error:
            diag=(result/(label+'.stderr')).read_text()+(result/(label+'.stdout')).read_text()
            assert code==2 and error in diag,(label,code,diag[-2000:])
            record(label,dict(exit=code,reason=error,revision=selection[revision]))
        else:
            assert code==0 and olean.stat().st_size>0,(label,code,(result/(label+'.stderr')).read_text()[-2000:])
            record(label,dict(exit=0,module=hashlib.sha256(olean.read_bytes()).hexdigest(),bytes=olean.stat().st_size,revision=selection[revision],invalid_dll=2 if invalid else None))
    finally:
        if retired:pin.write_bytes(declared)
def main():
    start=git('rev-parse','HEAD').decode().strip()
    assert start==selection['restored'] and (installed/'.release-sha256').read_text().strip()==json.loads(pin.read_bytes())['sha256']
    archive=json.loads(pin.read_bytes())['sha256']+'.tar.gz'
    assert (cache/archive).is_file()
    try:
        make('original','base',invalid=True)
        make('installed','candidate',invalid=True)
        with tempfile.TemporaryDirectory(dir=result.parent) as tmp:
            parked=Path(tmp)
            installed.rename(parked/'tools');cache.rename(parked/'cache')
            try:
                make('clean','candidate')
                make('managed-rollback','managed_rollback',error=archive)
                make('restored','restored')
                make('workspace-rollback','workspace_rollback',error='Meta/tools-release.json is present, use the aggregate host route')
                make('retired','restored',retired=True)
                assert pin.exists() and not (installed/'.release-sha256').exists() and not list(cache.glob('*.tar.gz'))
            finally:
                if installed.exists():shutil.rmtree(installed)
                if cache.exists():shutil.rmtree(cache)
                (parked/'tools').rename(installed);(parked/'cache').rename(cache)
    finally:git('checkout','-q','--detach',start)
    assert len({r['module'] for r in rows.values() if r['exit']==0})==1 and not git('status','--porcelain')
if __name__=='__main__':main()
