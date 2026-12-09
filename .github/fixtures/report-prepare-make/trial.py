"""Check hosted scoped preparation with its aggregate installed, absent and retired."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tempfile
control=Path(__file__).resolve().parent
host=Path.cwd()
folder=Path(os.environ['TRIAL_RESULT']);folder.mkdir(parents=True,exist_ok=True)
selection=json.loads((control/'selection.json').read_bytes())
target='D5.S3.Quantum.AURICOmega.RationalBlochTetrahedron'
module=host/'.lake/build/lib/lean'/Path(target.replace('.','/')+'.olean')
command=['make','lean-report-prepare','LEAN_TARGETS='+target]
def git(*args):return subprocess.check_output(['git',*args],cwd=host)
def run(label,args,**extra):
    proc=subprocess.run(args,cwd=host,env=os.environ|extra,capture_output=True)
    for name in ('stdout','stderr'):(folder/(label+'.'+name)).write_bytes(getattr(proc,name))
    return proc
def main():
    original=git('rev-parse','HEAD').decode().strip()
    assert ' '.join(command) in (host/'.github/workflows/lean-analysis-fixtures.yml').read_text()
    initial=host/'tools'
    pin=host/'Meta/tools-release.json'
    cache=host/'build/tools-releases'
    rows={}
    def measure(label,revision,good):
        git('checkout','-q','--detach',selection[revision])
        make=run(label+'-command',['make','-n',*command[1:]]).stdout
        if revision=='base':
            assert b'.github/scripts/install-tools.py' in make
        else:
            assert b'trureturing-compiled-judge-runtime' in make and b'.github/scripts/install-tools.py' not in make
        if good:
            refused=run(label+'-invalid',command,STRATALINT_LEAN_PRODUCER_DLL='relative.dll')
            assert refused.returncode==2 and b'missing prebuilt Lean producer DLL: relative.dll' in refused.stderr,refused.stderr[-1500:]
            module.unlink(missing_ok=True)
            result=run(label,command)
            assert result.returncode==0 and module.stat().st_size>0,(result.stderr[-1500:],result.stdout[-1500:])
            row=dict(status=0,bytes=module.stat().st_size,module=hashlib.sha256(module.read_bytes()).hexdigest(),invalid_dll=2)
        else:
            result=run(label,command)
            assert result.returncode==2 and b'Meta/tools-release.json is present, use the aggregate host route' in result.stderr,result.stderr[-1500:]
            row=dict(status=2,reason='declared aggregate refused by previous workspace')
        rows[label]=row
        (folder/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
    try:
        assert original==selection['restored'] and (initial/'.release-sha256').read_text().strip()==json.loads(pin.read_bytes())['sha256']
        measure('original','base',True)
        measure('installed','candidate',True)
        measure('rollback','rollback',False)
        measure('restored','restored',True)
        with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
            parked=Path(tmp)
            initial.rename(parked/'tools');cache.rename(parked/'archive-cache')
            try:
                measure('clean','candidate',True)
                assert not (initial/'.release-sha256').exists() and not list(cache.glob('*.tar.gz')) and pin.is_file()
                before=pin.read_bytes()
                pin.unlink()
                try:
                    module.unlink()
                    test=run('pin-withdrawn',command)
                    assert test.returncode==0 and module.stat().st_size>0,test.stderr[-1500:]
                    rows['retired']=dict(status=0,module=hashlib.sha256(module.read_bytes()).hexdigest())
                finally:pin.write_bytes(before)
                assert not (initial/'.release-sha256').exists() and not list(cache.glob('*.tar.gz'))
            finally:
                if initial.exists():shutil.rmtree(initial)
                if cache.exists():shutil.rmtree(cache)
                (parked/'tools').rename(initial);(parked/'archive-cache').rename(cache)
        assert len({row['module'] for row in rows.values() if row['status']==0})==1
        (folder/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
    finally:git('checkout','-q','--detach',original)
    assert not git('status','--porcelain')
if __name__=='__main__':main()
