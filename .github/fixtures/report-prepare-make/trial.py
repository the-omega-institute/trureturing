"""Run the workflow's real GNU Make command and observe its Python and Lake handoffs."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tempfile
control=Path(__file__).resolve().parent
host=Path(os.environ.get('REPLAY_HOST',Path.cwd())).resolve()
folder=Path(os.environ['TRIAL_RESULT']);folder.mkdir(parents=True,exist_ok=True)
selection=json.loads((control/'selection.json').read_bytes())
target='D5.S3.Quantum.AURICOmega.RationalBlochTetrahedron'
workflow='.github/workflows/lean-analysis-fixtures.yml'
blob='tools/lean-inspector/build_inputs.py'
profile=host/'Meta/report-prepare/mise.toml'
command=['make','lean-report-prepare','LEAN_TARGETS='+target]
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_ACTIVATE_AGGRESSIVE='1',PYTHONDONTWRITEBYTECODE='1')
def git(*argv):return subprocess.check_output(['git','-C',host,*argv])
def record(value):(folder/'results.json').write_text(json.dumps(value,indent=2)+'\n')
def run(label,command,extra=None):
    log=folder/(label+'.python.jsonl')
    log.write_text('')
    e=env|dict(PYTHONPATH=str(control/'tracing')+os.pathsep+env.get('PYTHONPATH',''),PYTHON_EXEC_TRACE=str(log))
    out=subprocess.run(command,cwd=host,env=e|(extra or {}),capture_output=True)
    for stream in ('stdout','stderr'):(folder/(label+'.'+stream)).write_bytes(getattr(out,stream))
    calls=[json.loads(line) for line in log.read_text().splitlines()]
    return out, any(len(c)>1 and c[0].endswith(blob) and c[1]=='prepare' for c in calls)
def main():
    source=git('show',selection['base']+':'+workflow).decode()
    assert ' '.join(command) in source
    results=[]
    current=git('rev-parse','HEAD').decode().strip()
    try:
        for mode in ['base','candidate','restored']:
            git('checkout','-q','--detach',selection[mode])
            original=mode!='candidate'
            assert json.loads((host/'Meta/tools-release.json').read_bytes())['sha256']==(host/'tools/.release-sha256').read_text().strip()
            stock=subprocess.check_output(['make','-n',*command[1:]],cwd=host,env=env).decode()
            assert ('python3 -B '+blob+' prepare ' in stock)==original
            assert ('trureturing-report-prepare --targets ' in stock)==(not original)
            bad,traced=run(mode+'-bad-dll',command,dict(STRATALINT_LEAN_PRODUCER_DLL='relative.dll'))
            assert bad.returncode==2 and b'missing prebuilt Lean producer DLL: relative.dll' in bad.stderr and traced==original,(bad.stderr[-1350:],traced)
            guard,_=run(mode+'-full-guard',command[:2],dict(FULL_BUILD='0'))
            assert guard.returncode==2 and b'full build requires explicit FULL_BUILD=1' in guard.stderr
            row=dict(mode=mode,source=selection[mode],invalid_dll=bad.returncode,full_guard=guard.returncode,aggregate_forwarder=traced)
            if 'hosted' in sys.argv[1:]:
                obj=host/'.lake/build/lib/lean'/Path(target.replace('.','/')+'.olean')
                obj.unlink(missing_ok=True)
                actual,traced=run(mode+'-compiled',command)
                assert actual.returncode==0 and traced==original and obj.stat().st_size>0,(actual.stderr[-1700:],traced)
                row.update(compiled=dict(bytes=obj.stat().st_size,sha256=hashlib.sha256(obj.read_bytes()).hexdigest()))
            results.append(row);record(results)
    finally:git('checkout','-q','--detach',current)
    if 'hosted' in sys.argv[1:]:assert len({v['compiled']['sha256'] for v in results})==1
    assert not git('status','--porcelain')
    print(results,flush=True)
if __name__=='__main__':main()
