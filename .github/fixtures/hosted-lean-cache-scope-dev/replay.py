"""Run the exact saved-plan shell step from each Git tree."""
from contextlib import ExitStack
from pathlib import Path
import fcntl,hashlib,json,os,shutil,subprocess,sys,tempfile,textwrap

local=len(sys.argv)==2
if local:
    stage=Path(__file__).resolve().parent
    root=stage.parents[1]/'root';host=stage/'host'
    out=stage/('host-'+sys.argv[1])/'mac'
    state=json.loads(subprocess.check_output([sys.executable,stage.parent/'judge/wait-descendant.py',out.parent/'candidate.json']))
    fourier=json.loads((stage/'comparison/fourier-pr-plan.json').read_bytes())
else:
    host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
    state=json.loads(os.environ['FILEMAP_REPLAY']);fourier=state['fourier']
out.mkdir(exist_ok=True,parents=True)
env=os.environ|dict(GITHUB_WORKSPACE=str(host),MISE_ACTIVATE_AGGRESSIVE='1',MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_YES='1',PYTHONDONTWRITEBYTECODE='1')
if local:
    env['PATH']=str(root/'lean-workspace-runtime/aggregate-bin')+':/opt/homebrew/bin:'+env['PATH']
    for loc in ('data','cache','state'):env['MISE_'+loc.upper()+'_DIR']=str(root/'frozen-retirement'/('mise-'+loc))

def git(*args):return subprocess.check_output(['git',*args],cwd=host,text=True).strip()
def observed(label,args,settings):
    result=subprocess.run(args,cwd=host,env=settings,capture_output=True)
    for stream in ('stdout','stderr'):(out/(label+'.'+stream)).write_bytes(getattr(result,stream))
    return result
def required(label,args):
    result=observed(label,args,env)
    assert result.returncode==0,(label,result.returncode,result.stderr.decode()[-1000:])
def record(mode):
    wf=(host/'.github/workflows/ci-current.yml').read_text()
    step=wf.split('      - id: cache_scope\n',1)[1].split('      - id: report_cache\n',1)[0]
    script=textwrap.dedent(step.split('        run: |\n',1)[1]).strip()+'\n'
    (out/(mode+'-step.sh')).write_text(script)
    actual={}
    for case,event,plan,expected in [
        ('pr','pull_request',fourier,0),('push','push',fourier,0),('empty','pull_request',dict(targets=[],programs=[],cache_suites=[]),0),
        ('invalid','pull_request',dict(targets=[],programs=['D5.Bad-name'],cache_suites=[]),2),
        ('invalid-report','pull_request',fourier,2),
    ]:
        label=mode+'-'+case
        with tempfile.TemporaryDirectory(dir=out) as td:
            tmp=Path(td);target=tmp/'lean-cache-targets';selection=tmp/'lean-report-selection.json';outputs=tmp/'github-output'
            outputs.touch();(tmp/'changed-paths').write_bytes(b'');(tmp/'current-lean-plan.json').write_text(json.dumps(plan)+'\n')
            registry=host/'lean-report-inputs.json'
            baseline=registry.read_bytes()
            try:
                if case=='invalid-report':registry.write_text('{"bad":true}\n')
                result=observed(label,['bash','-e','-o','pipefail',out/(mode+'-step.sh')],env|dict(RUNNER_TEMP=str(tmp),GITHUB_OUTPUT=str(outputs),GITHUB_EVENT_NAME=event))
            finally:
                if case=='invalid-report':registry.write_bytes(baseline)
            targets=target.read_bytes() if target.exists() else b'';selected=selection.read_bytes() if selection.exists() else b''
            exported=outputs.read_text().replace(str(tmp),'$RUNNER_TEMP')
            row=dict(exit=result.returncode,targets=hashlib.sha256(targets).hexdigest(),modules=len(targets.split()),
                report=hashlib.sha256(selected).hexdigest() if selected else None,roots=len(json.loads(selected)['roots']) if selected else None,
                members=len(json.loads(selected)['members']) if selected else None,outputs=exported)
            print(label,row,flush=True)
            assert result.returncode==(2 if mode=='rollback' else expected),(label,result.stderr.decode()[-1100:])
            if case=='invalid-report' and mode!='rollback':assert b'lean-report-inputs.json: declaration' in result.stderr
            if mode=='rollback':assert not selected and not targets and not exported
            else:
                assert bool(targets)==(case in ('pr','push')) and bool(selected)==(case in ('pr','empty'))
                keys=[line.split('=')[0] for line in exported.splitlines()]
                assert keys==({'pr':['report-selection','targets-file'],'push':['targets-file']}.get(case,[]))
            actual[case]=row
    return actual
with tempfile.TemporaryDirectory(dir=out.parent) as t, ExitStack() as cleanup:
    scratch=Path(t)
    if local:
        lock=cleanup.enter_context((host.parent/'make-host.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
    initial=git('rev-parse','HEAD')
    assert not git('status','--porcelain')
    cleanup.callback(git,'switch','--quiet','--detach',initial)
    if local:
        for rev in [state[k] for k in ('base','head','rollback','cold')]:
            subprocess.run(['git','fetch','--no-tags','--no-write-fetch-head','--refmap=',str(stage.parent/'next-entry/host'),rev],cwd=host,check=True)
    def park(path,dest):
        if path.exists():path.rename(dest)
        def restore():
            if path.exists():path.rename(dest.with_name(dest.name+'.generated'))
            if dest.exists():dest.rename(path)
        cleanup.callback(restore)
    # Restore workspace-owned original material on exit.
    park(host/'tools',scratch/'tools');park(host/'build/tools-releases',scratch/'archives')
    git('switch','--quiet','--detach',state['base'])
    cmd=[sys.executable,'-I','-B','.github/scripts/install-tools.py']
    if local:
        pin=json.loads((host/'Meta/tools-release.json').read_bytes())
        archive=scratch/'archives'/(pin['sha256']+'.tar.gz')
        if not archive.is_file():archive=stage.parent/'historical-filemap/consumed-tools.tar.gz'
        if archive.is_file() and hashlib.sha256(archive.read_bytes()).hexdigest()==pin['sha256']:cmd+=['--archive',archive]
    required('install-original',cmd)
    ir=env|{'MISE_OVERRIDE_CONFIG_FILENAMES':'reg-interface.toml','MISE_CEILING_PATHS':str(host/'.config/mise')}
    res=observed('install-interface',['mise','-C',host/'.config/mise/conf.d','install','http:trureturing-interface-inventory'],ir)
    assert res.returncode==0,res.stderr[-1200:]
    if not local:required('hydrate-Reg',['lake','-d','Reg','env','true'])
    required('historical-cli-build',['dotnet','build','tools/StrataLint.Cli/StrataLint.Cli.csproj','-c','Release','--nologo'])
    rows={'original':record('original')}
    git('switch','--quiet','--detach',state['head']);required('install-release',['mise','-C',str(host/Path(state['profile']).parent),'install','http:trureturing-compiled-judge-runtime'])
    rows['candidate']=record('candidate')
    git('switch','--quiet','--detach',state['cold'])
    (host/'tools').rename(scratch/'with-bundle-tools');(host/'build/tools-releases').rename(scratch/'with-bundle-archives')
    rows['cold']=record('cold')
    assert not any((host/p).exists() for p in ('tools','build/tools-releases','Meta/tools-release.json'))
    git('switch','--quiet','--detach',state['rollback'])
    required('install-rollback',['mise','-C',str(host/Path(state['profile']).parent),'install','http:trureturing-compiled-judge-runtime'])
    rows['rollback']=record('rollback')
    assert rows['original']==rows['candidate']==rows['cold']
    assert rows['original']['pr']['roots']==19 and rows['original']['pr']['members']>=19
    result=dict(base=state['base'],head=state['head'],rollback=state['rollback'],rows=rows)
    p=out/'results.part';p.write_text(json.dumps(result,indent=2)+'\n');p.replace(out/'results.json')
