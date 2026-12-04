"""Exercise the two actual source-job commands with their original, cold and rolled-back inputs."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path
import fcntl,json,os,re,subprocess,sys,tempfile
local=len(sys.argv)==2
if local:
    stage=Path(__file__).resolve().parent
    where=stage/('host-'+sys.argv[1])
    info=json.loads(subprocess.check_output([sys.executable,stage.parent/'judge/wait-descendant.py',where/'candidate.json']))
    host=stage/'host'
    out=where/'mac';out.mkdir(parents=True,exist_ok=True)
    python=stage.parents[1]/'root/omega-activation-yaml/bin/python'
else:
    host=Path.cwd();info=json.loads(os.environ['OMEGA_TEST_REPLAY'])
    out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';out.mkdir(parents=True,exist_ok=True)
    python=Path('/usr/bin/python3')
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),'MISE_ACTIVATE_AGGRESSIVE':'1',
                'PYTHONDONTWRITEBYTECODE':'1'}
if local:
    env['PATH']='/opt/homebrew/bin:'+env['PATH']
    cache=stage.parents[1]/'root/frozen-retirement'
    for key,folder in [('MISE_DATA_DIR','mise-data'),('MISE_STATE_DIR','mise-state'),('MISE_CACHE_DIR','mise-cache')]:env[key]=str(cache/folder)
def git(*args):return subprocess.check_output(['git',*args],cwd=host,text=True).strip()
def run(name,cmd):
    result=subprocess.run(cmd,cwd=host,env=env,capture_output=True)
    (out/(name+'.stdout')).write_bytes(result.stdout);(out/(name+'.stderr')).write_bytes(result.stderr)
    return result
def probe(lane,suite):
    result=run(lane+'-'+suite,[python,'-B','.github/scripts/test-'+suite+'.py','-v'])
    text=result.stderr.decode()
    names=re.findall(r'^(test_\w+) \(',text,re.MULTILINE)
    errors=re.findall(r'^(?:FAIL|ERROR): (test_\w+) ',text,re.MULTILINE)
    rec=dict(exit=result.returncode,names=names,errors=errors,missing="No module named 'ci_contract'" in text)
    count=27 if suite=='omega-consumer' else 17
    if lane=='original_cold':
        assert rec['exit']==1 and not names and rec['missing'],(lane,suite,text[-570:])
    elif lane=='rollback' and suite=='omega-consumer':
        assert rec['exit']==1 and set(errors)=={'test_one_module_per_unit_and_actual_backend_dependencies',
            'test_collect_keeps_equation_names_emitted_by_different_modules','test_collect_only_verified_complete_unit_reports'},(lane,suite,errors,text[-600:])
    else:
        assert rec['exit']==0 and len(set(names))==count and text.rstrip().endswith('OK'),(lane,suite,errors,text[-550:])
    print(lane,suite,rec['exit'],len(names),errors,flush=True)
    return suite,rec
suites=('omega-consumer','omega-ci-workers')
rows={}
with ExitStack() as stack,tempfile.TemporaryDirectory(dir=out.parent) as temp:
    if local:
        lock=stack.enter_context((stage/'workspace.lock').open('a'))
        fcntl.flock(lock,fcntl.LOCK_EX)
    assert not git('status','--porcelain')
    initial=git('rev-parse','HEAD')
    stack.callback(git,'switch','--quiet','--detach',initial)
    # The caller owns this isolated worktree; preserve its installed state exactly.
    for f in ['tools','build/tools-releases']:
        existing=host/f
        if existing.exists():
            parked=Path(temp)/(existing.name+'.old');existing.rename(parked)
            stack.callback(parked.rename,existing)
    for lane in ('original_cold','candidate_cold','rollback','original','candidate'):
        git('switch','--quiet','--detach',info['states'][lane])
        workflow=(host/'.github/workflows/ci-current.yml').read_text()
        condition,=[line for line in workflow.splitlines() if "if grep -zEq" in line and "(test-)?omega-(audit-results" in line]
        expression=condition.split("if grep -zEq '",1)[1].split("' ",1)[0]
        actual={}
        for path in ['Meta/ci-unit-definition/mise.toml','Meta/omega-plan-units/mise.toml','.github/scripts/omega_test_selection.py',
                     'Meta/omega-official-report/mise.toml','.github/scripts/test-omega-ci-workers.py','README.md']:
            flags='-Eq' if local else '-zEq'
            delim=b'\n' if local else b'\0'
            result=subprocess.run(['grep',flags,expression],input=path.encode()+delim)
            assert result.returncode in (0,1)
            actual[path]=result.returncode==0
        new=lane in ('candidate','candidate_cold','rollback')
        expect=[new,new,new,True,True,False]
        assert list(actual.values())==expect,(lane,actual)

        if lane in ('original','candidate'):
            args=[python,'-I','-B','.github/scripts/install-tools.py']
            if local:
                archive=stage.parent/'historical-filemap/release/trureturing-tools.tar.gz'
                supplied=json.loads((host/'Meta/tools-release.json').read_bytes())
                import hashlib
                if supplied['sha256']==hashlib.sha256(archive.read_bytes()).hexdigest():args+=['--archive',archive]
            r=run(lane+'-install',args);r.check_returncode()
            assert (host/'tools/.release-sha256').is_file()
        else:
            assert not (host/'tools').exists() and not (host/'build/tools-releases').exists()
            if lane.endswith('_cold'):assert not (host/'Meta/tools-release.json').exists()
        with ThreadPoolExecutor(2) as executor:
            rows[lane]=dict(executor.map(lambda name:probe(lane,name),suites))
        for name in ['tools','build/tools-releases']:
            dest=host/name
            if dest.exists():dest.rename(Path(temp)/(lane+'-'+dest.name))
    assert rows['original']==rows['candidate']==rows['candidate_cold']
result=dict(base=info['base'],head=info['head'],rows=rows,source_filter_cases=6)
p=out/'results.part';p.write_text(json.dumps(result,indent=2)+'\n');p.replace(out/'results.json')
