"""Run the product worker's actual source and staging commands across its supported transitions."""
from contextlib import ExitStack
from pathlib import Path
import fcntl, hashlib, json, os, re, shutil, subprocess, sys, tempfile
local=len(sys.argv)==2
if local:
    stage=Path(__file__).resolve().parent
    area=stage/('host-'+sys.argv[1])
    if sys.argv[1]=='dev':
        subprocess.run(['node',stage.parents[1]/'root/wait-dir-file.cjs',area/'mac/results.json'],check=True)
        sys.exit(0)
    info=json.loads((area/'candidate.json').read_text())
    host=stage/'host'
    out=area/'mac'
    python=stage.parents[1]/'root/omega-activation-yaml/bin/python'
else:
    host=Path.cwd()
    info=json.loads(os.environ['OMEGA_TEST_REPLAY'])
    out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
    python=Path(sys.executable)
out.mkdir(exist_ok=True,parents=True)
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),
                'PYTHONDONTWRITEBYTECODE':'1','MISE_ACTIVATE_AGGRESSIVE':'1','GITHUB_WORKSPACE':str(host),'RUNNER_TEMP':str(out)}
if local:
    env['PATH']='/opt/homebrew/bin:'+env['PATH']
    for var,folder in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:
        env[var]=str(stage.parents[1]/'root/frozen-retirement'/folder)
def git(*args):return subprocess.check_output(['git',*args],cwd=host,text=True).strip()
def run(label,cmd,extra=None):
    r=subprocess.run(cmd,cwd=host,env=env|(extra or {}),capture_output=True)
    (out/(label+'.stdout')).write_bytes(r.stdout)
    (out/(label+'.stderr')).write_bytes(r.stderr)
    return r
def gh_script(path,name):
    import yaml
    doc=yaml.safe_load((host/'.github/workflows'/path).read_bytes())
    return next(step for job in doc['jobs'].values() for step in job.get('steps',[]) if step.get('name')==name)
def check_sources(lane):
    shell=gh_script('ci-current.yml','Verify the changed generation transport')['run']
    condition=next(line for line in shell.splitlines() if "if grep -zEq" in line and 'omega-worker-charge' in line)
    regex=condition.split("if grep -zEq '")[1].split("' ")[0]
    paths=['Meta/omega-product-pack/mise.toml','Meta/omega-product-restore/mise.toml','Meta/lean-cache-ensure/mise.toml',
           'Meta/analysis-toolchain/mise.toml','lean-toolchain','.github/scripts/test-omega-current-products.py','README.md']
    actual=[subprocess.run(['grep','-Eq' if sys.platform=='darwin' else '-zEq',regex],input=path.encode()+(b'\n' if sys.platform=='darwin' else b'\0')).returncode==0 for path in paths]
    assert actual==[lane not in ('original','original_cold')]*5+[True,False],(lane,actual)
    if lane not in ('original','original_cold'):
        glob=shell[shell.index('mise -C Meta/analysis-toolchain'):shell.index('python3 -B .github/scripts/test-omega-current-products.py')]
        bootstrap=glob.split('            PATH=')[0]
        run(lane+'-toolchain',['bash','-e','-c',bootstrap]).check_returncode()
        binary=(out/'omega-product-toolchain-path').read_text().splitlines()[-1];env['PATH']=binary+os.pathsep+env['PATH']
def staging(lane,ref):
    plan=out/(lane+'-plan')
    plan.mkdir(exist_ok=True)
    p=plan/'plan.json';p.write_text(json.dumps({'compiler_dag':{'units':{'a':{'kind':'compile','backend':'product','module':'D5.A','source':'D5/A.lean'}}}}))
    (plan/'workers.json').write_text(json.dumps({'0-1':{'keys':['a']}}))
    (plan/'origin.json').write_text(json.dumps(dict(repository='example/repo',sha=ref,run=123,attempt=2,plan=hashlib.sha256(p.read_bytes()).hexdigest())))
    command=gh_script('ci-omega-batch.yml','Stage the same-run product seeds for Lake')
    pair=lane not in ('original','original_cold')
    if pair:assert command['env']['MISE_CONFIG_FILE']=='${{ github.workspace }}/Meta/omega-product-restore/mise.toml'
    outcome={}
    for prefix in ['current-omega-product-2','current-omega-product-4']:
        extra=dict(GITHUB_REPOSITORY='example/repo',GITHUB_SHA=ref,GITHUB_RUN_ID='123',GITHUB_RUN_ATTEMPT='3',
                   OMEGA_PLAN_ARTIFACT='omega-consumer-plan-2',OMEGA_UNIT_PLAN=str(p),BATCH='0-1',
                   CURRENT_PRODUCT_PREFIX=prefix)
        if pair:extra['MISE_CONFIG_FILE']=str(host/'Meta/omega-product-restore/mise.toml')
        value=run(lane+'-staging-'+prefix,['bash','-e','-c',command['run']],extra)
        outcome[prefix]=value.returncode
        expected=1 if lane in ('rollback','original_cold') or prefix.endswith('4') else 0
        assert (value.returncode!=0)==bool(expected),(lane,prefix,value.returncode,value.stderr[-450:])
    return outcome
def selection_compatibility(lane):
    workflow=gh_script('ci-current.yml','Verify the changed generation transport')['run']
    condition=next(line for line in workflow.splitlines() if 'if grep -zEq' in line and 'omega-worker-charge' in line)
    expression=condition.split("if grep -zEq '",1)[1].split("' ",1)[0]
    paths=['Meta/ci-unit-definition/mise.toml','Meta/omega-plan-units/mise.toml','.github/scripts/omega_test_selection.py']
    for path in paths:
        flags='-Eq' if sys.platform=='darwin' else '-zEq'
        delimiter=b'\n' if sys.platform=='darwin' else b'\0'
        subprocess.run(['grep',flags,expression],input=path.encode()+delimiter,check=True)
    result={}
    for suite,count in [('omega-consumer',27),('omega-ci-workers',17)]:
        replay=run(lane+'-overlap-'+suite,[python,'-B','.github/scripts/test-'+suite+'.py','-v'])
        replay.check_returncode()
        names=re.findall(r'^(test_\w+) \(',replay.stderr.decode(),re.MULTILINE)
        assert len(set(names))==len(names)==count
        result[suite]=names
    return dict(paths=paths,native=result)
compatibility={}
rows={}
with ExitStack() as clean,tempfile.TemporaryDirectory(dir=out.parent) as temp:
    if local:
        lock=clean.enter_context((stage/'workspace.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
    initial=git('rev-parse','HEAD');assert not git('status','--porcelain')
    clean.callback(git,'switch','--quiet','--detach',initial)
    for label in ('tools','build/tools-releases'):
        original=host/label;previous=Path(temp)/(original.name+'-backup')
        if original.exists():original.rename(previous)
        def restore(p=original,b=previous):
            if p.exists():p.rename(Path(temp)/(p.name+'-remaining'))
            if b.exists():b.rename(p)
        clean.callback(restore)
    for lane in ['original_cold','candidate_cold','rollback','original','candidate']:
        ref=info['states'][lane];git('switch','--quiet','--detach',ref)
        if lane in ('original','candidate'):
            args=[python,'-I','-B','.github/scripts/install-tools.py']
            if local:
                for folder in [stage.parent/'historical-filemap']+list((stage.parent/'historical-filemap').glob('producer-*')):
                    archive=folder/'release/trureturing-tools.tar.gz'
                    if archive.is_file() and hashlib.sha256(archive.read_bytes()).hexdigest()==json.loads((host/'Meta/tools-release.json').read_bytes())['sha256']:
                        args+=['--archive',archive];break
            run(lane+'-install',args).check_returncode()
        else:
            assert not any((host/name).exists() for name in ('tools','build/tools-releases'))
            if lane.endswith('_cold'):assert not (host/'Meta/tools-release.json').exists()
        check_sources(lane)
        if lane=='candidate_cold' and info.get('selection_fixture'):
            assert git('rev-parse','HEAD:.github/scripts/omega_test_selection.py')==info['selection_fixture']
            compatibility=selection_compatibility(lane)
        r=run(lane+'-native',[python,'-B','.github/scripts/test-omega-current-products.py','-v'])
        error=r.stderr.decode()
        names=list(dict.fromkeys(re.findall(r'^(test_\w+) \(',error,re.MULTILINE)))
        failures=re.findall(r'^(?:FAIL|ERROR): (test_\w+) ',error,re.MULTILINE)
        if lane=='original_cold':assert r.returncode==1 and not names and "No module named 'lean_artifact_inventory'" in error
        elif lane=='rollback':assert r.returncode==1 and len(names)==5 and set(failures)==set(names),(error[-1200:])
        else:assert r.returncode==0 and len(names)==5 and error.rstrip().endswith('OK'),(lane,error[-1200:])
        rows[lane]=dict(exit=r.returncode,names=names,failures=sorted(set(failures)),worker=staging(lane,ref))
        print(lane,rows[lane],flush=True)
        for label in ('tools','build/tools-releases'):
            location=host/label
            if location.exists():location.rename(Path(temp)/(location.name+'-'+lane))
assert rows['original']['names']==rows['candidate']['names']==rows['candidate_cold']['names']
data=dict(head=info['head'],base=info['base'],rows=rows,source_filter_cases=7)
if info.get('selection_fixture'):
    assert compatibility
    data['selection_compatibility']=compatibility
part=out/'matrix.part';part.write_text(json.dumps(data,indent=2)+'\n');part.replace(out/'results.json')
