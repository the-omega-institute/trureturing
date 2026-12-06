"""Read the installed release identity and run the genuine Make entries in a retirement checkout."""
from pathlib import Path
import hashlib,json,os,platform,runpy,subprocess,sys,tempfile,tomllib

here=Path(__file__).resolve().parent
out=Path(os.environ['RUNNER_TEMP'])/'stale-result'
out.mkdir(exist_ok=True)
mode=sys.argv[1]
assert not Path('Meta/tools-release.json').exists()
def invoke(label,args):
    with (out/(label+'.log')).open('wb') as file:
        result=subprocess.run(args,stdout=file,stderr=subprocess.STDOUT)
    return {'exit':result.returncode,'timed_out':False}
def git(*args):
    return subprocess.check_output(['git',*map(str,args)],text=True).strip()

result={'case':mode,'revision':git('rev-parse','HEAD'),'runner':platform.machine(),'tree':git('rev-parse','HEAD^{tree}')}
if mode!='http-only':
    prefix=['mise','-C','Meta/worktree-stale/source','exec','cargo:chrono-harness/chrono-harness-worktree','--']
    selected=Path(subprocess.check_output(prefix+['which','chrono-worktree'],text=True).strip().splitlines()[-1])
    expected=tomllib.loads(Path('Meta/worktree-stale/source/mise.toml').read_text())['tools']['cargo:chrono-harness/chrono-harness-worktree']['version'].removeprefix('rev:')
    installed=tomllib.loads((selected.parent.parent/'.crates.toml').read_text())['v1']
    package,=[key for key,items in installed.items() if 'chrono-worktree' in items and key.startswith('chrono-worktree ')]
    assert '#'+expected+')' in package,package
    result.update(installed=package,source=expected,binary_sha256=hashlib.sha256(selected.read_bytes()).hexdigest())
if mode in ('candidate','restored'):
    result['exercise']=runpy.run_path(str(here/'stale_service.py'))['exercise'](invoke,out)
else:
    with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as directory:
        linked=Path(directory)/'negative linked tree';branch='measure-failure'
        git('worktree','add','--no-checkout','-b',branch,linked,'HEAD')
        evidence={}
        for target in ('worktree-stale','worktree-return'):
            row=invoke(target,['make','--no-print-directory',target,'WORKTREE_PROTOCOL=legacy','WORKTREE_PATH='+str(linked)])
            output=(out/(target+'.log')).read_text()
            assert row['exit']!=0 and subprocess.run(['git','config','--get','branch.'+branch+'.worktreeStaleHead']).returncode==1
            if mode=='withdrawn':assert 'index_observation_limit_bytes' in output or 'unknown field' in output,output[-1200:]
            else:assert 'chrono-worktree' in output and any(word in output.lower() for word in ('platform','linux-arm64','linux-aarch64','url','no version')),output[-1200:]
            evidence[target]={'exit':row['exit'],'end':output[-1600:]}
        result['refusals']=evidence
        git('worktree','remove','--force',linked)
print('WORKTREE_STALE_ACCEPTED',mode,result['revision'],flush=True)
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
