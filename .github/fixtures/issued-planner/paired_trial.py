"""Install the paired Tools, replay the production plan and consume an old worker plan."""
import hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path

controls=Path(__file__).resolve().parent
contract=json.loads((controls/'contract.json').read_bytes())
host=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'planner-pin-evidence'
out.mkdir()
work=Path(tempfile.mkdtemp(dir=out.parent))
history=json.loads((controls/'production-source.json').read_bytes())
asset=json.loads((controls/'production-assets.json').read_bytes())['issued']
repo='the-omega-institute/trureturing'
relative='.github/actions/lean-cache-shards/run.mjs'
member='tools/scripts/worktree/lean_module_cache.py'
test='.github/scripts/worktree-tests/test_lean_module_cache.py'
names=['D5.S0.Asymptotics.EscapeProbability.CompletelyRecessiveSelectionOrder','D5.S0.Asymptotics.EscapeProbability.DiploidDominanceSelectionOrder']
def git(*args,cwd=host):
    return subprocess.check_output(['git',*args],cwd=cwd)
def write(path,data,mode=0o644):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(data);path.chmod(mode)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def original():
    root=work/'production'
    root.mkdir()
    subprocess.run(['git','init','-q',root],check=True)
    git('remote','add','origin','https://github.com/'+repo+'.git',cwd=root)
    git('config','core.sparseCheckout','true',cwd=root)
    write(root/'.git/info/sparse-checkout',b'/.github/actions/lean-cache-shards/\n/lean-toolchain\n')
    git('fetch','--quiet','--no-tags','--depth=1','--filter=blob:none','origin',history['head'],cwd=root)
    git('checkout','--detach','--quiet',history['head'],cwd=root)
    assert git('rev-parse','HEAD',cwd=root).decode().strip()==history['head']
    (root/'tools').symlink_to(host/'tools',target_is_directory=True)
    data=subprocess.check_output(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',f"repos/{repo}/releases/assets/{asset['id']}"])
    assert 'sha256:'+digest(data)==asset['digest']
    write(work/'issued.json',data)
    write(root/'build/ref-test/test_lean_module_cache.py',(controls/'test_lean_module_cache.py').read_bytes())
    write(work/'fixture-bin/python3',('#!'+sys.executable+'\n').encode()+(controls/'recorded_transport.py').read_bytes(),0o755)
    write(work/test,(controls/'test_lean_module_cache.py').read_bytes())
    shutil.copy2(root/'lean-toolchain',work/'lean-toolchain')
    return root
def run(label,root,current):
    git('checkout','-q','--detach',contract['head' if current else 'base'])
    env=os.environ|dict(MISE_CEILING_PATHS=str(host.parent),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_ACTIVATE_AGGRESSIVE='1',PYTHONDONTWRITEBYTECODE='1')
    package=contract['new' if current else 'previous']
    assert json.loads((host/'Meta/tools-release.json').read_bytes())==package
    install=subprocess.run(['make','install-tools'],cwd=host,env=env,capture_output=True,timeout=1500)
    (out/(label+'-install.log')).write_bytes(install.stdout+install.stderr)
    assert install.returncode==0,install.stderr[-1400:]
    assert (host/'tools/.release-sha256').read_text().strip()==package['sha256']
    with (host/'build/tools-releases'/(package['sha256']+'.tar.gz')).open('rb') as archive:assert hashlib.file_digest(archive,'sha256').hexdigest()==package['sha256']
    write(root/relative,(host/relative).read_bytes())
    sandbox={k:v for k,v in env.items() if not k.startswith(('GITHUB_','INPUT_','GH_','STRATALINT_'))}
    sandbox.update(GITHUB_WORKSPACE=str(root),GITHUB_REF_PROTECTED='true',GITHUB_REPOSITORY=repo,GITHUB_REF='refs/heads/dev',GITHUB_EVENT_NAME='push',GITHUB_WORKFLOW_REF=repo+'/.github/workflows/cache-release-publish.yml@refs/heads/dev',GITHUB_RUN_ID=str(history['run']),GITHUB_RUN_ATTEMPT='1',STRATALINT_CACHE_WRITES='true',INPUT_KIND='compiler',INPUT_OPERATION='module-plan',PATH=str(work/'fixture-bin')+os.pathsep+env['PATH'],REPLAY_DATA=str(work),REPLAY_SOURCE=history['head'],REPLAY_NAMES=json.dumps(names))
    cases={}
    for case in ('issued','wrong-source','denied-writer'):
        tmp=work/(label+'-'+case);tmp.mkdir()
        extra=dict(GITHUB_OUTPUT=str(tmp/'output'),RUNNER_TEMP=str(tmp),REPLAY_CASE=case)
        if case=='denied-writer':extra['GITHUB_REF_PROTECTED']='false'
        result=subprocess.run(['node',root/relative],cwd=root,env=sandbox|extra,capture_output=True)
        (out/(label+'-'+case+'.log')).write_bytes(result.stdout+result.stderr)
        plan=tmp/'module-plan.json'
        if case=='issued':
            assert result.returncode==0,result.stderr[-1200:]
            summary=json.loads(plan.read_bytes())
            assert (len(summary['targets']),len(summary['shards']),len(summary['inherited']),len(summary['lanes']))==(32474,554,545,9)
            assert digest(plan.read_bytes())=='e94092464db8df7841a92e95771d3c5a9be4e7ddf92c2d957f6c56b79e8c5722'
            argv=json.loads((tmp/'invocation.json').read_bytes())
            assert '--legacy-checkpoints' not in argv and '--compiler-dag' in argv
            cases[case]=dict(exit=0,sha256=digest(plan.read_bytes()),outputs=(tmp/'output').read_text().splitlines())
        else:
            assert result.returncode==1 and not plan.exists()
            msg='protected dev Release publisher' if case=='denied-writer' else 'saved compiler plan differs from pinned source'
            assert msg.encode() in result.stderr
            cases[case]=dict(exit=result.returncode,message=msg)
    worker=subprocess.run([sys.executable,'-B',work/test,'ModuleReleases.test_dag_adopts_available_first_publication_frames','-v'],cwd=work,env=env|dict(PYTHONPATH=str(host/'tools/scripts/worktree')),capture_output=True)
    (out/(label+'-worker.log')).write_bytes(worker.stdout+worker.stderr)
    assert worker.returncode==0 and b'Ran 1 test' in worker.stderr and b'OK' in worker.stderr.splitlines(),worker.stderr[-1000:]
    help_text=subprocess.check_output([sys.executable,'-B',host/member,'plan','--help'])
    assert (b'--legacy-checkpoints' not in help_text)==current
    if current:
        bad=subprocess.run([sys.executable,'-B',host/member,'plan','--legacy-checkpoints','--output',work/'unexpected.json'],capture_output=True)
        assert bad.returncode==2 and b'unrecognized arguments: --legacy-checkpoints' in bad.stderr and not (work/'unexpected.json').exists()
    return dict(archive=package['sha256'],member=digest((host/member).read_bytes()),cases=cases,legacy_worker=True,old_flag=not current)
def main():
    assert git('rev-parse','HEAD').decode().strip()==contract['head'] and git('diff','--name-only',contract['base'],contract['head']).decode().splitlines()==['Meta/tools-release.json']
    git('update-ref','refs/remotes/origin/dev',contract['base'])
    root=original()
    records={label:run(label,root,current) for label,current in [('original',False),('selected',True),('rollback',False),('restored',True)]}
    assert records['original']==records['rollback'] and records['selected']==records['restored']
    assert records['original']['cases']==records['selected']['cases'] and not git('status','--porcelain')
    (out/'result.json').write_text(json.dumps(dict(controller=os.environ['GITHUB_SHA'],contract=contract,records=records),indent=2))
if __name__=='__main__':main()
