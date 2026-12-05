"""Exercise the installed Node progress provider and the production bootstrap."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('checkout',type=Path)
parser.add_argument('producer',type=Path)
parser.add_argument('diagnostic',type=Path)
parser.add_argument('output',type=Path)
args=parser.parse_args()
host=args.checkout.resolve();fixture=args.diagnostic.resolve()
test=args.producer.resolve()/'compiler-cache/tests/progress.py'
cfg=json.loads((fixture/'config.json').read_bytes())
pin='Meta/compile-progress/mise.toml'
folder='.github/actions/lean-compile-checkpoint'
helper='.github/actions/lean-report-compile-checkpoint/progress.py'
def run(*argv,cwd=host,env=None):
    return subprocess.check_output(list(map(str,argv)),cwd=cwd,env=env)
def git(*argv):
    return run('git',*argv)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def file_at(rev,path):
    return git('show',rev+':'+path)

head,base,rollback=map(cfg.get,('head','base','rollback'))
assert git('rev-parse','HEAD').decode().strip()==head
assert git('rev-parse','HEAD^').decode().strip()==cfg.get('parent',base)
if 'parent' in cfg:
    assert git('rev-parse','HEAD^^').decode().strip()==base
    assert git('diff','--name-only',cfg['parent'],head).decode().strip()=='Meta/FILEMAP.toml'
assert git('rev-parse',rollback+'^').decode().strip()==head
assert git('diff','--name-only',head,rollback).decode().strip()==pin
for path in (helper,folder+'/run.mjs',folder+'/progress.mjs',folder+'/bootstrap.mjs',pin):
    assert (host/path).read_bytes()==file_at(head,path)
assert file_at(base,helper)==file_at(head,helper)
assert 'compilerProgress(process.cwd())' in (host/folder/'run.mjs').read_text()
env=os.environ|{'MISE_ACTIVATE_AGGRESSIVE':'1','MISE_TRUSTED_CONFIG_PATHS':str(host),'PYTHONDONTWRITEBYTECODE':'1'}
rows={}
with tempfile.TemporaryDirectory() as temp:
    tmp=Path(temp).resolve()
    driver=tmp/'driver.mjs'
    driver.write_text("""import { copyFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';
import { compilerProgress } from """+json.dumps((host/folder/'progress.mjs').as_uri())+""";
const dir=join(process.cwd(),'Meta/compile-progress');
mkdirSync(dir,{recursive:true});
copyFileSync(process.env.PROGRESS_FIXTURE_PIN,join(dir,'mise.toml'));
const command=process.argv[2];
const result=compilerProgress(process.cwd())(command,process.argv[3]);
if(command==='changed') process.exitCode=result;
""")
    profiles={mode:tmp/(mode+'.toml') for mode in ('installed','rollback')}
    profiles['installed'].write_bytes(file_at(head,pin));profiles['rollback'].write_bytes(file_at(rollback,pin))
    resolved={}
    for mode,profile in profiles.items():
        selected=tmp/mode
        selected.mkdir()
        shutil.copyfile(profile,selected/'mise.toml')
        mise=['mise','-C',selected]
        menv=env|{'MISE_OVERRIDE_CONFIG_FILENAMES':'mise.toml','MISE_CEILING_PATHS':str(tmp),'MISE_TRUSTED_CONFIG_PATHS':str(selected)}
        tool='http:trureturing-compiler-cache'
        run(*mise,'install',tool,env=menv,cwd=selected)
        binary=Path(run(*mise,'which','trureturing-compiler-publication','--tool',tool,env=menv,cwd=selected).decode().strip())
        version=run(*mise,'current',tool,env=menv,cwd=selected).decode().strip()
        expected=cfg['version' if mode=='installed' else 'previous'].removeprefix('compiler-cache-v')
        assert version==expected,(version,expected)
        resolved[mode]=dict(binary=str(binary),sha256=sha(binary.read_bytes()),version=version,profile=sha(profile.read_bytes()))
    for mode in ('installed','rollback','restored'):
        chosen='installed' if mode=='restored' else mode
        report=tmp/f'{mode}-report.json'
        run(sys.executable,'-B',test,resolved['installed']['binary'],host/helper,'--driver',driver,'--report',report,
            env=env|{'PROGRESS_FIXTURE_PIN':str(profiles[chosen])})
        rows[mode]=json.loads(report.read_bytes())
    # The source, paths and permissions passed to Lake are identical on this runner.
    assert rows['installed']['products'].keys()==rows['rollback']['products'].keys()==rows['restored']['products'].keys()
    # Fresh Lean .ilean files contain checkout-specific paths. Each per-mode report
    # already asserts exact historical/installed bytes for that compiler invocation.
    smoke=tmp/'bootstrap';smoke.mkdir()
    actions=smoke/folder;actions.parent.mkdir(parents=True)
    shutil.copytree(host/folder,actions)
    old=smoke/helper;old.parent.mkdir(parents=True);shutil.copyfile(host/helper,old)
    selected=smoke/pin;selected.parent.mkdir(parents=True);shutil.copyfile(profiles['installed'],selected)
    meter='.github/actions/lean-compile-layer/measure.sh'
    file=smoke/meter;file.parent.mkdir(parents=True);file.write_bytes(file_at(head,meter))
    run('git','init','-q',cwd=smoke)
    run('git','-c','user.name=Progress','-c','user.email=progress@localhost','commit','--allow-empty','-qm','Worker input',cwd=smoke)
    product=smoke/'.lake/build/lib/lean/Probe.trace';product.parent.mkdir(parents=True);product.write_text('{}')
    rt=tmp/'runner';rt.mkdir()
    cmd=['node',str(actions/'bootstrap.mjs')]
    # Exercise mark through npm's installed artifact client and the real API. The
    # compiler is a separate component. This checkout omits it to stop after mark.
    result=subprocess.run(cmd,cwd=smoke,env=env|{'RUNNER_TEMP':str(rt),'INPUT_OPERATION':'build','STAGE':'common',
        'GITHUB_WORKSPACE':str(smoke)},text=True,capture_output=True,timeout=150)
    candidates=list(rt.glob('layer-progress-*/report-preparation-baseline.json'))
    if result.returncode==0 or len(candidates)!=1:
        raise ValueError(f'bootstrap returned {result.returncode} with {candidates}\n{result.stdout}\n{result.stderr}')
    assert 'lib/lean/Probe.trace' in json.loads(candidates[0].read_bytes())
    bootstrap=dict(exit=result.returncode,baseline=sha(candidates[0].read_bytes()),end=result.stderr[-1200:])
result={'head':head,'base':base,'rollback':rollback,'producer':cfg['source'],'platform':os.uname().sysname,
        'machine':os.uname().machine,'entries':rows,'resolved':resolved,'bootstrap':bootstrap}
args.output.write_text(json.dumps(result,indent=2)+'\n')
