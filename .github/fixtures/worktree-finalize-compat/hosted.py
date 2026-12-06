import hashlib
import json
import os
import platform
from pathlib import Path
import runpy
import subprocess
import sys
import tomllib

area=Path(__file__).resolve().parent
out=Path(os.environ['RUNNER_TEMP'])/'finalize-results'
out.mkdir(exist_ok=True)
mode=sys.argv[1]
selection=json.loads((area/'selection.json').read_bytes())
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==selection['hosts'][mode]
def invoke(label,args):
    with (out/(label+'.log')).open('wb') as file:
        run=subprocess.run(args,stdout=file,stderr=subprocess.STDOUT)
    return {'exit':run.returncode,'timed_out':False}
data={'mode':mode,'arch':platform.machine(),'system':platform.system()}
archive=None
if mode=='historical':
    archive=Path(os.environ['RUNNER_TEMP'])/'trureturing-tools.tar.gz'
    lock=json.loads(Path('Meta/tools-release.json').read_bytes())
    assert lock==selection['aggregate']
    with archive.open('rb') as file:assert hashlib.file_digest(file,'sha256').hexdigest()==lock['sha256']
else:
    arch={('Linux','x86_64'):'linux-x64',('Darwin','arm64'):'macos-arm64'}.get((platform.system(),platform.machine()))
    host=Path('Meta/worktree-finalize/legacy')
    if arch:
        tool='http:chrono-worktree'
    else:
        host=host/'source';tool='cargo:chrono-harness/chrono-harness-worktree'
    run=['mise','-C',str(host)]
    subprocess.run(run+['install',tool],check=True)
    binary=Path(subprocess.check_output(run+['which','chrono-worktree','--tool',tool],text=True).strip())
    config=tomllib.loads((host/'mise.toml').read_text())['tools'][tool]
    with binary.open('rb') as file:sha=hashlib.file_digest(file,'sha256').hexdigest()
    source=selection['previous' if mode=='withdrawn' else 'current']
    assert (host/'mise.toml').read_text().splitlines()[0]=='# Source '+source['land']
    if arch:assert config['platforms'][arch]['checksum']=='sha256:'+sha and config['version']==source['tag'][1:]
    else:
        keys=tomllib.loads((binary.parent.parent/'.crates.toml').read_text())['v1']
        (package,)=[package for package,items in keys.items() if 'chrono-worktree' in items and package.startswith('chrono-worktree ')]
        assert '#'+source['land']+')' in package and config['version']=='rev:'+source['land']
        data['package']=package
    data.update(pin=config['version'],source=source['land'],binary_sha256=sha)
data['result']=runpy.run_path(str(area/'finalize_service.py'))['exercise'](invoke,out,historical_archive=archive,withdrawn=mode=='withdrawn')
(out/'result.json').write_text(json.dumps(data,indent=2)+'\n')
print('FINALIZE_ACCEPTED',mode,data['result']['revision'],flush=True)
