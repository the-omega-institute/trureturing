"""Run both released supervisor choices on full and retired selected sources."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from urllib.request import urlopen

here=Path(__file__).resolve().parent; cfg=json.loads((here/'config.json').read_bytes())
home=Path.cwd();temp=Path(os.environ['RUNNER_TEMP']);out=temp/'supervisor-differentials';out.mkdir(exist_ok=True)
pin=cfg['profile']
runners={'linux':'linux-arm64','darwin':'macos-arm64'}
old_paths=['tools/scripts/report/report-supervisor.sh','tools/scripts/lib/resource-observation-lib.sh','tools/scripts/lib/maintenance-log-lib.sh','tools/scripts/maintenance_log.py']
addon=['tools/scripts/workflow/judge-lean-producer.sh','tools/scripts/report/runner-diagnostics.py','tools/scripts/worktree/lean_actions_shards.py','tools/scripts/worktree/lean_cache_shards.py']
def run(*cmd,cwd=None,env=None):
    return subprocess.check_output([str(x) for x in cmd],cwd=cwd,env=env,text=True).strip()
def fetch_to_host(dest):
    time_profile=tomllib.loads((home/'Meta/lean-cache-ensure/mise.toml').read_text())
    src=time_profile['tools']['http:trureturing-compiled-judge-runtime']['platforms'][runners[sys.platform]]
    archive=temp/'independent-lean-tools.tar.gz'
    if not archive.exists():
        with urlopen(src['url'],timeout=120) as response, archive.open('wb') as f:shutil.copyfileobj(response,f)
    assert hashlib.sha256(archive.read_bytes()).hexdigest()==src['checksum'].split(':')[-1]
    with tarfile.open(archive) as package:
        all_tools=[entry for entry in package.getmembers() if entry.name.startswith('tools/') and entry.name not in old_paths]
        package.extractall(dest,members=all_tools,filter='data')
    checkout=home/'supervisor-tools-source'
    for name in addon:
        src=checkout/name;dst=dest/name;dst.parent.mkdir(exist_ok=True,parents=True);shutil.copy2(src,dst)
    assert all(not (dest/path).exists() for path in old_paths)
    return dict(independent_lean=time_profile['tools']['http:trureturing-compiled-judge-runtime']['version'],project_support=cfg['aggregate']['source_sha'],supplement=addon)
def case(label,sha,layout,legacy=False,source_profile=None):
    dest=temp/('supervisor-test-'+label)
    run('git','worktree','add','--quiet','--no-checkout','--detach',dest,sha,cwd=home)
    patterns=['/.github/','/.config/','/Meta/','/Makefile','/lean-toolchain','/lake-manifest.json','/lakefile.toml','/Reg/lake-manifest.json','/Reg/lakefile.toml']
    run('git','sparse-checkout','set','--no-cone',*patterns,cwd=dest)
    run('git','checkout','--quiet','--detach',sha,cwd=dest)
    env=os.environ|{'GITHUB_WORKSPACE':str(dest),'MISE_TRUSTED_CONFIG_PATHS':str(dest),'RUNNER_TEMP':str(temp/('run-'+label))}
    Path(env['RUNNER_TEMP']).mkdir()
    if layout=='retired':
        assert not (dest/'Meta/tools-release.json').exists()
        sources=fetch_to_host(dest)
    else:
        src=home/'tools';assert (src/old_paths[0].removeprefix('tools/')).exists()
        shutil.copytree(src,dest/'tools',symlinks=True)
        sources={'aggregate':cfg['aggregate']['source_sha']}
    if source_profile:
        env['INPUT_SUPERVISOR-PROFILE']=str(source_profile)
        env['MISE_TRUSTED_CONFIG_PATHS']+=os.pathsep+str(source_profile)
    # The historical driver reads and runs the selected committed steps and Node entry.
    env['SUPERVISOR_VERIFY_MODE']='legacy' if legacy else 'pinned'
    observed=Path(env['RUNNER_TEMP'])/'supervisor-observations'
    evidence=out/label
    proc=subprocess.run([sys.executable,here/'historical-calls.py'],cwd=dest,env=env)
    if observed.is_dir():shutil.copytree(observed,evidence)
    proc.check_returncode()
    proof=json.loads((evidence/'proof.json').read_bytes())
    if not legacy:
        program=run('mise','-C',source_profile or dest/pin.rsplit('/',1)[0],'which','trureturing-report-supervisor','--tool','http:trureturing-report-supervisor',cwd=dest,env=env)
        run(sys.executable,here/'live-contract.py',evidence/'process-proof.json',dest,dest,program,'--host-root',dest,cwd=dest,env=env)
        run(sys.executable,here/'stream-contract.py',evidence/'streams.json',dest,program,'--host-root',dest,cwd=dest,env=env)
        assert layout!='retired' or all(not (dest/path).exists() for path in old_paths)
    else:
        run(sys.executable,here/'stream-contract.py',evidence/'streams.json',dest,'bash',str(dest/old_paths[0]),cwd=dest,env=env)
    outrow=dict(sha=sha,layout=layout,source=sources,system=proof['system'],
                cases={k:(v['status'],v['outputs'],v['matched']) for k,v in proof['cases'].items()},
                stream=[x['sha256'] for x in json.loads((evidence/'streams.json').read_bytes())['raw']])
    run('git','worktree','remove','--force',dest,cwd=home)
    return outrow
if __name__=='__main__':
    results={}
    for label,ref,layout,old in [('original',cfg['base'],'aggregate',True),('native',cfg['head'],'aggregate',False),('rollback',cfg['rollback'],'aggregate',False),('retired-native',cfg['native_retired'],'retired',False),('retired-rollback',cfg['compat_retired'],'retired',False),('restored-native',cfg['native_retired'],'retired',False)]:
        results[label]=case(label,ref,layout,legacy=old)
        (out/'proof.json').write_text(json.dumps(results,indent=2)+'\n')
    # The workflow revision can be newer than its selected source. Carry its explicitly
    # checked-out profile for the Node build while preserving the selected worktree.
    results['workflow-profile']=case('workflow-profile',cfg['compat_retired'],'retired',source_profile=home/(pin.rsplit('/',1)[0]))
    assert all(v['cases']==results['original']['cases'] and v['stream']==results['original']['stream'] for v in results.values())
    (out/'proof.json').write_text(json.dumps(results,indent=2)+'\n')
