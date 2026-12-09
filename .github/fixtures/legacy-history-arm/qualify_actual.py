"""Exercise the two Make recipes and native systemd from four recorded host commits."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shlex
import subprocess
import tempfile
import tomllib

materials=Path(__file__).resolve().parent
bound=json.loads((materials/'actual.json').read_bytes())
release=bound['release']
runner=Path(os.environ['RUNNER_TEMP'])
out=runner/'legacy-arm-evidence';out.mkdir()
assert platform.system()=='Linux' and platform.machine()=='aarch64'
repo='https://github.com/the-omega-institute/trureturing.git'
pin=bound['profile']
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def run(*args,cwd=None,env=None):
    return subprocess.check_output([str(a) for a in args],cwd=cwd,env=env,text=True).strip()
def sampled(cwd, env, *args):
    p=subprocess.run([str(a) for a in args],cwd=cwd,env=env,capture_output=True,text=True)
    return dict(exit=p.returncode,stdout=p.stdout[-4000:],stderr=p.stderr[-4000:])
def success(row):
    assert row['exit']==0,row
    return json.loads(row['stdout'].splitlines()[-1])
records={}
for case in bound.get('cases',('candidate','rollback','restored','retired')):
    with tempfile.TemporaryDirectory(dir=runner) as scratch:
        host=Path(scratch)
        run('git','init','-q',host)
        git=lambda *a:run('git','-C',host,*a)
        git('remote','add','origin',repo)
        git('remote','set-url','--push','origin',str(host/'isolated-push.git'))
        git('config','remote.origin.promisor','true')
        git('config','remote.origin.partialclonefilter','blob:none')
        git('sparse-checkout','init','--no-cone')
        paths=['/Makefile','/.gitignore','/.config/mise/conf.d/','/.chrono-harness/worktree.json','/.chrono-harness/worktree-maintenance.json','/Meta/tools-release.json','/Meta/worktree-explicit/mise.toml','/'+pin]
        subprocess.run(['git','-C',host,'sparse-checkout','set','--no-cone','--stdin'],input=('\n'.join(paths)+'\n').encode(),check=True)
        sha1=bound[case];git('fetch','--depth=1','--filter=blob:none','--no-tags','origin',sha1);git('checkout','--quiet','--detach',sha1)
        assert git('rev-parse','HEAD')==sha1 and not git('status','--porcelain')
        assert bool(git('ls-tree','HEAD','--','Meta/tools-release.json'))==(case!='retired') and not (host/'tools').exists()
        assert sha(host/'Makefile')==bound['make'] and sha(host/pin)==bound['pins']['rollback' if case=='rollback' else 'selected']
        tools=tomllib.loads((host/pin).read_text())['tools']
        assert tools['http:chrono-distribution']['version']=='0.1.10'
        assert ('linux-arm64' in tools['http:chrono-worktree']['platforms'])==(case!='rollback')
        assert (host/'.config/mise/conf.d/distribution.toml').is_file()
        env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(runner),MISE_INSTALLS_DIR=str(runner/'actual-installs'),MISE_DATA_DIR=str(runner/'actual-mise-data'),XDG_RUNTIME_DIR='/run/user/'+str(os.getuid()),DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/'+str(os.getuid())+'/bus')
        results={}
        for action in ('install','run'):
            argv=['make','--no-print-directory','worktree-maintenance-'+action,'WORKTREE_CLEANUP=legacy']
            trace=run(argv[0],'-n',*argv[1:],cwd=host,env=env)
            assert str(Path(pin).parent) in trace and 'install-tools' not in trace and '--legacy' in trace
            results[action]=sampled(host,env,*argv)
            if case=='rollback':
                result=results[action]
                diagnostic=(result['stdout']+result['stderr']).lower()
                assert result['exit']!=0 and all(token in diagnostic for token in ('chrono-worktree','platform','linux-arm64')),result
                assert not (host/'.git/worktree-maintenance/service.json').exists()
            elif action=='install':
                installed=success(results[action])
                assert installed['provider']=='legacy' and installed['status']=='installed' and installed['manager']=='systemd'
                service,path,timer=map(Path,installed['files'])
                command=shlex.split(next(s.removeprefix('ExecStart=') for s in service.read_text().splitlines() if s.startswith('ExecStart=')))
                actual=sha(command[0]);assert 'sha256:'+actual==release['assets']['chrono-worktree-linux-aarch64'] and command[-1]=='--legacy'
                run('systemctl','--user','is-enabled',path.name,timer.name,env=env)
                run('systemctl','--user','start',service.name,env=env)
                observed=run('systemctl','--user','show',service.name,'-p','Result','-p','ExecMainStatus',env=env)
                assert {'Result=success','ExecMainStatus=0'}<=set(observed.splitlines())
                dist=run('mise','-C',str((host/pin).parent),'which','chrono-distribution','--tool','http:chrono-distribution',env=env)
                assert 'sha256:'+sha(dist)==tools['http:chrono-distribution']['platforms']['linux-arm64']['checksum']
                results.update(worker_sha256=actual,distribution_sha256=sha(dist),systemd=observed)
            else:
                assert success(results[action])['status']=='succeeded'
        if case!='rollback':
            clean=success(sampled(host,env,command[0],'host-maintenance-uninstall','--host-root',host,'--label-prefix','org.trureturing.worktree-maintenance'))
            assert clean['status']=='uninstalled'
        assert not (host/'tools').exists()
        records[case]=dict(source=sha1,tree=git('rev-parse','HEAD^{tree}'),results=results,make=sha(host/'Makefile'),profile=sha(host/pin),release_lock=(host/'Meta/tools-release.json').exists())
(out/'summary.json').write_text(json.dumps(dict(controller=os.environ['GITHUB_SHA'],workflow=os.environ['GITHUB_WORKFLOW_SHA'],arch=platform.machine(),binding=bound,cases=records),indent=2)+'\n')
