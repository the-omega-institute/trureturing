"""Run the independently published ARM64 resolver and worker through the two legacy Make recipes."""
import hashlib,json,os,platform,posixpath,shlex,shutil,subprocess,sys,tomllib
from pathlib import Path
from tempfile import TemporaryDirectory

where=Path(os.environ['RUNNER_TEMP'])
out=where/'legacy-arm-evidence';out.mkdir()
config=Path(__file__).resolve().parent
release=json.loads((config/'published.json').read_bytes())
assert platform.machine()=='aarch64' and sys.platform=='linux'
dist='0.1.10'
worker=release['tag'].removeprefix('v')
assert 'chrono-worktree-linux-aarch64' in release['assets']
profile=(config/'mise.toml').read_text()
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def run(argv,**kwargs):return subprocess.run(argv,check=True,capture_output=True,text=True,**kwargs).stdout.strip()
def receipt(program,argv,**kwargs):return json.loads(run([program,*argv],**kwargs).splitlines()[-1])
host=where/'actual-host';host.mkdir()
hist=Path('historical').resolve()
for name in ('Makefile','.chrono-harness/worktree-maintenance.json','.chrono-harness/worktree.json'):
    p=host/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes((hist/name).read_bytes())
pin=host/'Meta/worktree-explicit/mise.toml';pin.parent.mkdir(parents=True);pin.write_text(profile)
mf=host/'Makefile';body=mf.read_text()
for action in ('install','run'):
    target=f'worktree-maintenance-{action}'
    before=target+': | install-tools\n\t@$(MAKE) --no-print-directory -C tools '+target+' WORKTREE_CLEANUP=legacy'
    tools='http:chrono-worktree'
    command='host-maintenance --host-root . --legacy'
    if action=='install':
        tools+=' http:chrono-distribution'
        command='host-maintenance-install --host-root . --label-prefix org.trureturing.worktree-maintenance --worker-pin Meta/worktree-explicit/mise.toml --legacy'
    after=target+':\n\t@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-explicit exec '+tools+' -- /usr/bin/env -C "$(CURDIR)" chrono-worktree '+command
    assert body.count(before)==1;body=body.replace(before,after)
mf.write_text(body)
run(['git','init','-qb','dev',host]);run(['git','-C',host,'add','.'])
run(['git','-C',host,'-c','user.name=Fixture','-c','user.email=fixture@invalid','commit','-qm','Select independent hosts'])
env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_INSTALLS_DIR=str(where/'separate-installs'),MISE_DATA_DIR=str(where/'separate-mise-data'),XDG_RUNTIME_DIR='/run/user/'+str(os.getuid()),DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/'+str(os.getuid())+'/bus')
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
run(['mise','-C',pin.parent,'install','http:chrono-worktree','http:chrono-distribution'],env=env)
binaries={}
for n in ('chrono-worktree','chrono-distribution'):
    executable=run(['mise','-C',pin.parent,'which',n,'--tool','http:'+n],env=env)
    spec=tomllib.loads(profile)['tools']['http:'+n]
    assert spec['platforms']['linux-arm64']['checksum']=='sha256:'+sha(executable)
    binaries[n]={'path':executable,'digest':sha(executable),'version':spec['version']}
version=run([binaries['chrono-worktree']['path'],'--version'],env=env)
install=receipt('make',['--no-print-directory','worktree-maintenance-install','WORKTREE_CLEANUP=legacy'],cwd=host,env=env)
assert install['status']=='installed' and install['provider']=='legacy' and install['manager']=='systemd'
try:
    service,path,timer=map(Path,install['files'])
    args=shlex.split(next(s.removeprefix('ExecStart=') for s in service.read_text().splitlines() if s.startswith('ExecStart=')))
    assert args[-1]=='--legacy' and sha(args[0])==binaries['chrono-worktree']['digest']
    run(['systemctl','--user','is-enabled',path.name,timer.name],env=env)
    run(['systemctl','--user','start',service.name],env=env)
    one=receipt('make',['--no-print-directory','worktree-maintenance-run','WORKTREE_CLEANUP=legacy'],cwd=host,env=env)
    assert one['status']=='succeeded'
    sysresult=run(['systemctl','--user','show',service.name,'-p','ExecMainStatus','-p','Result'],env=env)
    assert {'Result=success','ExecMainStatus=0'}<=set(sysresult.splitlines())
    old_spec=(config/'previous-worktree.toml').read_text().strip()
    old_pin=old_spec+'\n\n[tools."http:chrono-distribution"]'+profile.split('[tools."http:chrono-distribution"]',1)[1]
    assert 'linux-arm64' not in tomllib.loads(old_pin)['tools']['http:chrono-worktree']['platforms']
    original_unit=service.read_bytes()
    state=host/'.git/worktree-maintenance'
    # Pause automatic wakeups so that queue changes during this control can be attributed to the two Make calls.
    run(['systemctl','--user','stop',path.name,timer.name],env=env)
    run(['systemctl','--user','start',service.name],env=env)
    ticket=state/'requests'/'pending-during-single-worker-rollback'
    ticket.write_bytes(b'opaque request from the earlier provider')
    registered={str(p):sha(p) for p in (service,path,timer,state/'service.json',Path(args[0]),ticket)}
    pin.write_text(old_pin)
    run(['git','-C',host,'add',str(pin)])
    run(['git','-C',host,'-c','user.name=Fixture','-c','user.email=fixture@invalid','commit','-qm','Withdraw the ARM64 worker selection'])
    withdrawn={}
    for action in ('install','run'):
        cmd=['make','--no-print-directory','worktree-maintenance-'+action,'WORKTREE_CLEANUP=legacy']
        result=subprocess.run(cmd,cwd=host,env=env,capture_output=True,text=True)
        diagnostic=(result.stdout+result.stderr).lower()
        assert result.returncode and 'chrono-worktree' in diagnostic and 'platform' in diagnostic and 'linux-arm64' in diagnostic,diagnostic
        assert service.read_bytes()==original_unit and all(sha(file)==digest for file,digest in registered.items())
        withdrawn[action]={'exit':result.returncode,'stderr':result.stderr[-2400:]}
    pin.write_text(profile)
    run(['git','-C',host,'add',str(pin)])
    run(['git','-C',host,'-c','user.name=Fixture','-c','user.email=fixture@invalid','commit','-qm','Restore the ARM64 worker selection'])
    resumed=receipt('make',['--no-print-directory','worktree-maintenance-run','WORKTREE_CLEANUP=legacy'],cwd=host,env=env)
    assert resumed['status']=='succeeded' and resumed['requests_consumed']==1 and not ticket.exists(),resumed
    reinstalled=receipt('make',['--no-print-directory','worktree-maintenance-install','WORKTREE_CLEANUP=legacy'],cwd=host,env=env)
    run(['systemctl','--user','is-enabled',path.name,timer.name],env=env)
    run(['systemctl','--user','start',service.name],env=env)
    restored=receipt('make',['--no-print-directory','worktree-maintenance-run','WORKTREE_CLEANUP=legacy'],cwd=host,env=env)
    assert reinstalled['provider']=='legacy' and restored['status']=='succeeded'

finally:
    uninstall=receipt(binaries['chrono-worktree']['path'],['host-maintenance-uninstall','--host-root',host,'--label-prefix','org.trureturing.worktree-maintenance'],env=env)
assert uninstall['status']=='uninstalled' and not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
data=dict(controller=os.environ['GITHUB_SHA'],arch=platform.machine(),platform=platform.system(),release=release,binaries=binaries,version=version,install=install,run=one,uninstall=uninstall,argv=args,systemd=sysresult,withdrawn=withdrawn,preserved=registered,resumed=resumed,restored=restored,make=sha(mf),pin=sha(pin))
(out/'summary.json').write_text(json.dumps(data,indent=2)+'\n')
