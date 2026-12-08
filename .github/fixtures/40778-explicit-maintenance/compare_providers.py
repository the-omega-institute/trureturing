"""Exercise the installed service and the one-shot worker in disposable clones."""
from pathlib import Path
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
import platform
import plistlib
import shlex
import shutil
import subprocess
import sys
import tempfile

AREA=Path(__file__).resolve().parent
ROOT=AREA.parent
HOST=json.loads((AREA/'inventory/originals.json').read_bytes())
STORE=ROOT/'current-caller-inventory/search-brief-dev-candidate/host.git'
PACKAGE=ROOT/'pair-after-230/155/release/trureturing-tools.tar.gz'
BIN=AREA/'local/executables/explicit-draft'
PATHS=('Makefile','.editorconfig','.gitignore','.chrono-harness/worktree.json','.chrono-harness/worktree-maintenance.json',
       'Meta/worktree-run/mise.toml','Meta/worktree-install/mise.toml','Meta/tools-release.json','.config/mise/conf.d/chrono-worktree.toml',
       '.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/distribution.toml','.config/mise/conf.d/chrono-pr.toml',
       '.github/scripts/install-tools.py','Reg/lakefile.toml','Reg/lake-manifest.json','lean-toolchain','lake-manifest.json')
def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def save(path,value):path.write_text(json.dumps(value,indent=2)+'\n')
def script(path,body):
    path.write_text('#!'+sys.executable+'\n'+body);path.chmod(0o755)

@contextmanager
def locked(path):
    path.parent.mkdir(exist_ok=True,parents=True)
    with path.open('a') as f:
        fcntl.flock(f,fcntl.LOCK_EX)
        yield

def cache_workers(main, folder, binary, env, version, platform_name):
    import tomllib
    installs = folder / 'mise-installs'
    env['MISE_INSTALLS_DIR'] = str(installs)
    env['MISE_OFFLINE'] = '1'
    local = installs / 'http-chrono-worktree' / version
    local.mkdir(parents=True)
    shutil.copy2(binary, local / 'chrono-worktree')
    dist = tomllib.loads((main / '.config/mise/conf.d/distribution.toml').read_text())['tools']['http:chrono-distribution']
    distribution = Path(subprocess.check_output(['mise', 'where', 'http:chrono-distribution@' + dist['version']], text=True).strip()) / 'chrono-distribution'
    assert 'sha256:' + sha(distribution) == dist['platforms'][platform_name]['checksum']
    dist_local = installs / 'http-chrono-distribution' / dist['version']
    dist_local.mkdir(parents=True)
    shutil.copy2(distribution, dist_local / 'chrono-distribution')
    return distribution, dist

def prepare_host_candidate(main, folder, binary, env, out, release_pin=None):
    import tomllib
    version = '0.1.27-local.40778'
    digest = sha(binary)
    # Mise's install cache is private to this fixture. Only this host's actual
    # platform has executable bytes. The component has no published assets.
    platform_name, asset = ('macos-arm64', 'macos-aarch64') if sys.platform == 'darwin' else ('linux-x64', 'linux-x86_64')
    pin = (
        '[tools."http:chrono-worktree"]\n'
        f'version = "{version}"\nbin = "chrono-worktree"\n\n'
        f'[tools."http:chrono-worktree".platforms.{platform_name}]\n'
        f'url = "https://github.com/chrono-harness/chrono-harness-worktree/releases/download/v{version}/chrono-worktree-{asset}"\n'
        f'checksum = "sha256:{digest}"\n'
    )
    if release_pin is not None:
        pin = release_pin
        spec = tomllib.loads(pin)['tools']['http:chrono-worktree']
        version = spec['version']
        assert spec['platforms'][platform_name]['checksum'] == 'sha256:' + digest
    profile = main / 'Meta/worktree-explicit'
    profile.mkdir()
    (profile / 'mise.toml').write_text(pin)
    distribution, dist = cache_workers(main,folder,binary,env,version,platform_name)
    makefile = main / 'Makefile'
    text = makefile.read_text()
    for action in ('run', 'install'):
        target = 'worktree-maintenance-' + action
        old = target + ': | install-tools\n\t@$(MAKE) --no-print-directory -C tools ' + target + ' WORKTREE_CLEANUP=legacy'
        tools = 'http:chrono-worktree'
        command = 'host-maintenance --host-root . --legacy'
        if action == 'install':
            tools += ' http:chrono-distribution'
            command = 'host-maintenance-install --host-root . --label-prefix org.trureturing.worktree-maintenance --worker-pin Meta/worktree-explicit/mise.toml --legacy'
        new = target + ':\n\t@MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/worktree-explicit exec ' + tools + ' -- /usr/bin/env -C "$(CURDIR)" chrono-worktree ' + command
        assert text.count(old) == 1
        text = text.replace(old, new)
    makefile.write_text(text)
    (main / 'Meta/tools-release.json').unlink()
    (out / 'candidate-makefile').write_text(text)
    (out / 'fixture-pin.toml').write_text(pin)
    return {'worktree': digest, 'distribution': sha(distribution), 'makefile': sha(makefile), 'distribution_version': dist['version']}

def pin_transition(main, folder, env, state, service, config, installed, entry, invoke, git, out):
    import tomllib
    profile = Path('Meta/worktree-explicit/mise.toml')
    path = main / profile
    candidate_pin = path.read_bytes()
    previous_pin = (main / 'Meta/worktree-run/mise.toml').read_bytes()
    previous = tomllib.loads(previous_pin.decode())['tools']['http:chrono-worktree']
    name = previous['version']
    platform_name = 'macos-arm64' if sys.platform == 'darwin' else 'linux-x64'
    previous_binary = Path(subprocess.check_output(['mise','where','http:chrono-worktree@' + name],text=True).strip())/'chrono-worktree'
    previous_sha = sha(previous_binary)
    assert previous['platforms'][platform_name]['checksum'] == 'sha256:' + previous_sha
    cached = Path(env['MISE_INSTALLS_DIR'])/'http-chrono-worktree'/name
    cached.mkdir()
    shutil.copy2(previous_binary,cached/'chrono-worktree')
    service_state = {str(p):sha(p) for p in [state/'service.json', state/'status.json', config, Path(installed[0])]}
    (state/'requests/transition-pending').write_text('preserve on rejection')
    def commit_pin(contents, title):
        path.write_bytes(contents)
        git('add',profile)
        git('commit','-qm',title)
        assert git('diff-tree','--no-commit-id','--name-only','-r','HEAD') == str(profile)
        return git('rev-parse','HEAD')
    before = git('rev-parse','HEAD')
    rollback = commit_pin(previous_pin,'Select the released predecessor')
    selected = subprocess.check_output(['mise','-C',str(path.parent),'which','chrono-worktree'],cwd=main,env=env,text=True).strip()
    assert sha(Path(selected))==previous_sha
    failures = {}
    for action in ('install','run'):
        argv = entry(action)
        proc = subprocess.run(argv,cwd=main,env=env,capture_output=True,timeout=120)
        (out/('rollback-'+action+'.stderr')).write_bytes(proc.stderr)
        (out/('rollback-'+action+'.stdout')).write_bytes(proc.stdout)
        assert proc.returncode==2,(action,proc.returncode,proc.stdout,proc.stderr)
        assert all(sha(Path(p))==d for p,d in service_state.items())
        assert sorted(f.name for f in (state/'requests').iterdir())==['transition-pending']
        failures[action]={'argv':argv,'exit':proc.returncode,'stdout_sha256':sha(out/('rollback-'+action+'.stdout')),'stderr_sha256':sha(out/('rollback-'+action+'.stderr'))}
    restored = commit_pin(candidate_pin,'Restore the tested component')
    assert git('rev-parse','HEAD^{tree}') == git('rev-parse',before+'^{tree}')
    assert sha(Path(subprocess.check_output(['mise','-C',str(path.parent),'which','chrono-worktree'],cwd=main,env=env,text=True).strip())) == sha(Path(installed[0]))
    reinstall = invoke('restore-install',entry('install'))
    assert reinstall['provider']=='legacy' and reinstall['notification']['status']=='queued'
    complete = invoke('restore-run',entry('run'))
    assert complete['status']=='succeeded' and complete['requests_consumed']==2
    return {'changed_file':str(profile),'current':before,'rollback':rollback,'restored':restored,'restored_tree':git('rev-parse','HEAD^{tree}'),
            'previous':{'version':name,'sha256':previous_sha},'rollback_results':failures,'selected_service_files_preserved':service_state}

def exercise(folder,mode,out,release_pin=None,checkout=None):
    archive=mode=="archive"
    main=folder/'main';main.mkdir(parents=True)
    user=folder/'fixture-user';user.mkdir()
    tools=folder/'fixture-bin';tools.mkdir()
    (tools/'python3').symlink_to(sys.executable)
    for manager in ('launchctl','systemctl'):
        script(tools/manager,'''from pathlib import Path
import json,os,sys
where=Path(__file__).resolve().parents[1]
assert Path(os.environ["HOME"]).resolve()==where/"fixture-user"
with (where/"services.jsonl").open("a") as log:
 print(json.dumps([Path(__file__).name,*sys.argv[1:]]),file=log)
if (where/"reject-service-control").is_file():sys.exit(91)
''')
    binary=BIN.resolve(strict=True)
    # The local candidate has no released archive. The acquisition fixture
    # supplies its exact compiled bytes to the production install verifier.
    if mode=="native":
        shutil.copy2(binary,folder/'candidate-binary')
        script(tools/'chrono-distribution','''from pathlib import Path
import hashlib,json,sys
base=Path(__file__).resolve().parents[1]
binary=base/"candidate-binary"
assert "install-http" in sys.argv and "chrono-harness/chrono-harness-worktree" in sys.argv
print(json.dumps(dict(installed=True,program="chrono-worktree",sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),path=str(binary),size=binary.stat().st_size)))
''')
    env={**os.environ,'HOME':str(user),'PATH':str(tools)+os.pathsep+os.environ['PATH'],'MISE_TRUSTED_CONFIG_PATHS':str(folder),
         'MISE_CEILING_PATHS':str(folder),'MISE_DATA_DIR':os.environ.get('MISE_DATA_DIR',str(Path.home()/'.local/share/mise'))}
    for key in ('WORKTREE_CLEANUP','MAKEFLAGS','MFLAGS','MAKELEVEL','GIT_INDEX_FILE','GIT_DIR','GIT_WORK_TREE'):env.pop(key,None)
    def git(*args,extra=None):
        return subprocess.check_output(['git','-C',main,*map(str,args)],text=True,env=env|(extra or {})).strip()
    if checkout is not None:
        assert mode=='transition' and release_pin
        import tomllib
        src=checkout['database']
        rev=checkout['revision']
        git('init','-q')
        objects=Path(subprocess.check_output(['git','-C',src,'rev-parse','--path-format=absolute','--git-path','objects'],text=True).strip())
        (main/'.git/objects/info/alternates').write_text(str(objects)+'\n')
        public_remote='https://github.com/the-omega-institute/trureturing.git'
        git('remote','add','source',public_remote)
        git('config','remote.source.promisor','true')
        git('config','remote.source.partialclonefilter','blob:none')
        git('sparse-checkout','init','--no-cone')
        git('sparse-checkout','set','--no-cone',*('/'+p for p in (*PATHS,'Meta/worktree-explicit/mise.toml','.config/mise/conf.d/')))
        git('checkout','--detach','-q',rev)
        assert git('rev-parse','HEAD')==rev and git('status','--porcelain')==''
        assert (main/'Meta/worktree-explicit/mise.toml').read_text()==release_pin
        assert (main/'Meta/tools-release.json').is_file()==checkout['aggregate']
        spec=tomllib.loads(release_pin)['tools']['http:chrono-worktree']
        platform_name='macos-arm64' if sys.platform=='darwin' else 'linux-x64'
        assert spec['platforms'][platform_name]['checksum']=='sha256:'+sha(binary)
        distribution,dist=cache_workers(main,folder,binary,env,spec['version'],platform_name)
        host_build=dict(worktree=sha(binary),distribution=sha(distribution),makefile=sha(main/'Makefile'),distribution_version=dist['version'],revision=rev,tree=git('rev-parse','HEAD^{tree}'))
        git('config','user.name','Fixture');git('config','user.email','fixture@localhost')
        empty=subprocess.check_output(['git','-C',main,'mktree'],input=b'').decode().strip()
        old=git('commit-tree',empty,'-m','Expired fixture',extra={'GIT_AUTHOR_DATE':'2020-01-01T00:00:00Z','GIT_COMMITTER_DATE':'2020-01-01T00:00:00Z'})
        recent=git('commit-tree',empty,'-m','Current fixture')
        git('remote','add','origin',folder/'origin.git')
        git('init','--bare','-q',folder/'origin.git')
    else:
        for name in PATHS:
            dest=main/name;dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_bytes(subprocess.check_output(['git','-C',STORE,'show',HOST['ordinary_source']+':'+name]))
        host_build=prepare_host_candidate(main,folder,binary,env,out,release_pin) if mode in ('host','transition') else None
        git('init','-qb','dev');git('config','user.name','Fixture');git('config','user.email','fixture@localhost');git('add','.')
        git('commit','-qm','Expired fixture',extra={'GIT_AUTHOR_DATE':'2020-01-01T00:00:00Z','GIT_COMMITTER_DATE':'2020-01-01T00:00:00Z'});old=git('rev-parse','HEAD')
        git('commit','-q','--allow-empty','-m','Current fixture')
        git('remote','add','origin',folder/'origin.git');git('clone','--bare','-q',main,folder/'origin.git')
        recent='HEAD'
    for name in ('clean','dirty','locked','recent','initializing'):
        tree=folder/name;git('worktree','add','-qb',name,tree, recent if name=='recent' else old)
        if name=='dirty':(tree/'untouched-source.txt').write_text('isolated source\n')
        if name=='locked':git('worktree','lock','--reason','fixture',tree)
    if archive:
        cache=main/'build/tools-releases';cache.mkdir(parents=True);os.link(PACKAGE,cache/(sha(PACKAGE)+'.tar.gz'))
    state=main/'.git/worktree-maintenance';requests=state/'requests';requests.mkdir(parents=True)
    reports={}
    def invoke(case,argv,expected=0):
        row=subprocess.run(list(map(str,argv)),cwd=main,env=env,capture_output=True,timeout=180)
        (out/(case+'.stdout')).write_bytes(row.stdout);(out/(case+'.stderr')).write_bytes(row.stderr)
        assert row.returncode==expected,(case,row.returncode,row.stdout[-550:],row.stderr[-550:])
        receipt=json.loads(row.stdout.splitlines()[-1]);reports[case]=receipt
        return receipt
    def entry(action):
        if archive or mode in ('host','transition'):return ['make','--no-print-directory','worktree-maintenance-'+action,'WORKTREE_CLEANUP=legacy']
        if action=='install':return [binary,'host-maintenance-install','--host-root',main,'--label-prefix','org.trureturing.worktree-maintenance','--worker-pin','.config/mise/conf.d/chrono-worktree.toml','--legacy']
        return [binary,'host-maintenance','--host-root',main,'--legacy']
    if mode=='guarded':
        argv=['make','--no-print-directory','worktree-maintenance-run']
        (requests/'previous-format').write_text('old opaque request')
        with locked(state/'lock'):
            busy=invoke('busy',argv)
        okay=invoke('one-shot',argv)
        assert busy['status']=='busy' and busy['requests_consumed']==0
        assert okay['status']=='succeeded' and okay['requests_consumed']==0 and (requests/'previous-format').is_file()
        assert not (folder/'clean').exists() and (folder/'dirty/untouched-source.txt').is_file() and (folder/'locked').exists() and (folder/'recent').exists()
        save(out/'verified.json',{'source':HOST['ordinary_source'],'reports':reports,'explicit_mode':False,'native_source_retained':True})
        return okay['status']
    with locked(state/'lock'):
        busy=invoke('busy',entry('run'));assert busy=={'event':'worktree_maintenance','status':'busy','requests_consumed':0}
    for label in ('install','refresh'):
        registered=invoke(label,entry('install'));service=json.loads((state/'service.json').read_bytes())
        assert registered==service|{'status':'installed','notification':{'status':'queued','service_installed':True}}
        assert service['provider']=='legacy' and service['manager']==('launchd' if sys.platform=='darwin' else 'systemd')
        assert all(Path(file).is_relative_to(user) for file in service['files'])
    config=Path(service['files'][0])
    if sys.platform=='darwin':installed=plistlib.loads(config.read_bytes())['ProgramArguments']
    else:installed=shlex.split(next(line.removeprefix('ExecStart=') for line in config.read_text().splitlines() if line.startswith('ExecStart=')))
    assert any(Path(arg).is_relative_to(state/'runtime') for arg in installed)
    if not archive:assert sha(Path(installed[0]))==sha(binary) and installed[-1]=='--legacy'
    (requests/'previous-format').write_text('old opaque request')
    key=hashlib.sha256(os.fsencode(folder/'initializing')).hexdigest()
    with locked(main/'.git/worktree-initialization'/(key+'.lock')):
        complete=invoke('installed-run',installed)
    assert complete['status']=='succeeded' and complete['requests_consumed']==3 and not list(requests.iterdir())
    assert complete==json.loads((state/'status.json').read_bytes())
    assert complete['thresholds']=={'reuse_seconds':14400,'remove_seconds':21600}
    normalized={Path(item['path']).name:(item['outcome'],item['reason']) for item in complete['items']}
    expected={name:('removed','head_older_than_6h') for name in ('clean','dirty','locked')}
    expected.update(recent=('retained','head_not_older_than_6h'),initializing=('retained','initialization_in_progress'))
    assert normalized==expected and all(git('rev-parse','refs/heads/'+name)==old for name in ('clean','dirty','locked','initializing'))
    assert not (folder/'dirty/untouched-source.txt').exists() and (folder/'recent').is_dir()
    restored=invoke('one-shot',entry('run'));assert restored['requests_consumed']==0 and restored['status']=='succeeded'
    failed_target=folder/'displaced'
    git('worktree','add','-qb','displaced',failed_target,old)
    original=(failed_target/'.git').read_bytes()
    (failed_target/'.git').unlink()
    # A replacement bare repository is not the registered worktree.
    for name in ('refs','objects'):(failed_target/name).mkdir()
    (failed_target/'HEAD').write_text('ref: refs/heads/dev\n')
    (requests/'retained-on-refusal').write_text('still queued')
    failed=invoke('refusal',entry('run'),2 if archive or mode in ('host','transition') else 1)
    assert failed['status']=='failed' and failed['requests_consumed']==0 and (requests/'retained-on-refusal').is_file()
    assert any(
        Path(row['path']).name=='displaced' and row['reason']=='foreign_repository' and row['outcome']=='failed' for row in failed['items'])
    for name in ('refs','objects'):(failed_target/name).rmdir()
    (failed_target/'HEAD').unlink();(failed_target/'.git').write_bytes(original)
    recovered=invoke('restored',entry('run'))
    assert recovered['status']=='succeeded' and recovered['requests_consumed']==1 and not failed_target.exists()
    assert json.loads((state/'status.json').read_bytes())==recovered
    if mode=='transition':
        host_build['pin_transition']=pin_transition(main,folder,env,state,service,config,installed,entry,invoke,git,out)
    (requests/'after-uninstall').write_text('pending')
    if archive:
        uninstall=['make','--no-print-directory','-C',main/'tools','worktree-maintenance-uninstall','WORKTREE_CLEANUP=legacy']
    else:
        uninstall=[binary,'host-maintenance-uninstall','--host-root',main,'--label-prefix','org.trureturing.worktree-maintenance']
    removed=invoke('uninstall',uninstall)
    assert removed['status']=='uninstalled' and not (state/'service.json').exists()
    assert (requests/'after-uninstall').is_file() and (state/'status.json').is_file()
    if mode in ('host','transition'):
        assert not (main/'tools').exists() and (main/'Meta/tools-release.json').is_file()==bool(checkout and checkout['aggregate'])
    records=[json.loads(line) for line in (folder/'services.jsonl').read_text().splitlines()]
    save(out/'verified.json',{'source':str(HOST['ordinary_source']),'candidate':None if archive else sha(binary),'historical':sha(PACKAGE),'manager_calls':records,
                              'local_platform':platform.platform(),'items':normalized,'reports':reports,'installed':installed,**({'fixture_build':host_build} if host_build else {})})
    return sorted(normalized)

if __name__=='__main__':
    mode=sys.argv[1];assert mode in ('archive','native','guarded','host','transition') and sha(PACKAGE)==HOST['pin']['sha256']
    area=AREA/'local'/mode;area.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=AREA) as temp:
        print(exercise(Path(temp).resolve(),mode,area),flush=True)
