"""Install the actual OS service through the contributor's Make target, then withdraw and restore its source."""
from pathlib import Path
import hashlib
import json
import os
import platform
import plistlib
import shlex
import subprocess
import sys
import tomllib

host = Path(sys.argv[1]).resolve()
plan = json.loads(Path(sys.argv[2]).read_bytes())
out = Path(os.environ['RUNNER_TEMP'])/'explicit-install'
out.mkdir()
platform_name = platform.system()+'-'+platform.machine()
profile = host/plan['profile']
state = host/'.git/worktree-maintenance'
queue = state/'requests'
queue.mkdir(parents=True, exist_ok=True)
current = profile.read_bytes()
before = current.replace(plan['source'].encode(), plan['previous'].encode())
assert before != current
env = dict(os.environ, MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_CEILING_PATHS=str(host.parent))
make = ['make', '--no-print-directory', 'worktree-maintenance-install', 'WORKTREE_CLEANUP=legacy']
if platform_name == 'Linux-aarch64':
    make.append('worktree_explicit_platform=Linux-source-fixture')
    env.update(XDG_RUNTIME_DIR=f'/run/user/{os.getuid()}', DBUS_SESSION_BUS_ADDRESS=f'unix:path=/run/user/{os.getuid()}/bus')
else:
    assert platform_name == 'Darwin-x86_64', platform_name

def call(args):
    return subprocess.run(args, cwd=host, env=env, capture_output=True, text=True)

def ok(args):
    result = call(args)
    assert result.returncode == 0, (args, result.stdout, result.stderr)
    return result.stdout.strip()

def save_result(case, result):
    (out/(case+'.stdout')).write_text(result.stdout)
    (out/(case+'.stderr')).write_text(result.stderr)

def digest(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()

assert ok(['git','rev-parse','HEAD']) == plan['candidate']
assert '--worker-source-pin '+plan['profile'] in ok([make[0],'-n',*make[1:]])
assert not (host/'tools').exists()
ok(['git','config','user.name','Qualification'])
ok(['git','config','user.email','qualification@localhost'])
tree = ok(['git','rev-parse','HEAD^{tree}'])
results = {}
for case, revision in [('selected',plan['source']),('rollback',plan['previous']),('restored',plan['source'])]:
    if case != 'selected':
        profile.write_bytes(before if case == 'rollback' else current)
        ok(['git','add','--',plan['profile']])
        ok(['git','commit','-qm',case+' only the Worktree source pin'])
        assert ok(['git','diff','--name-only','HEAD^','HEAD']) == plan['profile']
    profile_bytes = subprocess.check_output(['git','show','HEAD:'+plan['profile']],cwd=host)
    assert tomllib.loads(profile_bytes.decode())['tools'][plan['tool']]['version'] == 'rev:'+revision
    event = queue/('contributor-'+case)
    event.write_text('pending\n')
    if case == 'restored':
        assert ok(['git','rev-parse','HEAD^{tree}']) == tree
    result = call(make)
    save_result(case,result)
    if case == 'rollback':
        assert result.returncode==2 and 'expected --worker-pin PATH' in result.stdout+result.stderr, (result.stdout,result.stderr)
        assert event.is_file() and not (state/'service.json').exists()
        results[case] = dict(source=revision, exit=result.returncode, request_preserved=True)
        continue
    assert result.returncode==0,(result.stdout,result.stderr)
    installed = json.loads(result.stdout.splitlines()[-1])
    record = json.loads((state/'service.json').read_bytes())
    assert installed['status']=='installed' and installed['provider']=='legacy' and record['provider']=='legacy'
    config = Path(installed['files'][0])
    if platform.system() == 'Linux':
        assert record['manager']=='systemd'
        command = shlex.split(next(s.removeprefix('ExecStart=') for s in config.read_text().splitlines() if s.startswith('ExecStart=')))
        ok(['systemctl','--user','start',config.name])
        observed = ok(['systemctl','--user','show',config.name,'-p','Result','-p','ExecMainStatus'])
        assert {'Result=success','ExecMainStatus=0'} <= set(observed.splitlines())
    else:
        assert record['manager']=='launchd'
        command = plistlib.loads(config.read_bytes())['ProgramArguments']
        ok(['launchctl','print',record['target']])
    worker = Path(command[0])
    assert worker.parent==state/'runtime' and worker.name=='chrono-worktree-'+digest(worker)
    assert command[1:]==['host-maintenance','--host-root',str(host),'--legacy']
    # Wait for the OS worker's filesystem effects. Register first so a quick exit is observable.
    watch = """const fs=require('node:fs'); const [s,q,...events]=process.argv.slice(1);
const wake=()=>{try {if(JSON.parse(fs.readFileSync(s+'/status.json')).status==='succeeded' &&
events.every(e=>!fs.existsSync(q+'/'+e))) {a.close(); b.close()}} catch(e){if(e.code!=='ENOENT'&&!(e instanceof SyntaxError)) throw e}};
const a=fs.watch(s,wake), b=fs.watch(q,wake); wake()"""
    markers = [event.name] + (['contributor-rollback'] if case=='restored' else [])
    subprocess.run(['node','-e',watch,state,queue,*markers],cwd=host,env=env,timeout=120,check=True)
    remove = json.loads(ok([worker,'host-maintenance-uninstall','--host-root',host,'--label-prefix','org.trureturing.worktree-maintenance']))
    assert remove['status']=='uninstalled' and not (state/'service.json').exists()
    results[case] = dict(source=revision,exit=0,worker=digest(worker),manager=record['manager'],processed=markers)
assert not (host/'tools').exists()
(out/'result.json').write_text(json.dumps(dict(candidate=plan['candidate'],platform=platform_name,states=results),indent=2)+'\n')
