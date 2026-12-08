"""Run only the historical Python maintenance provider on a native Linux ARM64 worker."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile

import compare_providers as fixture

runner = Path(os.environ['RUNNER_TEMP'])
output = runner/'legacy-arm-evidence'
output.mkdir()
record = json.loads((fixture.AREA/'inventory/originals.json').read_bytes())
host = Path('historical').resolve()
source = Path('owner-source').resolve()
assert (platform.system(), platform.machine()) == ('Linux','aarch64')
def git(repo,*args):
    return subprocess.check_output(['git','-C',repo,*args]).decode().strip()
assert git(host,'rev-parse','HEAD')==record['ordinary_source']
assert git(source,'rev-parse','HEAD')==record['pin']['source_sha']
archive=runner/'trureturing-tools.tar.gz'
subprocess.run(['gh','release','download',record['pin']['version'],'-R','the-omega-institute/trureturing-tools',
                '--pattern',archive.name,'-D',runner],check=True)
assert fixture.sha(archive)==record['pin']['sha256']
fixture.BIN = Path(sys.executable)
fixture.PACKAGE,fixture.STORE = archive,host
outer=output/'original-make';outer.mkdir()
try:
    with tempfile.TemporaryDirectory(dir=runner) as temp:
        fixture.exercise(Path(temp),'archive',outer)
    outer_result={'success':True,'results':json.loads((outer/'verified.json').read_bytes())['reports']}
except (AssertionError,subprocess.CalledProcessError) as failure:
    outer_result={'success':False,'failure':str(failure),'logs':{p.name:p.read_text()[-2000:] for p in outer.glob('*.stderr')}}
modules=['worktree_maintenance','worktree_protocol','worktree_pool','worktree_preservation','worktree_agent_state','worktree_publication']
paths=[f'scripts/worktree/{m}.py' for m in modules]+['scripts/maintenance_log.py']
inner_dir=runner/'source-only'
with tarfile.open(archive) as original:
    for name in paths:
        data=(source/'tools'/name).read_bytes()
        assert original.extractfile('tools/'+name).read()==data
        target=inner_dir/name;target.parent.mkdir(exist_ok=True,parents=True);target.write_bytes(data)
entry=inner_dir/paths[0]
subject=runner/'arm-legacy-example'
subprocess.run(['git','init','-qb','dev',subject],check=True)
for name in ('.chrono-harness/worktree-maintenance.json','.chrono-harness/worktree.json','.config/mise/conf.d/chrono-worktree.toml'):
    dest=subject/name;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes((host/name).read_bytes())
subprocess.run(['git','-C',subject,'add','.'],check=True)
subprocess.run(['git','-C',subject,'-c','user.email=fixture@invalid','-c','user.name=Fixture','commit','-qm','Isolated original provider inputs'],check=True)
def call(argv,env,expected=0):
    p=subprocess.run(argv,env=env,cwd=subject,capture_output=True,text=True)
    assert p.returncode==expected,(argv,p.returncode,p.stdout,p.stderr)
    return json.loads((p.stdout or p.stderr).splitlines()[-1])
assert not (subject/'tools').exists() and not (subject/'Meta/tools-release.json').exists()
base=dict(os.environ,XDG_RUNTIME_DIR='/run/user/'+str(os.getuid()),DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/'+str(os.getuid())+'/bus')
env=base|{'WORKTREE_CLEANUP':'legacy'}
args=[sys.executable,'-B',entry,'--source',subject]
negative=call([*args,'run'],base,1)
assert negative['reason']=='unsupported maintenance worker platform'
installed=call([*args,'install'],env)
assert installed['status']=='installed' and installed['provider']=='legacy' and installed['manager']=='systemd'
try:
    state=subject/'.git/worktree-maintenance'
    service=json.loads((state/'service.json').read_bytes())
    unit,path_unit,timer=(Path(p) for p in service['files'])
    assert all(p.exists() and p.is_relative_to(Path.home()/'.config/systemd/user') for p in [unit,path_unit,timer])
    command=shlex.split(next(line.removeprefix('ExecStart=') for line in unit.read_text().splitlines() if line.startswith('ExecStart=')))
    assert command[-1]=='run-installed-legacy' and command[2]==str(state/'runtime/worktree_maintenance.py')
    for name in paths:
        assert (state/'runtime'/Path(name).name).read_bytes()==(source/'tools'/name).read_bytes()
    subprocess.run(['systemctl','--user','is-enabled',path_unit.name,timer.name],env=base,check=True)
    subprocess.run(['systemctl','--user','start',unit.name],env=base,check=True)
    one=call([*args,'run'],env)
    assert one['status']=='succeeded'
    subprocess.run(['systemctl','--user','start',unit.name],env=base,check=True)
    assert json.loads((state/'status.json').read_bytes())['status']=='succeeded'
    observed=subprocess.check_output(['systemctl','--user','show',unit.name,'-p','Result','-p','ExecMainStatus'],env=base,text=True)
    assert {'Result=success','ExecMainStatus=0'}<=set(observed.splitlines())
finally:
    uninstall=call([*args,'uninstall'],env)
    assert uninstall['status']=='uninstalled'
summary=dict(source=record['pin']['source_sha'],archive=record['pin']['sha256'],host=record['ordinary_source'],
             arch=platform.machine(),system=platform.system(),controller=os.environ['GITHUB_SHA'],
             main_make=outer_result,explicit_source={'installed':installed,'unit_argv':command,'one_shot':one,'systemd':observed,
             'uninstalled':uninstall,'default':negative,'files':{p:fixture.sha(inner_dir/p) for p in paths}})
(output/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps({k:summary[k] for k in ('system','arch','source')}), 'outer',outer_result['success'], 'source and native systemd passed')
