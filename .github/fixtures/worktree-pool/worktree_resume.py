"""Exercise the explicit same-branch Make entry against an actual Git registration."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shlex
import subprocess
import tempfile
import tomllib
import uuid


def git(*args, cwd=None):
    return subprocess.check_output(['git', *map(str, args)], cwd=cwd, text=True).strip()


def installation():
    source = platform.machine() == 'aarch64' and platform.system() == 'Linux'
    profile = Path('Meta/worktree-allocator/resume')
    if source:
        profile /= 'source'
    tool = 'cargo:chrono-harness/chrono-harness-worktree' if source else 'http:chrono-worktree'
    subprocess.run(['mise', '-C', profile, 'install', tool], check=True)
    exe = Path(subprocess.check_output(['mise', '-C', profile, 'which', 'chrono-worktree', '--tool', tool], text=True).strip())
    binding = tomllib.loads((profile/'mise.toml').read_text())['tools'][tool]
    with exe.open('rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    result = {'tool':tool, 'version':binding['version'], 'sha256':digest}
    if source:
        packages = tomllib.loads((exe.parent.parent/'.crates.toml').read_text())['v1']
        package, = [k for k,v in packages.items() if k.startswith('chrono-worktree ') and 'chrono-worktree' in v]
        assert '#'+binding['version'][4:]+')' in package
        result['package'] = package
    else:
        key = 'macos-arm64' if platform.system() == 'Darwin' else 'linux-x64'
        assert binding['platforms'][key]['checksum'] == 'sha256:'+digest
    return result


def verifier():
    tool = 'http:trureturing-interface-inventory'
    env = os.environ.copy()
    folder = Path('.config/mise/conf.d').resolve()
    env.update(MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml', MISE_CEILING_PATHS=str(folder.parent))
    cmd = ['mise', '-C', folder]
    subprocess.run([*cmd, 'install', tool], env=env, check=True)
    path = Path(subprocess.check_output([*cmd, 'which', 'trureturing-reg-manifest', '--tool', tool], env=env, text=True).strip())
    assert path.is_absolute() and path.is_file()
    return path


def absent(root):
    for name in ('tools','Meta/tools-release.json','build/tools-releases'):
        p = root/name
        assert not p.exists() and not p.is_symlink(),p


def queue(root):
    directory = Path(git('rev-parse','--path-format=absolute','--git-common-dir',cwd=root))/'worktree-maintenance'
    return {p.name for p in (directory/'requests').glob('*')}


def resume(invoke, out, label, target, name, identity, program, *, stale=False, override=False):
    host = Path.cwd().resolve()
    branch = 'lane/governance/'+name
    ref = 'refs/heads/'+branch
    admin = Path(git('rev-parse','--absolute-git-dir',cwd=target))
    record_path = admin/'agent-state.json'
    record = json.loads(record_path.read_bytes())
    owner = record['creator']
    assert owner and record['registration'] == [admin.stat().st_dev,admin.stat().st_ino]
    old_head = git('rev-parse','HEAD',cwd=target)
    marker = 'branch.'+branch+'.worktreeStaleHead'
    if stale:
        git('config',marker,old_head)
    edited = target/'resume-contributor.txt'
    edited.write_bytes(b'contributor changes\n')
    old_refs = git('for-each-ref','--format=%(refname) %(objectname)','refs/heads')
    old_trees = git('worktree','list','--porcelain')
    before = queue(host)
    args = ['make','--no-print-directory','worktree','WORKTREE_ALLOCATOR=legacy','KIND=governance','NAME='+name,'DEST='+str(target),
            'BASE=HEAD','ALLOW_LOW_DISK='+str(int(override)),'WORKTREE_AGENT_ID='+identity,'TRURETURING_REG_MANIFEST='+str(program)]
    result = invoke(label,args)
    lines = (out/(label+'.log')).read_text().splitlines()
    assert result['exit']==0 and not result.get('timed_out'),(label,lines[-12:])
    jsons = [json.loads(l) for l in lines if l.startswith('{')]
    receipt, = [r for r in jsons if r.get('event')=='worktree_init']
    installed = (admin.parent.parent/'worktree-maintenance/service.json').is_file()
    assert receipt == {'event':'worktree_init','status':'reused','path':str(target),'branch':branch,'base_revision':git('rev-parse','HEAD'),
                       'removed_worktrees':[],'candidate_refusals':[],'maintenance':{'status':'queued','service_installed':installed}},receipt
    disk = [r for r in jsons if r.get('event')=='worktree_disk']
    assert [r['path'] for r in disk] == ([str(host),str(target)] if override else []),disk
    for sample in disk:
        assert sample['path']==sample['measured_path'] and 0<=sample['available_bytes']<=sample['total_bytes']
        assert sample['overridden']==(sample['available_percent']<5)
        assert abs(sample['available_percent']-100*sample['available_bytes']/sample['total_bytes'])<1e-12
    messages=[]
    for line in lines:
        kind,_,payload=line.partition(' ')
        if kind in ('WORKTREE_AGENT_PENDING','WORKTREE_AGENT_TREE'):
            messages.append((kind,json.loads(payload)))
        if line.startswith('  maintain:'):
            messages.append(('hint',line))
    assert len(messages)==3 and [m[0] for m in messages]==['WORKTREE_AGENT_PENDING','WORKTREE_AGENT_TREE','hint'],messages
    assert messages[0][1]['agent']==identity and messages[0][1]['pending']==1 and messages[0][1]['complete']
    tree=messages[1][1]
    assert tree['head']==old_head and tree['branch']==ref and tree['path']==str(target) and tree['creator']==owner
    assert tree['allocation']=={'agent':identity,'branch':ref} and tree['reason']=='no_stale_marker'
    q=shlex.quote(str(target))
    assert messages[2][1]=='  maintain: cd '+q+'; make worktree-checkpoint MESSAGE=FILE; release: make worktree-stale WORKTREE_PATH='+q+'; remove: make worktree-remove NAMES='+shlex.quote(target.name)
    assert json.loads(record_path.read_bytes())==dict(record,allocation={'agent':identity,'branch':ref})
    assert git('worktree','list','--porcelain')==old_trees and git('for-each-ref','--format=%(refname) %(objectname)','refs/heads')==old_refs
    assert git('rev-parse','HEAD',cwd=target)==old_head and edited.read_bytes()==b'contributor changes\n'
    assert subprocess.run(['git','config','--get',marker],capture_output=True).returncode==1
    delta=queue(host)-before
    assert len(delta)==1 and queue(host)==before|delta
    return {'receipt':receipt,'advisories':messages,'disk':disk,'registration':record['registration'],'creator':owner,'head':old_head,'queued':1}


def exercise(invoke, out):
    root=Path.cwd().resolve()
    absent(root)
    head=git('rev-parse','HEAD')
    before=git('worktree','list','--porcelain')
    name='resume-'+uuid.uuid4().hex
    branch='lane/governance/'+name
    who='codex:retirement-resume'
    program=verifier()
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP')) as folder:
        target=Path(folder).resolve()/"contributor's checkout"
        git('worktree','add','-q','-b',branch,target,head)
        try:
            (target/'resume-contributor.txt').write_text('tracked\n')
            git('add','resume-contributor.txt',cwd=target)
            git('-c','user.name=Fixture','-c','user.email=fixture@example.org','commit','-qm','Record contributor work',cwd=target)
            admin=Path(git('rev-parse','--absolute-git-dir',cwd=target))
            (admin/'agent-state.json').write_text(json.dumps({'version':1,'registration':[admin.stat().st_dev,admin.stat().st_ino],
                'creator':who,'allocation':{'agent':who,'branch':'refs/heads/'+branch}}))
            result={}
            for kind,stale,override in [('dirty',False,False),('stale',True,True)]:
                absent(target)
                result[kind]=resume(invoke,out,'resume-'+kind,target,name,who,program,stale=stale,override=override)
                absent(root);absent(target)
        finally:
            git('worktree','remove','--force',target)
            git('branch','-D',branch)
    assert git('worktree','list','--porcelain')==before and git('rev-parse','HEAD')==head
    return {'head':head,'calls':result,'release':installation()}
