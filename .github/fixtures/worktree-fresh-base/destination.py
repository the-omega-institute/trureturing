"""Exercise occupied unregistered destinations through the public Make entry."""
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SHAPES = ('empty-directory', 'nonempty-directory', 'file', 'symlink', 'foreign-repository')
MODES = ('historical', 'withdrawn', 'head', 'rollback', 'restored', 'ordinary')
WHO = 'codex:destination-preflight'
PENDING = dict(event='worktree_agent_pending', agent=WHO, identity_reason=None, complete=True, pending=0, unknown=[])
ARGS = ['make','--no-print-directory','worktree','WORKTREE_ALLOCATOR=legacy','KIND=governance']
REASONS = {'empty-directory':'repository_identity', 'nonempty-directory':'repository_identity', 'file':'missing_or_linked_tree',
           'symlink':'missing_or_linked_tree', 'foreign-repository':'repository_identity'}

def git(where, *args):
    return subprocess.check_output(['git','-C',where,*args],text=True).strip()

def digest(value):
    return hashlib.sha256(value).hexdigest()

def save(path, data):
    tmp=path.with_suffix('.part')
    tmp.write_text(json.dumps(data,indent=2)+'\n')
    tmp.replace(path)

def git_state(path):
    return dict(refs=git(path,'for-each-ref','--format=%(refname) %(objectname)'),
                worktrees=git(path,'worktree','list','--porcelain'),head=git(path,'rev-parse','HEAD'))

def contents(target, shape):
    if shape=='file':
        return {'file':digest(target.read_bytes()), 'mode':target.lstat().st_mode}
    entries = {p.name:digest(p.read_bytes()) for p in target.iterdir() if p.is_file() and p.name!='.git'}
    result = dict(entries=sorted(p.name for p in target.iterdir()),files=entries,mode=target.lstat().st_mode)
    if shape=='symlink':
        result['link']=os.readlink(target)
    if shape in ('registered','foreign-repository'):
        result['git']=git_state(target)
        result['edits']=git(target,'status','--porcelain=v1','--untracked-files=all')
    return result

def git_commit(path):
    git(path,'add','-f','.')
    git(path,'-c','user.name=Fixture','-c','user.email=fixture@example.org','commit','-qm','Original')

def destination(root,host,kind):
    path=root/kind
    if kind=='file':
        path.write_bytes(b'original file\n')
    elif kind=='registered':
        git(host,'worktree','add','-qb','lane/governance/destination-registered',str(path),'HEAD')
        admin=Path(git(path,'rev-parse','--absolute-git-dir'))
        agent='codex:original'
        state=dict(version=1,registration=[admin.stat().st_dev,admin.stat().st_ino],creator=agent,
                   allocation=dict(agent=agent,branch='refs/heads/lane/governance/destination-registered'))
        (admin/'agent-state.json').write_text(json.dumps(state))
        (path/'contributor.txt').write_bytes(b'modified tracked bytes\n')
        (path/'untracked.txt').write_bytes(b'untracked bytes\n')
    else:
        if kind=='symlink':
            backing=root/'link target'
            backing.mkdir()
            path.symlink_to(backing,target_is_directory=True)
        else:
            path.mkdir()
        if kind!='empty-directory':
            (path/'original.txt').write_bytes(b'original destination bytes\n')
        if kind=='foreign-repository':
            git(path,'init','-qb','unrelated')
            git_commit(path)
            (path/'untracked.txt').write_bytes(b'untracked foreign contents\n')
    return path

def parse(stdout,stderr):
    events=[json.loads(l) for l in stdout.splitlines() if l.startswith(b'{')]
    return ([e for e in events if e.get('event')=='worktree_disk'],
            [e for e in events if e.get('event')=='worktree_init'],
            [l for l in stderr.decode().splitlines() if l.startswith('WORKTREE_FAILED ')],
            [json.loads(l.partition(b' ')[2]) for l in stderr.splitlines() if l.startswith(b'WORKTREE_AGENT_PENDING ')])

def check(call,stdout,stderr):
    disks,claims,errors,pending=parse(stdout,stderr)
    assert call['stdout_sha256']==digest(stdout) and call['stderr_sha256']==digest(stderr)
    shape=call['shape']
    target=Path(call['destination'])
    assert call['argv']==ARGS+['NAME=destination-'+shape,'DEST='+str(target),'BASE=HEAD','ALLOW_LOW_DISK=1','WORKTREE_AGENT_ID='+WHO]
    before,after=call['before'],call['after']
    assert call['previous_requests_retained'] and before['donor']==after['donor']
    first,last=before['destination'],after['destination']
    if shape=='registered' and call['mode']=='historical':
        assert set(first['entries'])<=set(last['entries'])<=set(first['entries'])|{'build','tools'}
        assert {k:v for k,v in first.items() if k!='entries'}=={k:v for k,v in last.items() if k!='entries'}
    else:
        assert first==last
    assert (disks,claims,errors,pending)==tuple(call[k] for k in ('disk','claims','reasons','pending'))
    if call['mode'] in ('withdrawn','rollback'):
        assert call['exit']==2 and call['queued']==0 and b'Meta/tools-release.json' in stderr
        assert not any((disks,claims,errors,pending))
        return
    assert call['queued']==1 and len(disks)==2
    expected=str(target)
    assert call['display']==expected
    assert [e['path'] for e in disks]==[call['donor'],expected],disks
    for e in disks:
        assert e['measured_path']==e['path'] and 0<=e['available_bytes']<=e['total_bytes'] and 0<=e['available_percent']<=100
    if shape=='registered':
        assert call['exit']==0 and not errors and len(claims)==1 and pending==[dict(PENDING,pending=1)]
        assert claims[0]['status']=='reused' and claims[0]['path']==str(target) and claims[0]['branch']=='lane/governance/destination-registered'
        assert claims[0]['maintenance']==dict(status='queued',service_installed=False)
        assert call['ownership']['creator']=='codex:original' and call['ownership']['allocation']==dict(agent=WHO,branch='refs/heads/lane/governance/destination-registered')
    else:
        assert call['exit']==2 and errors==['WORKTREE_FAILED '+REASONS[shape]] and pending==[PENDING] and not claims,(errors,pending)
        assert 'Meta/tools-release.json' not in stderr.decode()

def required(mode):
    if mode in ('historical','head'):
        return SHAPES+('registered',)
    if mode=='ordinary':
        return SHAPES
    return ('nonempty-directory',)

def measure(plan,archive,out,modes):
    source=Path.cwd().resolve()
    out=out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    report=dict(platform=sys.platform,arch=platform.machine(),commands={})
    if (out/'comparison.json').exists():
        report=json.loads((out/'comparison.json').read_bytes())
    with archive.open('rb') as stream:
        assert hashlib.file_digest(stream,'sha256').hexdigest()==plan['aggregate']['sha256']
    for mode in modes:
        rev=plan[{'historical':'base','withdrawn':'base','ordinary':'head'}.get(mode,mode)]
        with tempfile.TemporaryDirectory(dir=out) as scratch:
            root=Path(scratch).resolve()
            host=root/'host'
            host.mkdir()
            paths=set(plan['common'])|set(plan.get('paths',()))|{'.editorconfig'}
            paths.discard('Meta/FILEMAP.toml')
            paths.discard('Meta/tools-release.json')
            if mode in ('historical','ordinary'):
                paths.add('Meta/tools-release.json')
            for name in git(source,'ls-tree','-r','--name-only',rev,'--',*sorted(paths)).splitlines():
                dest=host/name
                dest.parent.mkdir(parents=True,exist_ok=True)
                dest.write_bytes(subprocess.check_output(['git','-C',source,'show',rev+':'+name]))
            (host/'contributor.txt').write_bytes(b'original tracked contents\n')
            git(host,'init','-qb','dev')
            git_commit(host)
            git(host,'clone','-q','--bare',str(host),str(root/'remote.git'))
            git(host,'remote','add','origin',str(root/'remote.git'))
            git(host,'fetch','-q','origin')
            if mode in ('historical','ordinary'):
                cache=host/'build/tools-releases'
                cache.mkdir(parents=True)
                shutil.copyfile(archive,cache/(plan['aggregate']['sha256']+'.tar.gz'))
            binary=root/'bin'
            binary.mkdir()
            (binary/'python3').symlink_to(sys.executable)
            env=dict(os.environ,PATH=str(binary)+os.pathsep+os.environ['PATH'],MISE_CEILING_PATHS=str(root),MISE_TRUSTED_CONFIG_PATHS=str(root),
                     MSBUILDDISABLENODEREUSE='1',DOTNET_CLI_USE_MSBUILD_SERVER='0',DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_NOLOGO='1')
            for shape in required(mode):
                label=mode+'-'+shape
                if label in report['commands']:
                    recorded=report['commands'][label]
                    assert recorded['host']==rev
                    check(recorded,(out/(label+'.stdout')).read_bytes(),(out/(label+'.stderr')).read_bytes())
                    continue
                print(label,flush=True)
                target=destination(root,host,shape)
                if shape=='registered':
                    cfg=host/'.config/mise/conf.d'
                    tool='http:trureturing-interface-inventory'
                    scope=dict(env,MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml',MISE_CEILING_PATHS=str(cfg.parent))
                    subprocess.run(['mise','-C',cfg,'install',tool],env=scope,check=True)
                    env['TRURETURING_REG_MANIFEST']=subprocess.check_output(['mise','-C',cfg,'which','trureturing-reg-manifest','--tool',tool],env=scope,text=True).strip()
                def snapshot():
                    return dict(donor=git_state(host),destination=contents(target,shape))
                def requests():
                    return {p.name:digest(p.read_bytes()) for p in (host/'.git/worktree-maintenance/requests').glob('*') if p.is_file()}
                args=ARGS+['NAME=destination-'+shape,'DEST='+str(target),'BASE=HEAD','ALLOW_LOW_DISK=1','WORKTREE_AGENT_ID='+WHO]
                before,prior=snapshot(),requests()
                reply=subprocess.run(args,cwd=host,env=env,capture_output=True,timeout=1200)
                after,later=snapshot(),requests()
                disk,claims,reasons,pending=parse(reply.stdout,reply.stderr)
                display=str(target)
                record=dict(mode=mode,shape=shape,host=rev,donor=str(host),destination=str(target),display=display,argv=args,exit=reply.returncode,
                            before=before,after=after,queued=len(later.keys()-prior.keys()),previous_requests_retained=prior.items()<=later.items(),
                            disk=disk,claims=claims,reasons=reasons,pending=pending,stdout_sha256=digest(reply.stdout),stderr_sha256=digest(reply.stderr))
                if shape=='registered':
                    admin=Path(git(target,'rev-parse','--absolute-git-dir'))
                    record['ownership']=json.loads((admin/'agent-state.json').read_bytes())
                (out/(label+'.stdout')).write_bytes(reply.stdout)
                (out/(label+'.stderr')).write_bytes(reply.stderr)
                report['commands'][label]=record
                save(out/'comparison.json',report)
                check(record,reply.stdout,reply.stderr)

if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4:] or MODES)
