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



WORKSPACES = {
    'inspector': ('tools/lean-inspector', 'lakefile.lean'),
    'interface': ('tools/lean-inspector-interface', 'lakefile.toml'),
    'reg': ('tools/lean-inspector-reg', 'lakefile.toml'),
}


def manifests(root):
    return {
        folder + '/' + name: (root / folder / name).read_bytes()
        for folder, config in WORKSPACES.values()
        for name in ('lake-manifest.json', config)
    }


def checksums(files):
    return {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}


def compare_states(target, expected, call):
    """Keep the same dirty checkout and Git registration across each public call."""
    assert manifests(target) == expected
    calls = {}
    contributor = target / 'inspector-contributor-note.txt'
    contributor.write_bytes(b'untracked contributor work\n')
    for case, workspace in [('healthy', None), ('corrupt', 'reg'), ('partial', 'interface')]:
        if workspace:
            path = target / WORKSPACES[workspace][0] / 'lake-manifest.json'
            if case == 'corrupt':
                path.write_bytes(b'{"packages":[]}\n')
            else:
                path.unlink()
        calls[case] = call(case)
        assert manifests(target) == expected, case
        assert contributor.read_bytes() == b'untracked contributor work\n', case
    return calls



"""Exercise normal Make with an actual registered checkout and previously installed Inspector inputs."""
import base64, hashlib, json, os, platform, shutil, subprocess, sys, tarfile, tempfile
from pathlib import Path

COMMON=['Makefile','.gitignore','.chrono-harness/worktree.json','Meta/worktree-allocator/mise.toml','Meta/worktree-notify/mise.toml','Meta/worktree-pending/mise.toml','Meta/worktree-pending/legacy/mise.toml','Meta/worktree-pending/legacy/source/mise.toml','.github/scripts/install-tools.py','.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/distribution.toml','.config/mise/conf.d/chrono-pr.toml','.config/mise/conf.d/reg-interface.toml','Directory.Build.props','Directory.Packages.props','Reg/lakefile.toml','Reg/lake-manifest.json','lean-toolchain','lake-manifest.json','global.json','Meta/local-gate/mise.toml']
for role in ('admission','resume'):
    COMMON.extend('Meta/worktree-allocator/'+role+'/'+part+'mise.toml' for part in ('','source/'))
PROFILES=['Meta/worktree-allocator/materialized/mise.toml','Meta/worktree-allocator/materialized/source/mise.toml','Meta/worktree-allocator/materialized/owner/mise.toml','Meta/worktree-allocator/prepare-materialized.py']
def measure(sel,archive,out):
    source=Path.cwd().resolve();out=out.resolve();logs=out.parent/'existing-logs';logs.mkdir(exist_ok=True)
    rows={'arch':platform.machine(),'system':platform.system(),'refs':{},'cases':{}}
    def save():out.write_text(json.dumps(rows,indent=2)+'\n')
    with tarfile.open(archive) as tar:
        originals={p:tar.extractfile(p).read() for p in sel['members']}
        assert {p:hashlib.sha256(b).hexdigest() for p,b in originals.items()}==sel['members']
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP',str(logs))) as scratch:
        tmp=Path(scratch).resolve();root=tmp/'host';root.mkdir();target=tmp/"contributor's original";bindir=tmp/'bin';bindir.mkdir();(bindir/'python3').symlink_to(sys.executable)
        os.environ.update(PATH=str(bindir)+os.pathsep+os.environ['PATH'],MISE_CEILING_PATHS=str(tmp),MISE_TRUSTED_CONFIG_PATHS=str(tmp),DOTNET_NOLOGO='1',DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_CLI_WORKLOAD_UPDATE_NOTIFY_DISABLE='1')
        def fill(dest,rev,names):
            for name in names:
                d=dest/name;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(subprocess.check_output(['git','-C',source,'show',rev+':'+name]))
        def invoke(label,command):
            with (logs/(label+'.log')).open('wb') as log:p=subprocess.run(command,cwd=root,stdout=log,stderr=subprocess.STDOUT,timeout=900)
            return {'exit':p.returncode,'timed_out':False}
        def remove_cache(p):shutil.rmtree(p) if p.is_dir() else p.unlink(missing_ok=True)
        fill(root,sel['base'],COMMON+['Meta/tools-release.json'])
        os.chdir(root);git('init','-qb','dev');git('add','.');git('-c','user.name=Fixture','-c','user.email=test@example.com','commit','-qm','Ordinary installation')
        name='materialized';branch='lane/governance/'+name;who='codex:materialized-owner'
        git('worktree','add','-qb',branch,target,'HEAD')
        tracked=target/'resume-contributor.txt';tracked.write_bytes(b'tracked\n');git('add',tracked.name,cwd=target);git('-c','user.name=Fixture','-c','user.email=test@example.com','commit','-qm','Original contributor',cwd=target)
        admin=Path(git('rev-parse','--absolute-git-dir',cwd=target));record=admin/'agent-state.json';record.write_text(json.dumps({'version':1,'registration':[admin.stat().st_dev,admin.stat().st_ino],'creator':who,'allocation':{'agent':who,'branch':'refs/heads/'+branch}}))
        cache=root/'build/tools-releases';cache.mkdir(parents=True);shutil.copyfile(archive,cache/(sel['aggregate']['sha256']+'.tar.gz'))
        reg=verifier()
        def states(label):
            def call(case):return resume(invoke,logs,label+'-'+case,target,name,who,reg)
            return compare_states(target,originals,call)
        def inject():
            for p,buf in originals.items():
                item=target/p;item.parent.mkdir(exist_ok=True,parents=True);item.write_bytes(buf)
        inject()
        for mode in ['historical','withdrawn','head','rollback','restored','ordinary']:
            key={'historical':'base','withdrawn':'base','ordinary':'head'}.get(mode,mode);rev=sel[key];rows['refs'][mode]=rev
            if mode=='withdrawn':
                for checkout in (root,target):
                    for dest in ('tools','build/tools-releases','Meta/tools-release.json'):remove_cache(checkout/dest)
                inject()
            if mode=='ordinary':
                for checkout in (root,target):fill(checkout,sel['base'],['Meta/tools-release.json'])
            if mode not in ('historical','withdrawn'):fill(root,rev,[p for p in sel['paths'] if p!='Meta/FILEMAP.toml'])
            if mode in ('withdrawn','rollback'):
                old=queue(root);state=record.read_bytes()
                p=invoke(mode,['make','--no-print-directory','worktree','WORKTREE_ALLOCATOR=legacy','KIND=governance','NAME='+name,'DEST='+str(target),'BASE=HEAD','WORKTREE_AGENT_ID='+who,'TRURETURING_REG_MANIFEST='+str(reg)])
                assert p['exit']==2 and queue(root)==old and record.read_bytes()==state
                assert manifests(target)==originals
                rows['cases'][mode]={'exit':2,'queued':0};save();continue
            rows['cases'][mode]=states(mode)
            if mode!='historical':
                assert not (root/'tools').exists() and not (target/'tools/.release-sha256').exists()
                assert not list((target/'build/tools-releases').glob('*.tar.gz'))
                for case in ('healthy','partial','corrupt'):
                    assert rows['cases'][mode][case]==rows['cases']['historical'][case],(case,mode)
            save()
if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]).resolve(),Path(sys.argv[3]))
