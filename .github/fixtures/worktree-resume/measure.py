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

FILES=['Makefile','.gitignore','.chrono-harness/worktree.json','Meta/worktree-allocator/mise.toml','Meta/worktree-notify/mise.toml',
       'Meta/worktree-pending/mise.toml','Meta/worktree-pending/legacy/mise.toml','Meta/worktree-pending/legacy/source/mise.toml',
       '.github/scripts/install-tools.py','.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/distribution.toml',
       '.config/mise/conf.d/chrono-pr.toml','.config/mise/conf.d/reg-interface.toml','Directory.Build.props','Directory.Packages.props','Reg/lakefile.toml','Reg/lake-manifest.json','lean-toolchain','lake-manifest.json','global.json']
import fcntl
import shutil
import sys


def measure(selection,archive,path):
    source=Path.cwd().resolve()
    common=FILES+['Meta/worktree-allocator/admission/mise.toml','Meta/worktree-allocator/admission/source/mise.toml']
    profiles=['Meta/worktree-allocator/resume/mise.toml','Meta/worktree-allocator/resume/source/mise.toml']
    out=path.parent/'resume-logs';out.mkdir(exist_ok=True)
    with archive.open('rb') as stream:assert hashlib.file_digest(stream,'sha256').hexdigest()==selection['aggregate']['sha256']
    rows={'arch':platform.machine(),'system':platform.system(),'cases':{},'installs':{},'refs':{}}
    def save():path.write_text(json.dumps(rows,indent=2)+'\n')
    def invoke(label,args):
        with (out/(label+'.log')).open('wb') as log:
            p=subprocess.run(args,stdout=log,stderr=subprocess.STDOUT,timeout=1200)
        return {'exit':p.returncode,'timed_out':False}
    def fill(host,rev,paths):
        for name in paths:
            dest=host/name;dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(subprocess.check_output(['git','-C',source,'show',rev+':'+name]))
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP',str(out))) as folder:
        tmp=Path(folder).resolve();host=tmp/'host';host.mkdir();target=tmp/"contributor's checkout";origin=tmp/'origin.git'
        binary_dir=tmp/'bin';binary_dir.mkdir();(binary_dir/'python3').symlink_to(sys.executable)
        os.environ['PATH']=str(binary_dir)+os.pathsep+os.environ['PATH']
        os.environ.update(MISE_CEILING_PATHS=str(tmp.parent),MISE_TRUSTED_CONFIG_PATHS=str(tmp),DOTNET_NOLOGO='1',
                          DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_CLI_WORKLOAD_UPDATE_NOTIFY_DISABLE='1')
        os.chdir(host)
        name='allocator-resume';branch='lane/governance/'+name;identity='codex:fixture-resume';owner='codex:original-creator'
        fill(host,selection['base'],common+['Meta/tools-release.json'])
        (host/'resume-contributor.txt').write_text('tracked\n')
        git('init','-qb','dev');git('add','.');git('-c','user.name=Fixture','-c','user.email=fixture@example.org','commit','-qm','Original consumer registration')
        git('clone','--bare','-q',host,origin,cwd=tmp);git('remote','add','origin',origin);git('fetch','-q','origin')
        cache=host/'build/tools-releases';cache.mkdir(parents=True)
        shutil.copyfile(archive,cache/(selection['aggregate']['sha256']+'.tar.gz'))
        git('worktree','add','-q','-b',branch,target,'HEAD')
        admin=Path(git('rev-parse','--absolute-git-dir',cwd=target))
        record=admin/'agent-state.json'
        record.write_text(json.dumps({'version':1,'registration':[admin.stat().st_dev,admin.stat().st_ino],'creator':owner,
                                     'allocation':{'agent':identity,'branch':'refs/heads/'+branch}}))
        program=verifier()
        args=['make','--no-print-directory','worktree','WORKTREE_ALLOCATOR=legacy','KIND=governance','NAME='+name,'BASE=HEAD','DEST='+str(target),
              'WORKTREE_AGENT_ID='+identity,'TRURETURING_REG_MANIFEST='+str(program)]
        state=host/'.git/worktree-maintenance'
        def refuse(label,arguments,marker, *, retained=False):
            before=queue(host);saved=record.read_bytes();old=git('for-each-ref','--format=%(refname) %(objectname)')
            inventory=git('worktree','list','--porcelain');content=(target/'resume-contributor.txt').read_bytes()
            result=invoke(label,arguments);text=(out/(label+'.log')).read_text()
            assert result['exit']==2 and (marker in text if marker else 'Meta/tools-release.json' not in text),(label,text[-2200:])
            assert old==git('for-each-ref','--format=%(refname) %(objectname)') and inventory==git('worktree','list','--porcelain')
            assert content==(target/'resume-contributor.txt').read_bytes() and saved==record.read_bytes() and before==queue(host),label
            absent(host)
            if not retained:absent(target)
            return dict(exit=2,queued=0)
        def lane(mode):
            result={}
            flag=state/'service.json'
            for label,stale,override in [('dirty',False,False),('stale',True,True)]:
                if stale:flag.write_text('{}\n')
                try:
                    result[label]=resume(invoke,out,mode+'-'+label,target,name,identity,program,stale=stale,override=override)
                finally:
                    if stale:flag.unlink()
            return result
        for mode in ('historical','head','rollback','restored'):
            rev=selection['base' if mode=='historical' else mode];rows['refs'][mode]=rev
            if mode!='historical':
                fill(host,rev,['Makefile',*profiles]);rows['installs'][mode]=installation()
            if mode=='rollback':
                rows['cases'][mode]=refuse('rollback',args,None)
            else:rows['cases'][mode]=lane(mode)
            save()
            if mode=='historical':
                for checkout in (host,target):
                    for relative in ('tools','build/tools-releases'):
                        directory=checkout/relative
                        if directory.exists():shutil.rmtree(directory)
                    (checkout/'Meta/tools-release.json').unlink()
                    absent(checkout)
                rows['removed_original']=refuse('original-withdrawn',args,'Meta/tools-release.json');save()
            if mode=='head':
                controls={}
                missing='Meta/tools-release.json'
                remove=lambda prefix:[v for v in args if not v.startswith(prefix)]
                controls['invalid-kind']=refuse('invalid-kind',remove('KIND=')+['KIND=unsupported'],missing)
                controls['invalid-name']=refuse('invalid-name',remove('NAME=')+['NAME=extra/path'],missing)
                controls['invalid-base']=refuse('invalid-base',remove('BASE=')+['BASE=-unsupported'],missing)
                controls['wrong-branch']=refuse('wrong-branch',remove('NAME=')+['NAME=another'],missing)
                controls['implicit']=refuse('implicit',remove('DEST='),missing)
                controls['fresh']=refuse('fresh',remove('DEST=')+['DEST='+str(tmp/'fresh'),'ALLOW_LOW_DISK=1'],missing)
                controls['unavailable-verifier']=refuse('unavailable-verifier',remove('TRURETURING_REG_MANIFEST=')+['TRURETURING_REG_MANIFEST='+str(tmp/'missing-verifier')],missing)
                manifest=target/'Reg/lake-manifest.json';authentic=manifest.read_bytes()
                manifest.write_text('{"packages":[]}\n')
                try:controls['corrupt-manifest']=refuse('corrupt-manifest',args,missing)
                finally:manifest.write_bytes(authentic)
                inspector=target/'tools/lean-inspector-reg';inspector.mkdir(parents=True)
                (inspector/'lake-manifest.json').write_text('{"packages":[]}\n')
                try:
                    controls['retained-inspector']=refuse('retained-inspector',args,missing,retained=True)
                    assert (inspector/'lake-manifest.json').read_text()=='{"packages":[]}\n'
                finally:
                    shutil.rmtree(target/'tools')
                pending=admin/'chrono-worktree-allocation-pending';pending.write_text('retained recovery evidence\n')
                try:
                    controls['recovering']=refuse('recovering',args,missing)
                    assert pending.read_text()=='retained recovery evidence\n'
                finally:pending.unlink()
                with (state/'lock').open('a') as lease:
                    fcntl.flock(lease,fcntl.LOCK_EX|fcntl.LOCK_NB)
                    controls['busy']=refuse('busy',args,missing)
                rows['controls']=controls;save()
                # Exercise an ordinary checkout which still pins the archive but has yet to materialize its target.
                for checkout in (host,target):
                    fill(checkout,selection['base'],['Meta/tools-release.json'])
                cache.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(archive,cache/(selection['aggregate']['sha256']+'.tar.gz'))
                restored_pin=resume(invoke,out,'pinned-target',target,name,identity,program,override=False)
                assert (target/'tools/.release-sha256').read_text().strip()==selection['aggregate']['sha256']
                assert not (host/'tools').exists(), 'archive backend unexpectedly materialized the caller checkout'
                rows['ordinary_pin']=restored_pin
                for checkout in (host,target):
                    for relative in ('tools','build/tools-releases'):
                        directory=checkout/relative
                        if directory.exists():shutil.rmtree(directory)
                    (checkout/'Meta/tools-release.json').unlink()
                    absent(checkout)
                save()
        assert rows['installs']['head']==rows['installs']['restored'] and rows['installs']['head']['sha256']!=rows['installs']['rollback']['sha256']
        for mode in ('head','restored'):
            for case in ('dirty','stale'):
                a=rows['cases'][mode][case];b=rows['cases']['historical'][case]
                assert {k:v for k,v in a.items() if k!='disk'}=={k:v for k,v in b.items() if k!='disk'}
                assert [(x['event'],x['path'],x['measured_path'],x['total_bytes']) for x in a['disk']]==[(x['event'],x['path'],x['measured_path'],x['total_bytes']) for x in b['disk']]
        save();os.chdir(source)


if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]),Path(sys.argv[3]))
