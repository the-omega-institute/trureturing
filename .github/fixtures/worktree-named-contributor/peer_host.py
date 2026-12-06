"""Compare actual contributor allocations in occupied Git pools through the public Make entry."""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import time

COMMON=['Makefile','.gitignore','.chrono-harness/worktree.json','Meta/worktree-allocator/mise.toml','Meta/worktree-notify/mise.toml','Meta/worktree-pending/mise.toml','Meta/worktree-pending/legacy/mise.toml','Meta/worktree-pending/legacy/source/mise.toml','.github/scripts/install-tools.py','.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/distribution.toml','.config/mise/conf.d/chrono-pr.toml','.config/mise/conf.d/reg-interface.toml','Directory.Build.props','Directory.Packages.props','Reg/lakefile.toml','Reg/lake-manifest.json','lean-toolchain','lake-manifest.json','global.json']
for role in ('admission','resume'):
    COMMON.extend(f'Meta/worktree-allocator/{role}/{p}mise.toml' for p in ('','source/'))
# This baseline has the original registered and materialized providers under the dispatcher.
COMMON.extend(['Meta/worktree-allocator/contributors.json','Meta/local-gate/mise.toml','Meta/worktree-allocator/materialized/owner/mise.toml'])
for role in ('dispatch','materialized'):
    COMMON.extend('Meta/worktree-allocator/'+role+'/'+part+'mise.toml' for part in ('','source/'))

SAMPLES = ('marked', 'retained', 'aged')
MODES = ('historical', 'withdrawn', 'head', 'rollback', 'owner_rollback', 'restored', 'ordinary', 'failure')
REF = {'historical':'base', 'withdrawn':'base', 'ordinary':'head', 'failure':'head'}
AGENT = 'codex:peer-pool'
BRANCH = 'refs/heads/lane/governance/peer-pool'
ARGS = ['make', '--no-print-directory', 'worktree', 'WORKTREE_ALLOCATOR=legacy',
        'KIND=governance', 'NAME=peer-pool', 'BASE=origin/dev', 'ALLOW_LOW_DISK=1']


def git(path, *args, env=None):
    return subprocess.check_output(['git','-C',path,*map(str,args)],env=env,text=True).strip()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def archive_sources(file):
    with tarfile.open(file) as archive:
        sln = 'tools/StrataLint.sln'
        names = {sln, 'tools/tests/Directory.Build.props'}
        for line in archive.extractfile(sln).read().decode('utf-8-sig').splitlines():
            if line.startswith('Project(') and '.csproj"' in line:
                project = Path('tools') / line.split('", "')[1].replace(chr(92), '/')
                names.update([str(project), str(project.parent/'packages.lock.json')])
        assert len(names)==106
        return {name:digest(archive.extractfile(name).read()) for name in names}


def fill(source, rev, names, host):
    packed = subprocess.check_output(['git','-C',source,'archive',rev,'--',*sorted(names)])
    with tarfile.open(fileobj=io.BytesIO(packed)) as files:
        for item in files:
            if item.isfile():
                assert item.name in names
                dest=host/item.name
                dest.parent.mkdir(exist_ok=True, parents=True)
                dest.write_bytes(files.extractfile(item).read())
                dest.chmod(item.mode)


def prepare_peer(host, label, *, hours=1, marked=False, dirty=False, detached=False, bad_pin=False, branch_name=None):
    path = host.parent/label
    short = branch_name or 'lane/governance/'+label.split(' ')[0]
    opts = ['--detach'] if detached else ['-b',short]
    git(host,'worktree','add','-q',*opts,path,'HEAD')
    env=dict(os.environ)
    date = str(int(time.time()-hours*3600))+' +0000'
    env.update(GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date)
    if bad_pin:
        (path/'lean-toolchain').write_text('wrong pinned compiler\n')
        git(path,'add','lean-toolchain')
    git(path,'-c','user.name=Original','-c','user.email=original@example.org','commit','-q','--allow-empty','-m',label,env=env)
    head = git(path,'rev-parse','HEAD')
    branch = 'HEAD' if detached else 'refs/heads/'+short
    if marked:
        git(host,'config','branch.'+short+'.worktreeStaleHead',head)
    admin = Path(git(path,'rev-parse','--absolute-git-dir'))
    creator='codex:'+label.replace(' ','-')
    state={'version':1,'registration':[admin.stat().st_dev,admin.stat().st_ino],
           'creator':creator,'allocation':{'agent':creator,'branch':branch}}
    (admin/'agent-state.json').write_text(json.dumps(state))
    if dirty:
        (path/'contributor.txt').write_text('original tracked edits\n')
        (path/'user-local.txt').write_text('original untracked bytes\n')
    return dict(path=str(path), branch=branch, head=head, marked=marked, dirty=dirty,
                admin=str(admin), state=state, hours=hours)


def seed(host, sample):
    if sample=='empty':
        return [],None,[]
    if sample=='registered':
        registered=prepare_peer(host,'existing contributor',dirty=True,branch_name=BRANCH.removeprefix('refs/heads/'))
        return [registered],registered,[]
    if sample=='marked':
        peers=[prepare_peer(host,'f selected',marked=True)]
        return peers, peers[0], []
    peers=[]
    refusals=[]
    def peer(label, reason=None, **options):
        row=prepare_peer(host,label,**options)
        peers.append(row)
        if reason:
            entry={'path':row['path'], 'reason':reason.replace('{path}',row['path'])}
            if options.get('hours',1)<=6:
                entry['branch']=row['branch']
            refusals.append(entry)
        return row
    if sample=='aged':
        peer('a expired', 'expired_maintenance_pending:{path}', hours=8, dirty=True)
    peer('b recent', 'head_recent',dirty=True)
    peer('c marked dirty', 'reuse_requires_clean_tree:{path}', marked=True, dirty=True)
    if sample=='retained':
        return peers,None,refusals
    peer('d detached','detached_head',detached=True)
    peer('e incompatible', 'incompatible_pin:lean-toolchain',hours=5,bad_pin=True)
    selected = peer('f selected',hours=5)
    peer('z eligible after chosen',marked=True)
    return peers,selected,refusals


def assert_retained(host, peer):
    path=Path(peer['path'])
    assert git(path,'rev-parse','HEAD')==peer['head']
    assert git(path,'rev-parse','--symbolic-full-name','HEAD')==peer['branch']
    assert json.loads((Path(peer['admin'])/'agent-state.json').read_bytes())==peer['state']
    if peer['marked']:
        assert git(host,'config','--get','branch.'+peer['branch'].removeprefix('refs/heads/')+'.worktreeStaleHead')==peer['head']
    if peer['dirty']:
        assert (path/'user-local.txt').read_bytes()==b'original untracked bytes\n'
        assert (path/'contributor.txt').read_bytes()==b'original tracked edits\n'
    assert not (path/'tools').exists()


def warning(stderr):
    lines=stderr.decode().splitlines()
    for index,line in enumerate(lines):
        if line.startswith('WARNING donor '):
            block='\n'.join(lines[index:index+4])+'\n'
            assert ' && make lean\n' in block
            return block
    return ''


def product_reference(case):
    # Each real host's installed Make/profile and the deliberately broken restore change
    # its Git tree. Bind both reported OIDs to the independent rev-parse observations.
    receipt=dict(case['receipt'])
    if receipt['status']=='claimed':
        assert receipt['base_revision']==case['base'] and receipt['previous_head']==case['selected']['head']
        receipt.update(base_revision='{resolved base}',previous_head='{previous HEAD}')
    return receipt,case['assets'],case['warning']


def measure(selection, archive, out, modes=MODES, samples=SAMPLES):
    source=Path.cwd().resolve()
    out=out.resolve()
    out.parent.mkdir(exist_ok=True,parents=True)
    logs=out.parent/'peer-logs'
    logs.mkdir(exist_ok=True)
    assert digest(archive.read_bytes())==selection['aggregate']['sha256']
    inputs=archive_sources(archive)
    result={'arch':platform.machine(),'system':platform.system(),'cases':{},'refs':{},'commands':{}}
    def save():
        temp=out.with_suffix('.part')
        temp.write_text(json.dumps(result,indent=2)+'\n')
        temp.replace(out)
    for mode in modes:
        rev=selection[REF.get(mode,mode)]
        result['refs'][mode]=rev
        coverage=(*samples,'empty','registered') if mode=='head' and samples==SAMPLES else samples
        for sample in coverage:
            if mode=='failure' and sample!='aged' or mode=='owner_rollback' and sample!='marked':
                continue
            label=mode+'-'+sample
            print(label,flush=True)
            # One physical root per report preserves paths in the NuGet asset files.
            root=out.parent/'peer-checkout'
            root.mkdir()
            with contextlib.ExitStack() as stack:
                stack.callback(shutil.rmtree,root)
                host=root/'donor'
                host.mkdir()
                names=set(selection['common'])
                if mode not in ('historical','withdrawn'):
                    names.update(n for n in selection['paths'] if n!='Meta/FILEMAP.toml')
                if mode in ('historical','ordinary'):
                    names.add('Meta/tools-release.json')
                fill(source,rev,names,host)
                props=host/'Directory.Build.props'
                good=props.read_bytes()
                if mode=='failure':
                    props.write_text('<Project><bad')
                (host/'contributor.txt').write_text('original host contents\n')
                git(host,'init','-qb','dev')
                git(host,'add','-f','.')
                git(host,'-c','user.name=Fixture','-c','user.email=fixture@example.org','commit','-qm','Public host inputs')
                origin=root/'origin.git'
                git(root,'clone','--quiet','--bare',host,origin)
                git(host,'remote','add','origin',origin)
                git(host,'fetch','-q','origin')
                base=git(host,'rev-parse','origin/dev')
                peers,selected,refusals=seed(host,sample)
                fresh=root/'trureturing-peer-pool'
                target=Path(selected['path']) if selected else fresh
                if mode=='historical':
                    cache=host/'build/tools-releases'
                    cache.mkdir(parents=True)
                    shutil.copyfile(archive,cache/(selection['aggregate']['sha256']+'.tar.gz'))
                binary=root/'bin'
                binary.mkdir()
                (binary/'python3').symlink_to(sys.executable)
                env=dict(os.environ,MISE_CEILING_PATHS=str(root),MISE_TRUSTED_CONFIG_PATHS=str(root),
                         WORKTREE_AGENT_ID=AGENT,PATH=str(binary)+os.pathsep+os.environ['PATH'],
                         DOTNET_NOLOGO='1',DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_CLI_WORKLOAD_UPDATE_NOTIFY_DISABLE='1')
                if mode in ('historical','ordinary') or sample=='registered':
                    config=host/'.config/mise/conf.d'
                    tool='http:trureturing-interface-inventory'
                    tool_env=dict(env,MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml',MISE_CEILING_PATHS=str(config.parent))
                    mise=['mise','-C',str(config)]
                    subprocess.run([*mise,'install',tool],env=tool_env,check=True)
                    verifier=subprocess.check_output([*mise,'which','trureturing-reg-manifest','--tool',tool],env=tool_env,text=True).strip()
                    assert Path(verifier).is_absolute() and Path(verifier).is_file()
                    env['TRURETURING_REG_MANIFEST']=verifier
                if sample=='registered':
                    before_trees=git(host,'worktree','list','--porcelain')
                    before_refs=git(host,'for-each-ref','--format=%(refname) %(objectname)','refs/heads')
                assert 'DEST' not in env
                def invoke(name):
                    start=time.monotonic()
                    op=subprocess.run(ARGS,cwd=host,env=env,capture_output=True,timeout=1200)
                    for stream in ('stdout','stderr'):
                        (logs/(name+'.'+stream)).write_bytes(getattr(op,stream))
                    result['commands'][name]=dict(argv=ARGS,exit=op.returncode,seconds=time.monotonic()-start,
                                                  stdout_sha256=digest(op.stdout),stderr_sha256=digest(op.stderr))
                    save()
                    return op
                def queued():
                    return len(list((host/'.git/worktree-maintenance/requests').glob('*')))
                p=invoke(label)
                if mode in ('withdrawn','rollback'):
                    assert p.returncode==2 and b'Meta/tools-release.json' in p.stderr and queued()==0,(label,p.stderr[-2400:])
                    assert not fresh.exists()
                    for peer in peers:assert_retained(host,peer)
                    result['cases'][label]=dict(exit=2,queued=0,retained=len(peers))
                    save()
                    continue
                if mode=='failure':
                    admin=Path(selected['admin'])
                    pending=admin/'chrono-worktree-allocation-pending'
                    assert p.returncode==2 and b'restore' in p.stderr.lower() and queued()==1,(label,p.stderr[-2400:],queued())
                    assert git(target,'symbolic-ref','HEAD')==BRANCH and pending.is_file() and not fresh.exists()
                    original_state=(admin/'agent-state.json').read_bytes()
                    peers.append(prepare_peer(host,'aa eligible on retry',marked=True))
                    (target/'Directory.Build.props').write_bytes(good)
                    (target/'contributor.txt').write_text('user changes after failure\n')
                    (target/'kept.txt').write_text('retain after failure\n')
                    p=invoke('recovered-'+sample)
                    assert not pending.exists() and (admin/'agent-state.json').read_bytes()==original_state
                    assert (target/'contributor.txt').read_text()=='user changes after failure\n'
                    assert (target/'kept.txt').read_text()=='retain after failure\n'
                if mode=='owner_rollback':
                    # The published #153 presenter requires donor-only validation on this claimed receipt.
                    assert selected and git(target,'symbolic-ref','HEAD')==BRANCH and not fresh.exists()
                    assert queued()==1 and p.returncode==2 and b'missing validation' in p.stderr,(label,p.stderr[-1800:])
                    receipts=[json.loads(line) for line in p.stdout.splitlines() if line.startswith(b'{')]
                    claims=[r for r in receipts if r.get('event')=='worktree_init']
                    assert not claims and warning(p.stderr)==''
                    result['cases'][label]=dict(exit=p.returncode,queued=queued(),receipt=claims,warning=warning(p.stderr))
                    save()
                    continue
                assert p.returncode==0,(label,p.stderr[-3000:])
                parsed=[json.loads(line) for line in p.stdout.splitlines() if line.startswith(b'{')]
                receipt,=[r for r in parsed if r.get('event')=='worktree_init']
                samples_disk=[r for r in parsed if r.get('event')=='worktree_disk']
                assert len(samples_disk)==2
                assert receipt['path']==str(target) and receipt['branch']==BRANCH.removeprefix('refs/heads/')
                assert receipt['maintenance']==dict(status='queued',service_installed=False)
                if sample=='registered':
                    assert receipt==dict(event='worktree_init',status='reused',path=str(target),branch=BRANCH.removeprefix('refs/heads/'),
                                         base_revision=base,removed_worktrees=[],candidate_refusals=[],maintenance=receipt['maintenance']),receipt
                    assert queued()==1 and not fresh.exists() and not (target/'tools').exists() and not (host/'tools').exists()
                    assert git(target,'rev-parse','HEAD')==selected['head'] and git(target,'symbolic-ref','HEAD')==BRANCH
                    assert git(host,'worktree','list','--porcelain')==before_trees
                    assert git(host,'for-each-ref','--format=%(refname) %(objectname)','refs/heads')==before_refs
                    ownership=json.loads((Path(selected['admin'])/'agent-state.json').read_bytes())
                    assert ownership==dict(selected['state'],allocation={'agent':AGENT,'branch':BRANCH})
                    preserved={name:(target/name).read_text() for name in ('contributor.txt','user-local.txt')}
                    assert preserved=={'contributor.txt':'original tracked edits\n','user-local.txt':'original untracked bytes\n'}
                    result['cases'][label]=dict(receipt=receipt,queued=queued(),base=base,ownership=ownership,
                                                retained_path=str(target),previous_head=selected['head'],preserved_edits=preserved,
                                                disk_events=samples_disk)
                    save()
                    continue
                assert receipt['dotnet_restore']=='restored'
                assert queued()==(2 if mode=='failure' else 1) and git(target,'rev-parse','HEAD')==base and git(target,'symbolic-ref','HEAD')==BRANCH
                donor_warning=warning(p.stderr)
                if selected:
                    assert not fresh.exists() and receipt['status']=='claimed' and receipt['base_revision']==base
                    assert receipt['previous_branch']==selected['branch'].removeprefix('refs/heads/') and receipt['previous_head']==selected['head']
                    assert receipt['reuse_reason']==('stale' if selected['marked'] else 'head_older_than_4h')
                    assert receipt['removed_worktrees']==[] and receipt['candidate_refusals']==refusals,(label,receipt,refusals)
                    assert donor_warning==''
                    admin=Path(git(target,'rev-parse','--absolute-git-dir'))
                    assert str(admin)==selected['admin']
                    ownership=json.loads((admin/'agent-state.json').read_bytes())
                    assert ownership==dict(selected['state'],allocation={'agent':AGENT,'branch':BRANCH}),(ownership,selected['state'])
                else:
                    assert receipt['status']=='succeeded' and receipt['base_revision']=='origin/dev' and receipt['donor_behind_base']==0
                    assert receipt['donor_cache_pin']=='absent' and receipt['halfbuilt_recovered'] is False
                    assert donor_warning.startswith('WARNING donor '+str(host)+' has no Lean build cache.')
                    ownership=json.loads((Path(git(target,'rev-parse','--absolute-git-dir'))/'agent-state.json').read_bytes())
                    assert ownership['creator']==AGENT and ownership['allocation']=={'agent':AGENT,'branch':BRANCH}
                retained=[peer for peer in peers if peer!=selected]
                for peer in retained:
                    assert_retained(host,peer)
                assert {name:digest((target/name).read_bytes()) for name in inputs}==inputs
                assets={str(path.relative_to(target)):digest(path.read_bytes()) for path in (target/'tools').rglob('obj/project.assets.json')}
                assert len(assets)==52
                if mode!='historical':
                    assert not (host/'tools').exists() and not (target/'tools/.release-sha256').exists() and not (target/'build/tools-releases').exists()
                case=dict(receipt=receipt, warning=donor_warning, assets=assets, source_inputs=len(inputs),
                          base=base,selected=selected,queued=queued(),ownership=ownership,retained=retained,disk_events=samples_disk)
                if mode!='historical' and sample!='empty':
                    assert product_reference(case)==product_reference(result['cases']['historical-'+sample]),(label,'archive differs')
                result['cases'][label]=case
                save()
    return result


if __name__=='__main__':
    modes=sys.argv[4].split(',') if len(sys.argv)>4 else MODES
    samples=sys.argv[5].split(',') if len(sys.argv)>5 else SAMPLES
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]).resolve(),Path(sys.argv[3]),modes,samples)
