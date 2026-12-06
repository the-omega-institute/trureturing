"""Compare contributor allocation at an explicitly named Git checkout."""
from contextlib import ExitStack
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
import time

here=Path(__file__).resolve().parent
common_file=here/'peer_host.py'
pool=runpy.run_path(str(common_file if common_file.is_file() else here.parent/'allocator-peer-pool/trial.py'))
COMMON=pool['COMMON']
git,prepare,keep,sha,warning=(pool[k] for k in ('git','prepare_peer','assert_retained','digest','warning'))
AGENT,BRANCH=pool['AGENT'],pool['BRANCH']
MODES=('historical','withdrawn','head','rollback','owner_rollback','restored','ordinary','failure')
REF={'historical':'base','withdrawn':'base','failure':'head','ordinary':'head'}
# Retain independently pinned negative controls and exercise each old and new entry at least once.
CASES={'historical':('stale','aged','dirty','recent','occupied-branch'),
       'withdrawn':('stale',),'head':('stale','aged','dirty','recent','occupied-branch','empty','registered'),
       'rollback':('stale',),'owner_rollback':('stale',),'restored':('stale','aged'),'ordinary':('stale','dirty','recent','occupied-branch'),
       'failure':('stale',)}


def assert_snapshot(host,snapshot):
    assert git(host,'worktree','list','--porcelain')==snapshot[0]
    assert git(host,'for-each-ref','--format=%(refname) %(objectname)','refs/heads')==snapshot[1]


def refusal_evidence(stdout,stderr,host,target,reason):
    errors=[line for line in stderr.decode().splitlines() if line.startswith('WORKTREE_FAILED ')]
    assert errors==['WORKTREE_FAILED '+reason],(errors,reason)
    advisories=[json.loads(line.removeprefix('WORKTREE_AGENT_PENDING ')) for line in stderr.decode().splitlines()
                if line.startswith('WORKTREE_AGENT_PENDING ')]
    expected={'event':'worktree_agent_pending','agent':AGENT,'identity_reason':None,'complete':True,'pending':0,'unknown':[]}
    assert advisories==[expected],advisories
    disks=[v for line in stdout.splitlines() if line.startswith(b'{') and (v:=json.loads(line)).get('event')=='worktree_disk']
    assert [d['path'] for d in disks]==[str(host),str(target)],disks
    for d in disks:
        assert d['measured_path']==d['path'] and 0<=d['available_bytes']<=d['total_bytes'] and 0<=d['available_percent']<=100
    return dict(failure_line=errors[0],pending=advisories[0],disk_events=disks)


def install_verifier(host,env):
    config=host/'.config/mise/conf.d'
    tool='http:trureturing-interface-inventory'
    scoped=dict(env,MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml',MISE_CEILING_PATHS=str(config.parent))
    cmd=['mise','-C',config]
    subprocess.run([*cmd,'install',tool],env=scoped,check=True)
    binary=Path(subprocess.check_output([*cmd,'which','trureturing-reg-manifest','--tool',tool],env=scoped,text=True).strip())
    assert binary.is_absolute() and binary.is_file()
    return str(binary)


def measure(selection,archive,out,modes=MODES,sample_filter=None):
    source=Path.cwd().resolve()
    out=out.resolve()
    logs=out.parent/'named-logs'
    logs.mkdir(parents=True,exist_ok=True)
    assert sha(archive.read_bytes())==selection['aggregate']['sha256']
    inputs=pool['archive_sources'](archive)
    report=dict(arch=platform.machine(),system=platform.system(),cases={},commands={},refs={})
    def save():
        part=out.with_suffix('.part')
        part.write_text(json.dumps(report,indent=2)+'\n')
        part.replace(out)
    for mode in modes:
        rev=selection[REF.get(mode,mode)]
        report['refs'][mode]=rev
        for sample in CASES[mode]:
            if sample_filter and sample not in sample_filter:continue
            label=mode+'-'+sample
            print(label,flush=True)
            folder=out.parent/'named-checkout'
            folder.mkdir()
            with ExitStack() as stack:
                stack.callback(shutil.rmtree,folder)
                host=folder/'donor'
                host.mkdir()
                paths=set(selection['common'])
                if mode not in ('historical','withdrawn'):
                    paths.update(path for path in selection['paths'] if path!='Meta/FILEMAP.toml')
                aggregate=mode in ('historical','ordinary')
                if aggregate:paths.add('Meta/tools-release.json')
                pool['fill'](source,rev,paths,host)
                props=host/'Directory.Build.props'
                good=props.read_bytes()
                if mode=='failure':props.write_text('<Project><bad')
                (host/'contributor.txt').write_text('host contributor text\n')
                git(host,'init','-qb','dev')
                git(host,'add','-f','.')
                git(host,'-c','user.name=Fixture','-c','user.email=fixture@example.org','commit','-qm','Actual selected host profiles')
                git(folder,'clone','-q','--bare',host,folder/'remote.git')
                git(host,'remote','add','origin',folder/'remote.git')
                git(host,'fetch','-q','origin')
                base=git(host,'rev-parse','origin/dev')
                # An exact request never borrows this other eligible physical checkout.
                other=prepare(host,'a eligible',marked=True,branch_name=BRANCH.removeprefix('refs/heads/') if sample=='occupied-branch' else None)
                target=folder/"f contributor's checkout"
                prior=None if sample=='empty' else prepare(host,target.name,marked=sample in ('stale','dirty','occupied-branch'),
                            hours=5 if sample=='aged' else 1,dirty=sample in ('dirty','registered'),
                            branch_name=BRANCH.removeprefix('refs/heads/') if sample=='registered' else None)
                if prior:
                    # The quoted checkout path is independent of its valid agent identifier.
                    prior['state']['creator']='codex:named-original'
                    prior['state']['allocation']['agent']='codex:named-original'
                    (Path(prior['admin'])/'agent-state.json').write_text(json.dumps(prior['state']))
                snapshot=git(host,'worktree','list','--porcelain'),git(host,'for-each-ref','--format=%(refname) %(objectname)','refs/heads')
                if aggregate:
                    cache=host/'build/tools-releases'
                    cache.mkdir(parents=True)
                    shutil.copyfile(archive,cache/(selection['aggregate']['sha256']+'.tar.gz'))
                bin_dir=folder/'bin'
                bin_dir.mkdir()
                (bin_dir/'python3').symlink_to(sys.executable)
                env=dict(os.environ,MISE_CEILING_PATHS=str(folder),MISE_TRUSTED_CONFIG_PATHS=str(folder),WORKTREE_AGENT_ID=AGENT,
                         PATH=str(bin_dir)+os.pathsep+os.environ['PATH'],DOTNET_NOLOGO='1',DOTNET_CLI_TELEMETRY_OPTOUT='1',
                         DOTNET_CLI_WORKLOAD_UPDATE_NOTIFY_DISABLE='1')
                if aggregate or sample=='registered':env['TRURETURING_REG_MANIFEST']=install_verifier(host,env)
                argv=[*pool['ARGS'],'DEST='+str(target)]
                def call(name):
                    start=time.monotonic()
                    op=subprocess.run(argv,cwd=host,env=env,capture_output=True,timeout=1200)
                    for stream in ('stdout','stderr'):
                        (logs/(name+'.'+stream)).write_bytes(getattr(op,stream))
                    report['commands'][name]=dict(argv=argv,exit=op.returncode,stdout_sha256=sha(op.stdout),stderr_sha256=sha(op.stderr),seconds=time.monotonic()-start)
                    save()
                    return op
                def count():return len(list((host/'.git/worktree-maintenance/requests').glob('*')))
                p=call(label)
                expected_reason={'dirty':'reuse_requires_clean_tree:'+str(target),'recent':'head_recent',
                                 'occupied-branch':'allocation_failed:'+str(target)+':branch_already_exists:'+BRANCH.removeprefix('refs/heads/')}.get(sample)
                if mode in ('withdrawn','rollback') or expected_reason is not None:
                    assert p.returncode==2,(label,p.returncode,p.stderr[-1600:])
                    error=(p.stderr+p.stdout).decode()
                    details={}
                    if mode in ('withdrawn','rollback'):
                        assert 'Meta/tools-release.json' in error and count()==0,(label,error[-1500:],count())
                        reason='aggregate_unavailable'
                    else:
                        fields=refusal_evidence(p.stdout,p.stderr,host,target,expected_reason)
                        details.update(fields)
                        reason=expected_reason
                        assert count()==1,(label,count())
                    assert_snapshot(host,snapshot)
                    keep(host,other)
                    keep(host,prior)
                    report['cases'][label]=dict(exit=2,reason=reason,queued=count(),retained=prior,other=other,base=base,**details)
                    save()
                    continue
                if mode=='failure':
                    admin=Path(prior['admin'])
                    marker=admin/'chrono-worktree-allocation-pending'
                    assert p.returncode==2 and count()==1 and marker.is_file() and b'restore' in p.stderr.lower()
                    assert git(target,'symbolic-ref','HEAD')==BRANCH
                    state_before=(admin/'agent-state.json').read_bytes()
                    (target/'Directory.Build.props').write_bytes(good)
                    (target/'contributor.txt').write_text('tracked user retry changes\n')
                    (target/'user-local.txt').write_text('untracked user retry bytes\n')
                    late=prepare(host,'aa eligible after interruption',marked=True)
                    p=call('recovered-'+sample)
                    assert not marker.exists() and (admin/'agent-state.json').read_bytes()==state_before
                    assert (target/'contributor.txt').read_bytes()==b'tracked user retry changes\n'
                    assert (target/'user-local.txt').read_bytes()==b'untracked user retry bytes\n'
                    keep(host,late)
                events=[json.loads(line) for line in p.stdout.splitlines() if line.startswith(b'{')]
                receipts=[e for e in events if e.get('event')=='worktree_init']
                if mode=='owner_rollback':
                    assert p.returncode==2 and b'missing validation' in p.stderr and not receipts and count()==1
                    assert git(target,'symbolic-ref','HEAD')==BRANCH
                    keep(host,other)
                    report['cases'][label]=dict(exit=2,reason='missing validation',queued=1)
                    save()
                    continue
                assert p.returncode==0,(label,p.stderr[-2400:])
                receipt,=receipts
                disk=[e for e in events if e.get('event')=='worktree_disk']
                ownership=json.loads((Path(git(target,'rev-parse','--absolute-git-dir'))/'agent-state.json').read_bytes())
                n=count()
                assert n==(2 if mode=='failure' else 1)
                assert receipt['path']==str(target) and receipt['branch']==BRANCH.removeprefix('refs/heads/')
                assert receipt['maintenance']=={'status':'queued','service_installed':False}
                assert git(target,'symbolic-ref','HEAD')==BRANCH and len(disk)==2
                keep(host,other)
                case=dict(receipt=receipt,base=base,selected=prior,retained_path=str(target),ownership=ownership,
                          previous_head=prior['head'] if prior else None,other=other,queued=n,disk_events=disk,warning=warning(p.stderr))
                if sample=='registered':
                    assert receipt['status']=='reused' and receipt['base_revision']==base and not (target/'tools').exists()
                    assert_snapshot(host,snapshot)
                    edits={name:(target/name).read_text() for name in ('contributor.txt','user-local.txt')}
                    assert edits=={'contributor.txt':'original tracked edits\n','user-local.txt':'original untracked bytes\n'}
                    case['preserved_edits']=edits
                else:
                    assert git(target,'rev-parse','HEAD')==base and receipt['dotnet_restore']=='restored'
                    if sample=='empty':
                        assert receipt['status']=='succeeded' and receipt['base_revision']=='origin/dev' and case['warning']
                    else:
                        assert receipt['status']=='claimed' and receipt['previous_head']==prior['head'] and receipt['base_revision']==base
                        assert receipt['previous_branch']==prior['branch'].removeprefix('refs/heads/') and receipt['candidate_refusals']==[] and receipt['removed_worktrees']==[]
                        assert receipt['reuse_reason']==('head_older_than_4h' if sample=='aged' else 'stale') and not case['warning']
                    assert {name:sha((target/name).read_bytes()) for name in inputs}==inputs
                    assets={str(path.relative_to(target)):sha(path.read_bytes()) for path in (target/'tools').rglob('obj/project.assets.json')}
                    assert len(assets)==52
                    case.update(assets=assets,source_inputs=len(inputs))
                    if mode!='historical':
                        assert not (target/'tools/.release-sha256').exists() and not (host/'tools').exists()
                        reference=report['cases'].get('historical-'+sample)
                        if reference is not None:
                            assert pool['product_reference'](case)==pool['product_reference'](reference)
                if prior:assert ownership==dict(prior['state'],allocation={'agent':AGENT,'branch':BRANCH})
                else:assert ownership['creator']==AGENT and ownership['allocation']=={'agent':AGENT,'branch':BRANCH}
                report['cases'][label]=case
                save()
    return report


if __name__=='__main__':
    selected=sys.argv[4].split(',') if len(sys.argv)>4 else MODES
    samples=set(sys.argv[5].split(',')) if len(sys.argv)>5 else None
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]).resolve(),Path(sys.argv[3]),selected,samples)
