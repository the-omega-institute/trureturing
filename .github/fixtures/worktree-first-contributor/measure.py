"""Run actual public allocations against the historical, selected and rolled-back providers."""
import hashlib,json,os,platform,shutil,subprocess,sys,tarfile,tempfile,time
from pathlib import Path

COMMON=['Makefile','.gitignore','.chrono-harness/worktree.json','Meta/worktree-allocator/mise.toml','Meta/worktree-notify/mise.toml','Meta/worktree-pending/mise.toml','Meta/worktree-pending/legacy/mise.toml','Meta/worktree-pending/legacy/source/mise.toml','.github/scripts/install-tools.py','.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/distribution.toml','.config/mise/conf.d/chrono-pr.toml','.config/mise/conf.d/reg-interface.toml','Directory.Build.props','Directory.Packages.props','Reg/lakefile.toml','Reg/lake-manifest.json','lean-toolchain','lake-manifest.json','global.json']
for role in ('admission','resume'):
    COMMON.extend(f'Meta/worktree-allocator/{role}/{p}mise.toml' for p in ('','source/'))
# This baseline has the original registered and materialized providers under the dispatcher.
COMMON.extend(['Meta/worktree-allocator/contributors.json','Meta/local-gate/mise.toml','Meta/worktree-allocator/materialized/owner/mise.toml'])
for role in ('dispatch','materialized'):
    COMMON.extend('Meta/worktree-allocator/'+role+'/'+part+'mise.toml' for part in ('','source/'))

def measure(sel,archive,out):
    source=Path.cwd().resolve();out=out.resolve()
    logs=out.parent/'fresh-logs';logs.mkdir(exist_ok=True)
    rows={'arch':platform.machine(),'system':platform.system(),'refs':{},'cases':{},'commands':{}}
    def publish():out.write_text(json.dumps(rows,indent=2)+'\n')
    def git(cwd,*args):return subprocess.check_output(['git',*map(str,args)],cwd=cwd,text=True).strip()
    def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
    assert digest(archive)==sel['aggregate']['sha256']
    with tarfile.open(archive) as package:
        sln = "tools/StrataLint.sln"
        graph = {sln, "tools/tests/Directory.Build.props"}
        for line in package.extractfile(sln).read().decode("utf-8-sig").splitlines():
            if line.startswith("Project(") and '.csproj"' in line:
                project = Path("tools") / line.split('", "')[1].replace(chr(92), "/")
                graph.update([str(project), str(project.parent / "packages.lock.json")])
        assert len(graph) == 106, len(graph)
        original = {name: hashlib.sha256(package.extractfile(name).read()).hexdigest() for name in graph}
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP',str(logs))) as temp:
        folder=Path(temp).resolve();host=folder/'donor';target=folder/"trureturing-fresh-worktree";origin=folder/'remote.git';bin=folder/'bin';bin.mkdir()
        (bin/'python3').symlink_to(sys.executable)
        env=dict(os.environ,MISE_CEILING_PATHS=str(folder),MISE_TRUSTED_CONFIG_PATHS=str(folder),WORKTREE_AGENT_ID='codex:fresh-worktree',PATH=str(bin)+os.pathsep+os.environ['PATH'],DOTNET_NOLOGO='1',DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_CLI_WORKLOAD_UPDATE_NOTIFY_DISABLE='1')
        args=['make','--no-print-directory','worktree','WORKTREE_ALLOCATOR=legacy','KIND=governance','NAME=fresh-worktree','BASE=origin/dev','ALLOW_LOW_DISK=1']
        def invoke(label,it=args):
            assert 'DEST' not in env and not any(v.startswith('DEST=') for v in it)
            started=time.monotonic()
            p=subprocess.run(it,cwd=host,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=1200)
            (logs/(label+'.stdout')).write_bytes(p.stdout);(logs/(label+'.stderr')).write_bytes(p.stderr)
            rows['commands'][label]=dict(argv=it,exit=p.returncode,seconds=time.monotonic()-started,
                                         stdout_sha256=hashlib.sha256(p.stdout).hexdigest(),stderr_sha256=hashlib.sha256(p.stderr).hexdigest())
            publish()
            return p
        def count():return len(list((host/'.git/worktree-maintenance/requests').glob('*')))
        def fill(name,rev):
            dest=host/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(subprocess.check_output(['git','-C',source,'show',rev+':'+name]))
        def clean():
            for p in [host,target,origin]:
                if p.exists():shutil.rmtree(p)
        for mode in ['historical','withdrawn','head','rollback','restored','ordinary','failure']:
            clean();host.mkdir()
            key={'ordinary':'head','failure':'head','historical':'base','withdrawn':'base'}.get(mode,mode);rev=sel[key]
            rows['refs'][mode]=rev
            paths=list(dict.fromkeys(sel['common']+([] if mode in ('historical','withdrawn') else [p for p in sel['paths'] if p!='Meta/FILEMAP.toml'])))
            if mode in ('historical','ordinary'):paths.append('Meta/tools-release.json')
            for name in paths:fill(name,rev)
            props=host/'Directory.Build.props';good=props.read_bytes()
            if mode=='failure':props.write_text('<Project><bad')
            (host/'contributor.txt').write_text('initial user text\n')
            git(host,'init','-qb','dev');git(host,'add','.')
            git(host,'-c','user.name=Fixture','-c','user.email=fixture@example.org','commit','-qm','Exact physical host')
            git(folder,'clone','--bare','--quiet',host,origin);git(host,'remote','add','origin',origin);git(host,'fetch','-q','origin')
            if mode=='historical':
                cache=host/'build/tools-releases';cache.mkdir(parents=True)
                shutil.copyfile(archive,cache/(sel['aggregate']['sha256']+'.tar.gz'))
            p=invoke(mode)
            if mode in ('withdrawn','rollback'):
                assert p.returncode==2 and count()==0 and not target.exists(),(mode,p.returncode,p.stderr[-1600:],count())
                assert b'Meta/tools-release.json' in p.stderr
                rows['cases'][mode]={'exit':2,'queued':0};publish();continue
            if mode=='failure':
                assert p.returncode==2 and count()==1 and target.is_dir() and b'restore' in p.stderr
                admin=Path(git(target,'rev-parse','--absolute-git-dir'));record=(admin/'agent-state.json').read_bytes()
                assert (admin/'chrono-worktree-allocation-pending').is_file()
                (target/'contributor.txt').write_text('user changes\n');(target/'kept.txt').write_text('retained\n');(target/'Directory.Build.props').write_bytes(good)
                peer=folder/'peer registered after failed restore'
                git(host,'worktree','add','-q','-b','new-peer',peer,'HEAD')
                (peer/'peer-note').write_bytes(b'keep peer edits')
                p=invoke('recovered')
                assert (peer/'peer-note').read_bytes()==b'keep peer edits' and git(peer,'symbolic-ref','HEAD')=='refs/heads/new-peer'
                git(host,'worktree','remove','--force',peer)
                assert p.returncode==0, p.stderr[-2500:]
                assert (target/'contributor.txt').read_text()=='user changes\n' and (target/'kept.txt').read_text()=='retained\n'
                assert (admin/'agent-state.json').read_bytes()==record and not (admin/'chrono-worktree-allocation-pending').exists()
            assert p.returncode==0,(mode,p.stderr[-3000:])
            events=[json.loads(line) for line in p.stdout.splitlines() if line.startswith(b'{')]
            receipt,=[r for r in events if r.get('event')=='worktree_init']
            assert receipt['status']=='succeeded' and receipt['path']==str(target) and receipt['base_revision']=='origin/dev' and receipt['dotnet_restore']=='restored' and receipt['donor_cache_pin']=='absent'
            assert receipt['donor_behind_base']==0 and not receipt['halfbuilt_recovered'] and receipt['maintenance']=={'status':'queued','service_installed':False}
            assert ('WARNING donor '+str(host)+' has no Lean build cache.').encode() in p.stderr and b'from refs/remotes/origin/dev.' in p.stderr
            assert git(target,'rev-parse','HEAD')==git(host,'rev-parse','origin/dev') and git(target,'symbolic-ref','HEAD')=='refs/heads/lane/governance/fresh-worktree'
            assert count()==(2 if mode=='failure' else 1)
            assets={str(p.relative_to(target)):digest(p) for p in (target/'tools').rglob('obj/project.assets.json')}
            assert len(assets)==52 and {name:digest(target/name) for name in original}==original
            if mode!='historical':
                assert not (host/'tools').exists() and not (target/'tools/.release-sha256').exists() and not (target/'build/tools-releases').exists()
                reference=rows['cases']['historical']
                assert receipt==reference['receipt'] and assets==reference['assets'],(mode,'reference restoration output differs')
            rows['cases'][mode]={'receipt':receipt,'assets':assets,'source_inputs':len(original),'queued':count(),'disk_events':sum(e.get('event')=='worktree_disk' for e in events)}
            assert rows['cases'][mode]['disk_events']==2
            publish()
    return rows
if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]).resolve(),Path(sys.argv[3]))
