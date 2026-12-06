"""Install real release binaries in isolated Git clones with hosted manager fixtures."""
import hashlib,json,os,platform,plistlib,shutil,subprocess,sys,tarfile,tempfile,tomllib
from pathlib import Path

def checksum(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def measure(selection,archive,out):
    assert os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted' and checksum(archive)==selection['aggregate']['sha256']
    source=Path.cwd()
    mac=platform.system()=='Darwin'
    rows={'platform':platform.system(),'arch':platform.machine(),'refs':{},'cases':{}}
    with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as scratch:
        scratch=Path(scratch).resolve()
        for mode in ('historical','head','rollback','restored','explicit_legacy'):
            rev=selection[{'historical':'base','explicit_legacy':'head'}.get(mode,mode)]
            tmp=scratch/mode
            main,linked,other,bin_dir=tuple(tmp/name for name in ('primary % with space','linked','other','bin'))
            main.mkdir(parents=True)
            bin_dir.mkdir()
            manager='launchctl' if mac else 'systemctl'
            stub=bin_dir/manager
            stub.write_text("""#!/usr/bin/env python3
import json,pathlib,sys
loc=pathlib.Path(__file__).resolve().parent
with (loc/'calls').open('a') as f:
 f.write(json.dumps(sys.argv[1:])+'\\n')
if (loc/'refuse').exists():
 print('fixture manager refused',file=sys.stderr)
 sys.exit(1)
""");stub.chmod(0o755)
            env=dict(os.environ,PATH=str(bin_dir)+os.pathsep+os.environ['PATH'],MISE_CEILING_PATHS=str(tmp),MISE_TRUSTED_CONFIG_PATHS=str(tmp))
            def run(args,cwd):
                return subprocess.check_output(args,cwd=cwd,env=env,text=True).strip()
            paths=['Makefile','.gitignore','.chrono-harness/worktree.json','.chrono-harness/worktree-maintenance.json','.config/mise/conf.d/chrono-worktree.toml','.config/mise/conf.d/distribution.toml']
            if mode!='historical':
                paths+=['Meta/worktree-install/mise.toml']
            if mode=='explicit_legacy':
                paths+=['Meta/tools-release.json','.github/scripts/install-tools.py','.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/chrono-pr.toml','Reg/lakefile.toml','Reg/lake-manifest.json','lean-toolchain','lake-manifest.json']
            for path in paths:
                dest=main/path;dest.parent.mkdir(exist_ok=True,parents=True)
                dest.write_bytes(subprocess.check_output(['git','show',rev+':'+path],cwd=source))
            run(['git','init','-qb','dev'],main)
            run(['git','add','.'],main)
            run(['git','-c','user.name=Fixture','-c','user.email=fixture@example.com','commit','-qm','Host worker declaration'],main)
            run(['git','worktree','add','-q','--detach',str(linked),'HEAD'],main)
            run(['git','clone','-q',str(main),str(other)],main)
            state=main/'.git/worktree-maintenance'
            label='org.trureturing.worktree-maintenance.'+hashlib.sha256(os.fsencode(state)).hexdigest()[:16]
            unit_dir=Path.home()/('Library/LaunchAgents' if mac else '.config/systemd/user')
            units=[unit_dir/(label+'.'+ext) for ext in (['plist'] if mac else ['service','path','timer'])]
            assert all(not f.exists() and not f.is_symlink() for f in units)
            argv=['make','--no-print-directory']
            if mode=='historical':
                with tarfile.open(archive) as packed:packed.extractall(linked,filter='data')
                argv+=['-C','tools']
            if mode=='explicit_legacy':
                cache=linked/'build/tools-releases'
                cache.mkdir(parents=True);shutil.copyfile(archive,cache/(selection['aggregate']['sha256']+'.tar.gz'))
            argv+=['worktree-maintenance-install']
            if mode=='explicit_legacy':argv+=['WORKTREE_CLEANUP=legacy']
            if mode in ('head','rollback','restored'):
                profile=['mise','-C','Meta/worktree-install']
                run([*profile,'install','http:chrono-worktree','http:chrono-distribution'],linked)
                binding=tomllib.loads((linked/'Meta/worktree-install/mise.toml').read_text())['tools']['http:chrono-worktree']
                installer=Path(run([*profile,'which','chrono-worktree','--tool','http:chrono-worktree'],linked))
                assert binding['platforms']['macos-arm64' if mac else 'linux-x64']['checksum']=='sha256:'+checksum(installer)
            if mode=='historical':
                run(['mise','install','http:chrono-worktree'],main)
            def invoke(key,rc):
                cp=subprocess.run(argv,cwd=linked,capture_output=True,text=True,env=env,timeout=210)
                assert cp.returncode==rc,(mode,key,cp.stdout[-1200:],cp.stderr[-2400:])
                if rc:return rc
                return json.loads(cp.stdout.splitlines()[-1])
            try:
                if mode=='explicit_legacy':
                    row=invoke(mode,0)
                    assert row['provider']=='legacy' and row['notification']=={'status':'queued','service_installed':True}
                    rows['explicit_legacy']={'provider':row['provider'],'queued':True}
                    continue
                rows['refs'][mode]=rev
                item={}
                rows['cases'][mode]=item
                if mode=='rollback':
                    item['exit']=invoke('old-release',2)
                    assert not (state/'service.json').exists() and not (bin_dir/'calls').exists()
                    continue
                if mode in ('head','restored'):
                    (bin_dir/'refuse').touch()
                    item['refused_exit']=invoke('refused',2)
                    assert not (state/'service.json').exists() and not any(f.exists() for f in units)
                    (bin_dir/'refuse').unlink()
                item['install']=invoke('first',0)
                item['refresh']=invoke('refresh',0)
                reg=json.loads((state/'service.json').read_bytes())
                assert reg['files']==list(map(str,units)) and reg['manager']==('launchd' if mac else 'systemd')
                assert reg['target']==(f'gui/{os.getuid()}/{label}' if mac else label)
                item['provider']=reg['provider']
                item['queue_after_refresh']=len(list((state/'requests').iterdir()))
                item['separate_queue']=len(list((other/'.git/worktree-maintenance/requests').glob('*')))
                pin=tomllib.loads((main/'.config/mise/conf.d/chrono-worktree.toml').read_text())['tools']['http:chrono-worktree']
                expected=pin['platforms']['macos-arm64' if mac else 'linux-x64']['checksum'].removeprefix('sha256:')
                executable=state/'runtime'/('chrono-worktree-'+expected)
                item['runtime_sha256']=checksum(executable)
                assert expected==item['runtime_sha256']
                assert run([executable,'--version'],main).startswith('chrono-worktree ')
                if mac:
                    plist=plistlib.loads(units[0].read_bytes())
                    assert plist['ProgramArguments']==[str(executable),'host-maintenance','--host-root',str(main)]
                    assert plist['WatchPaths']==[str(state/'requests')] and plist['StartInterval']==900 and plist['RunAtLoad']
                else:
                    svc,path,timer=[f.read_text() for f in units]
                    escaped=str(executable).replace('%','%%')
                    assert escaped in svc and 'host-maintenance' in svc and str(state/'requests').replace('%','%%') in path
                    assert 'OnUnitActiveSec=900' in timer
                assert item['queue_after_refresh']==2 and item['separate_queue']==0
                if mode!='historical':assert not (linked/'tools').exists() and not (main/'tools').exists()
            finally:
                for unit in units:unit.unlink(missing_ok=True)
                out.write_text(json.dumps(rows,indent=2)+'\n')
    return rows

if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]),Path(sys.argv[3]))
