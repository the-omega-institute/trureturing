"""Compare a root Make status command with the established host JSON and exit behavior."""
import hashlib,json,os,platform,subprocess,tempfile,tomllib
from pathlib import Path
def measure(source,refs,expected,output):
    report={'refs':refs,'os':platform.system(),'arch':platform.machine(),'modes':{}}
    for mode,rev in refs.items():
        with tempfile.TemporaryDirectory(dir=os.environ['STATUS_SANDBOX']) as folder:
            root=Path(folder)/'main';root.mkdir();linked=Path(folder)/'contributor'
            env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':folder,'MISE_CEILING_PATHS':folder}
            for name in ['Makefile','.gitignore','.chrono-harness/worktree.json','Meta/worktree-status/mise.toml']:
                dest=root/name;dest.parent.mkdir(exist_ok=True,parents=True)
                dest.write_bytes(subprocess.check_output(['git','show',rev+':'+name],cwd=source))
            def git(*args):
                return subprocess.check_output(['git',*args],cwd=root)
            git('init','-qb','dev');git('add','.');git('-c','user.email=fixture@example.com','-c','user.name=Fixture','commit','-qm','Frozen status caller and component')
            git('worktree','add','-q','--detach',str(linked),'HEAD')
            state=root/'.git/worktree-maintenance';install=['mise','-C','Meta/worktree-status']
            subprocess.run([*install,'install','http:chrono-worktree'],cwd=root,env=env,check=True,capture_output=True)
            binary=Path(subprocess.check_output([*install,'which','chrono-worktree','--tool','http:chrono-worktree'],cwd=root,env=env,text=True).strip())
            pin=tomllib.loads((root/'Meta/worktree-status/mise.toml').read_text())['tools']['http:chrono-worktree']
            target='macos-arm64' if platform.system()=='Darwin' else 'linux-x64'
            with binary.open('rb') as stream: digest=hashlib.file_digest(stream,'sha256').hexdigest()
            assert pin['platforms'][target]['checksum']=='sha256:'+digest
            row={'version':pin['version'],'sha256':digest,'calls':{}}
            report['modes'][mode]=row
            def call(case,cwd):
                proc=subprocess.run(['make','--no-print-directory','worktree-maintenance-status'],cwd=cwd,env=env,timeout=60,capture_output=True,text=True)
                ref=expected['cases'][case]
                assert proc.returncode==ref['exit'],(case,proc.stderr)
                if proc.returncode:
                    assert not proc.stdout and 'Error 1' in proc.stderr
                    error=json.loads(next(text for text in proc.stderr.splitlines() if text.startswith('{')))
                    assert error['status']==ref['receipt']['status'] and error['reason']
                    receipt=error
                else:
                    receipt=json.loads(proc.stdout)
                    assert receipt==ref['receipt'],(receipt,ref)
                row['calls'][case]={'exit':proc.returncode,'receipt':receipt}
                output.write_text(json.dumps(report,indent=2)+'\n')
            call('fresh',linked)
            ref=expected['cases']['main-records']['receipt']
            (state/'requests').mkdir(parents=True,exist_ok=True)
            for name in ('ordinary','old-marker','01'*16):(state/'requests'/name).touch()
            (state/'service.json').write_text(json.dumps(ref['service']))
            (state/'status.json').write_text(json.dumps(ref['last_run']))
            call('main-records',root);call('linked-records',linked)
            (state/'service.json').write_bytes(b'[');call('invalid-service',linked)
            (state/'service.json').unlink();(state/'status.json').write_bytes(b'{');call('invalid-last-run',root)
            assert len(list((state/'requests').iterdir()))==3 and not (root/'tools').exists() and not (linked/'tools').exists()
    assert report['modes']['candidate']['sha256']==report['modes']['restored']['sha256']!=report['modes']['rollback']['sha256']
if __name__=='__main__':
    measure(Path(os.environ['STATUS_SOURCE']),json.loads(os.environ['STATUS_REFS']),json.loads(Path(os.environ['STATUS_EXPECTATIONS']).read_bytes()),Path(os.environ['STATUS_OUT']))
