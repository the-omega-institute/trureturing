"""Compare one-shot host worker calls in isolated Git worktrees."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tarfile
import tempfile
import tomllib

def run(args, cwd, env):
    return subprocess.check_output(args,cwd=cwd,env=env,text=True).strip()

def checksum(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def measure(selection, archive, output):
    source = Path.cwd()
    assert checksum(archive) == selection['aggregate']['sha256']
    result = {'platform':platform.system(),'arch':platform.machine(),'cases':{},'refs':{}}
    for mode in ('historical','head','rollback','restored'):
        rev = selection['base' if mode=='historical' else mode]
        result['refs'][mode] = rev
        with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP')) as tmp:
            folder = Path(tmp).resolve()
            root, linked = folder/'main',folder/'contributor'
            root.mkdir()
            env = dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(folder),MISE_CEILING_PATHS=str(folder))
            files = ['Makefile','.gitignore','.chrono-harness/worktree.json','.chrono-harness/worktree-maintenance.json',
                     '.config/mise/conf.d/chrono-worktree.toml','lean-toolchain','lake-manifest.json']
            if mode != 'historical':
                files.append('Meta/worktree-run/mise.toml')
            for name in files:
                p = root/name
                p.parent.mkdir(parents=True,exist_ok=True)
                p.write_bytes(subprocess.check_output(['git','show',rev+':'+name],cwd=source))
            if mode == 'historical':
                with tarfile.open(archive) as package:
                    members=[m for m in package if m.isfile() and (m.name in ('tools/Makefile','tools/scripts/maintenance_log.py') or m.name.startswith('tools/scripts/worktree/'))]
                    package.extractall(root,members=members,filter='data')
            run(['git','init','-qb','dev'],root,env)
            run(['git','add','.'],root,env)
            if mode == 'historical':
                run(['git','add','-f','tools'],root,env)
            run(['git','-c','user.name=Fixture','-c','user.email=fixture@example.com','commit','-qm','Committed contributor sweep inputs'],root,env)
            run(['git','clone','-q','--bare',str(root),str(folder/'remote.git')],root,env)
            run(['git','remote','add','origin',str(folder/'remote.git')],root,env)
            run(['git','worktree','add','-q','--detach',str(linked),'HEAD'],root,env)
            pin_file = '.config/mise/conf.d/chrono-worktree.toml' if mode=='historical' else 'Meta/worktree-run/mise.toml'
            scope=[] if mode=='historical' else ['-C','Meta/worktree-run']
            tool=tomllib.loads((root/pin_file).read_text())['tools']['http:chrono-worktree']
            run(['mise',*scope,'install','http:chrono-worktree'],root,env)
            binary=Path(run(['mise',*scope,'which','chrono-worktree','--tool','http:chrono-worktree'],root,env))
            digest=checksum(binary)
            arch='macos-arm64' if platform.system()=='Darwin' else 'linux-x64'
            assert tool['platforms'][arch]['checksum']=='sha256:'+digest
            row={'binary':digest,'version':tool['version'],'calls':{}}
            result['cases'][mode]=row
            state=root/'.git/worktree-maintenance'
            pending=state/'requests'
            pending.mkdir(parents=True)
            marker=pending/('12'*16)
            marker.touch()
            argv=['make','--no-print-directory']+(['-C','tools'] if mode=='historical' else [])+['worktree-maintenance-run']
            def invoke(name,caller):
                proc=subprocess.run(argv,cwd=caller,env=env,capture_output=True,text=True,timeout=120)
                assert proc.returncode==0,(name,mode,proc.stdout[-800:],proc.stderr[-1200:])
                item=json.loads(proc.stdout)
                assert set(item)=={'status','event','items','requests_consumed','report_path','error'} and item['error'] is None,item
                assert item['event']=='worktree_maintenance' and (root/item['report_path']).is_file(),item
                row['calls'][name]=item
                output.write_text(json.dumps(result,indent=2)+'\n')
                return item
            with (state/'lock').open('a') as lock:
                fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
                busy=invoke('busy',linked)
                assert busy['status']=='busy' and busy['requests_consumed']==0 and marker.is_file()
            swept=invoke('linked',linked)
            assert swept['status']=='succeeded' and swept['requests_consumed']==1 and not marker.exists()
            assert any(x['path']==str(linked) and x['outcome']=='retained' for x in swept['items'])
            empty=invoke('empty',root)
            assert empty['status']=='succeeded' and empty['requests_consumed']==0
            stored=json.loads((state/'status.json').read_bytes())
            assert stored['status']==empty['status'] and stored['requests_consumed']==0
            if mode!='historical':
                assert not (root/'tools').exists() and not (linked/'tools').exists()
    for mode in ('historical','head'):
        rev=result['refs'][mode]
        with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP')) as tmp:
            folder=Path(tmp).resolve()
            root,linked=folder/'main',folder/'linked'
            root.mkdir()
            env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(folder),MISE_CEILING_PATHS=str(folder))
            files=['Makefile','.gitignore','lean-toolchain','lake-manifest.json','.chrono-harness/worktree.json',
                   '.chrono-harness/worktree-maintenance.json','.config/mise/conf.d/chrono-worktree.toml',
                   '.github/scripts/install-tools.py','Meta/tools-release.json','Reg/lakefile.toml','Reg/lake-manifest.json',
                   '.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/distribution.toml','.config/mise/conf.d/chrono-pr.toml']
            for name in files:
                p=root/name
                p.parent.mkdir(parents=True,exist_ok=True)
                p.write_bytes(subprocess.check_output(['git','show',rev+':'+name],cwd=source))
            run(['git','init','-qb','dev'],root,env)
            run(['git','add','.'],root,env)
            run(['git','-c','user.name=Fixture','-c','user.email=fixture@example.com','commit','-qm','Committed historical selector inputs'],root,env)
            run(['git','clone','-q','--bare',str(root),str(folder/'remote.git')],root,env)
            run(['git','remote','add','origin',str(folder/'remote.git')],root,env)
            run(['git','worktree','add','-q','--detach',str(linked),'HEAD'],root,env)
            cache=linked/'build/tools-releases'
            cache.mkdir(parents=True)
            import shutil
            shutil.copyfile(archive,cache/(selection['aggregate']['sha256']+'.tar.gz'))
            argv=['make','--no-print-directory']
            if mode=='historical':
                with tarfile.open(archive) as package:
                    package.extractall(linked,filter='data')
                argv+=['-C','tools']
            argv+=['worktree-maintenance-run','WORKTREE_CLEANUP=legacy']
            state=root/'.git/worktree-maintenance'
            pending=state/'requests'
            pending.mkdir(parents=True)
            (pending/'historical-marker').touch()
            with (state/'lock').open('a') as lock:
                fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
                def legacy():
                    cp=subprocess.run(argv,cwd=linked,env=env,text=True,capture_output=True,timeout=180)
                    assert cp.returncode==0,(mode,cp.stdout[-500:],cp.stderr[-1800:])
                    return json.loads(cp.stdout.strip().splitlines()[-1])
                busy=legacy()
            done=legacy()
            assert busy=={'event':'worktree_maintenance','status':'busy','requests_consumed':0}
            assert done['status']=='succeeded' and done['requests_consumed']==1 and not list(pending.iterdir()),done
            assert done['thresholds']=={'reuse_seconds':14400,'remove_seconds':21600}
            result.setdefault('explicit_legacy',{})[mode]={'busy':busy,'done':done}
            output.write_text(json.dumps(result,indent=2)+'\n')
    rows=result['cases']
    assert rows['head']['binary']==rows['restored']['binary']!=rows['rollback']['binary']
    def semantics(row):
        return {key:(x['status'],x['requests_consumed'],[(Path(i['path']).name,i['outcome'],i['reason']) for i in x['items']]) for key,x in row['calls'].items()}
    assert all(semantics(row)==semantics(rows['historical']) for row in rows.values())
    return result

if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]),Path(sys.argv[3]))
