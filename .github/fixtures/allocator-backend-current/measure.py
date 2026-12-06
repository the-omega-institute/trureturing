"""Compare public Make allocation entries on isolated real Git registrations."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import tarfile

FILES=['Makefile','.gitignore','.chrono-harness/worktree.json','Meta/worktree-allocator/mise.toml','Meta/worktree-notify/mise.toml',
       'Meta/worktree-pending/mise.toml','Meta/worktree-pending/legacy/mise.toml','Meta/worktree-pending/legacy/source/mise.toml',
       '.github/scripts/install-tools.py','.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/distribution.toml',
       '.config/mise/conf.d/chrono-pr.toml','.config/mise/conf.d/reg-interface.toml','Directory.Build.props','Directory.Packages.props','Reg/lakefile.toml','Reg/lake-manifest.json','lean-toolchain','lake-manifest.json','global.json']

def measure(source,base,archive,output,modes):
    def blob(name):
        return subprocess.check_output(['git','-C',source,'show',base+':'+name])
    pin=json.loads(blob('Meta/tools-release.json'))
    with archive.open('rb') as stream:assert hashlib.file_digest(stream,'sha256').hexdigest()==pin['sha256']
    data={'base':base,'pin':pin,'modes':{}}
    output.parent.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=os.environ.get('RUNNER_TEMP',str(output.parent))) as temp:
        scratch=Path(temp).resolve();origin=scratch/'origin.git';host=scratch/'main';target=scratch/"linked 'space"
        bin_dir=scratch/'bin';bin_dir.mkdir();(bin_dir/'python3').symlink_to(sys.executable)
        env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(scratch),MISE_CEILING_PATHS=str(scratch),PATH=str(bin_dir)+':'+os.environ['PATH'],WORKTREE_AGENT_ID='codex:allocation-fixture',DOTNET_NOLOGO='1',DOTNET_CLI_TELEMETRY_OPTOUT='1',DOTNET_CLI_WORKLOAD_UPDATE_NOTIFY_DISABLE='1')
        for mode in modes:
            lane=data['modes'][mode]={}
            host.mkdir()
            def git(*args,cwd=host):
                return subprocess.check_output(['git',*map(str,args)],cwd=cwd,env=env,text=True).strip()
            def save():output.write_text(json.dumps(data,indent=2)+'\n')
            paths=FILES+([] if mode=='retired-native' else ['Meta/tools-release.json'])
            for name in ['Meta/worktree-allocator/admission/mise.toml','Meta/worktree-allocator/admission/source/mise.toml']:
                if subprocess.run(['git','-C',source,'cat-file','-e',base+':'+name],capture_output=True).returncode==0:
                    paths.append(name)
            for name in paths:
                path=host/name;path.parent.mkdir(exist_ok=True,parents=True);path.write_bytes(blob(name))
            (host/'owner-source.txt').write_text('original bytes\n')
            git('init','-qb','dev');git('add','.')
            git('-c','user.name=Fixture','-c','user.email=fixture@example.com','commit','-qm','Real host setup')
            git('clone','--bare','-q',host,origin,cwd=scratch);git('remote','add','origin',origin)
            if mode!='retired-native':
                cache=host/'build/tools-releases';cache.mkdir(parents=True);shutil.copyfile(archive,cache/(pin['sha256']+'.tar.gz'))
            args=['make','--no-print-directory','worktree','KIND=governance','NAME=allocator-case','BASE=HEAD','DEST='+str(target),'ALLOW_LOW_DISK=1']
            if mode=='archive':args+=['WORKTREE_ALLOCATOR=legacy']
            for case in ('create','dirty-resume','stale-resume'):
                if case!='create':
                    if not target.is_dir():break
                    (target/'owner-source.txt').write_text('uncommitted contributor material\n')
                    if case=='stale-resume':git('config','branch.lane/governance/allocator-case.worktreeStaleHead',git('rev-parse','HEAD',cwd=target))
                out=output.parent/(mode+'-'+case+'.stdout');err=output.parent/(mode+'-'+case+'.stderr')
                with out.open('wb') as stdout,err.open('wb') as stderr:
                    proc=subprocess.run(args,cwd=host,env=env,stdout=stdout,stderr=stderr,timeout=1200)
                raw=out.read_text(errors='replace')
                results=[]
                for line in raw.splitlines():
                    try: obj=json.loads(line)
                    except ValueError:continue
                    if isinstance(obj,dict) and (obj.get('event')=='worktree_init' or 'error' in obj):results.append(obj)
                item={'exit':proc.returncode,'out':results,'stderr_end':err.read_text(errors='replace')[-4500:],'stdout_end':raw[-2300:],
                      'registered':git('worktree','list','--porcelain'),'refs':git('for-each-ref','--format=%(refname) %(objectname)','refs/heads/'),
                      'queued':len(list((host/'.git/worktree-maintenance/requests').glob('*')))}
                lane[case]=item
                if target.is_dir() and (target/'.git').is_file():
                    admin=Path(git('rev-parse','--absolute-git-dir',cwd=target))
                    record=admin/'agent-state.json'
                    item['registration']=json.loads(record.read_bytes()) if record.exists() else None
                    item['checkout']={'head':git('rev-parse','HEAD',cwd=target),'dirty':git('status','--porcelain',cwd=target),'marker':subprocess.run(['git','config','--get','branch.lane/governance/allocator-case.worktreeStaleHead'],cwd=host,text=True,capture_output=True).stdout.strip(),'preserved':(target/'owner-source.txt').read_text() if (target/'owner-source.txt').is_file() else None,
                        'tools':(target/'tools').is_dir(),'dotnet_assets':len(list((target/'tools').glob('**/obj/project.assets.json'))) if (target/'tools').is_dir() else 0}
                save();print(mode,case,proc.returncode,str(results)[-300:],flush=True)
                if proc.returncode:break
            shutil.rmtree(host);shutil.rmtree(origin)
            if target.exists():shutil.rmtree(target)
    return data

if __name__=='__main__':
    measure(Path(sys.argv[1]).resolve(),sys.argv[2],Path(sys.argv[3]).resolve(),Path(sys.argv[4]).resolve(),sys.argv[5:])
