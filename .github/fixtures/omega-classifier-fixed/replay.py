"""Run the existing Omega classifier entry points with the released pins on both platforms."""
from contextlib import ExitStack
from pathlib import Path
import fcntl, json, os, shutil, subprocess, sys, tempfile

local=len(sys.argv)==2
if local:
    if sys.platform=='darwin':
        os.environ['PATH']='/opt/homebrew/bin:'+os.environ['PATH']
        if sys.version_info < (3,11):
            os.execv(shutil.which('python3'),['python3',*sys.argv])
    directory=Path(__file__).resolve().parent
    root=directory.parents[1]
    stage=directory/('host-'+sys.argv[1])
    subprocess.run(['node',root/'wait-dir-file.cjs',stage/'candidate.json'],check=True)
    candidate=json.loads((stage/'candidate.json').read_bytes())
    refs={name:candidate[name] for name in ('base','head','rollback')}
    host=root/'clean-admission-2d62e49d/host'
    out=stage/'mac'
else:
    host=Path.cwd()
    refs={key:os.environ['ADMISSION_'+key.upper()] for key in ('base','head','rollback')}
    out=Path(os.environ['ADMISSION_RESULTS'])
out.mkdir(parents=True,exist_ok=True)
env=os.environ|{'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),'MISE_ACTIVATE_AGGRESSIVE':'1'}
for var in ('CI_CHANGED_PATHS_FILE','CI_EXPECTED_BASE','OMEGA_SCOPE_FILE'):
    env.pop(var,None)
def git(*args):return subprocess.check_output(['git',*args],cwd=host,text=True).strip()
assert git('diff','--name-only',refs['head'],refs['rollback'])=='Meta/ci-path-selection/mise.toml'
manifest=out/'changed.paths'
rows=[]
cases=[('empty',b'','skip'),('docs',b'README.md\0','skip'),('D5',b'D5/Example.lean\0','headers'),
       ('Reg',b'Reg/Example.lean\0','headers'),('mixed',b'Reg/Example.lean\0lean-toolchain\0','run'),('bad',b'truncated',None)]
def check(stage,mode,case,entry,expected,output='',diagnostic=b''):
    result=subprocess.run([sys.executable,'-B','.github/scripts/omega-consumer.py','--'+entry,'--changed',manifest],cwd=host,env=env,capture_output=True)
    prefix=out/f'{mode}-{stage}-{entry}-{case}'
    prefix.with_suffix('.stdout').write_bytes(result.stdout)
    prefix.with_suffix('.stderr').write_bytes(result.stderr)
    value=result.stdout.decode().strip()
    assert result.returncode==expected and value==output and diagnostic in result.stderr,(prefix,result.returncode,value,result.stderr[-1500:])
    rows.append(dict(stage=stage,mode=mode,path_case=case,entry=entry,exit=result.returncode,stdout=value,diagnostic=diagnostic.decode()))
def park(stack,path,save):
    if path.exists():path.rename(save)
    def restore():
        if path.exists():path.rename(save.with_name(save.name+'.created'))
        if save.exists():save.rename(path)
    stack.callback(restore)
with ExitStack() as cleanup, tempfile.TemporaryDirectory(dir=out.parent) as scratch:
    temp=Path(scratch)
    if local:
        lock=cleanup.enter_context((host.parent/'probe.lock').open('a'))
        fcntl.flock(lock,fcntl.LOCK_EX)
    initial=git('rev-parse','HEAD')
    assert not git('status','--porcelain')
    with ExitStack() as restore:
        restore.callback(git,'switch','--quiet','--detach',initial)
        for name in ['tools','build/tools-releases']:park(restore,host/name,temp/Path(name).name)
        for mode in ['unbundled','installed']:
            for stage,key in [('original','base'),('candidate','head'),('rollback','rollback')]:
                git('switch','--quiet','--detach',refs[key])
                with ExitStack() as checkout:
                    if mode=='unbundled':
                        pin='Meta/tools-release.json';(host/pin).unlink();checkout.callback(git,'restore','--',pin)
                    elif stage=='original':
                        setup=subprocess.run(['make','install-tools'],cwd=host,env=env,capture_output=True)
                        (out/'install.stderr').write_bytes(setup.stderr);setup.check_returncode()
                    for label,data,route in cases:
                        if stage=='rollback' and label not in ('docs','D5'):continue
                        manifest.write_bytes(data)
                        if stage=='rollback':
                            check(stage,mode,label,'activation',1,diagnostic=b'CI_DETECT_ERROR')
                        elif route is None:
                            check(stage,mode,label,'activation',1,diagnostic=b'unterminated changed path list')
                        else:check(stage,mode,label,'activation',0,route)
                        if label in ('docs','mixed'):
                            if stage=='rollback':check(stage,mode,label,'host-impact',1,diagnostic=b'CI_DETECT_ERROR')
                            elif stage=='original' and mode=='unbundled':check(stage,mode,label,'host-impact',1,diagnostic=b"No module named 'ci_contract'")
                            else:check(stage,mode,label,'host-impact',2,diagnostic=b'--host-impact requires a host-source hit')
                    if mode=='unbundled':assert not any((host/p).exists() for p in ['tools','build/tools-releases','Meta/tools-release.json'])
assert len(rows)==38
target=out/'results.json';part=target.with_suffix('.part')
part.write_text(json.dumps(dict(rows=rows,refs=refs),indent=2)+'\n')
part.replace(target)
