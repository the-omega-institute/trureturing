"""Run admission-only public Make cases on the actual checkout and its clone-local queue."""
import contextlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

REMINDER='; need at least 5% available space; run make -C tools clean-all FORCE=1 or explicitly pass ALLOW_LOW_DISK=1'
REJECT={
    'missing-kind':(['KIND=','NAME='],64,'WORKTREE_INIT_MISSING_KIND'),
    'missing-name':(['KIND=governance','NAME=','BASE='],65,'WORKTREE_INIT_MISSING_NAME'),
    'missing-base':(['KIND=governance','NAME=fixture','BASE=','ALLOW_LOW_DISK=bad'],67,'WORKTREE_INIT_MISSING_BASE'),
    'invalid-override':(['KIND=governance','NAME=fixture','BASE=HEAD','ALLOW_LOW_DISK=bad'],64,'WORKTREE_INIT_INVALID_ALLOW_LOW_DISK'),
}

def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()

@contextlib.contextmanager
def restricted_volume():
    with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as temp:
        folder=Path(temp).resolve()
        point=folder/'disk';point.mkdir()
        mac=platform.system()=='Darwin'
        if mac:
            image=folder/'admission.dmg'
            subprocess.run(['hdiutil','create','-quiet','-size','48m','-fs','HFS+','-volname','AdmissionTest',image],check=True)
            subprocess.run(['hdiutil','attach','-quiet','-nobrowse','-mountpoint',point,image],check=True)
        else:
            subprocess.run(['sudo','mount','-t','tmpfs','-o','size=48m','tmpfs',point],check=True)
        try:
            if not mac: subprocess.run(['sudo','chown',str(os.getuid()),point],check=True)
            assert os.path.ismount(point)
            capacity,_,free=shutil.disk_usage(point)
            assert capacity<80*1024*1024
            fill=free-(capacity*3//100)
            with (point/'reserve').open('wb') as f:
                block=bytes(1024*1024)
                for _ in range(fill//len(block)):f.write(block)
                f.write(block[:fill%len(block)]);f.flush();os.fsync(f.fileno())
            assert shutil.disk_usage(point).free*100<capacity*5
            yield point
        finally:
            subprocess.run(['hdiutil','detach',point] if mac else ['sudo','umount',point],check=True)

def cases(invoke,out,volume,prefix,retired,probe_backend=True):
    root=Path.cwd().resolve()
    head=git('rev-parse','HEAD')
    before=git('worktree','list','--porcelain')
    refs=git('for-each-ref','--format=%(refname) %(objectname)','refs/heads/')
    gitdir=Path(git('rev-parse','--absolute-git-dir'))
    requests=gitdir/'worktree-maintenance/requests'
    def queued():return set(p.name for p in requests.glob('*'))
    first=queued()
    dest=volume/'absent parent'/'fresh path'
    args=['make','--no-print-directory','worktree','WORKTREE_ALLOCATOR=legacy']
    observed={}
    def check(label,more,code,marker):
        full=prefix+'-'+label
        result=invoke(full,args+more)
        assert result['exit']==2 and not result.get('timed_out'),result
        text=(out/(full+'.log')).read_text()
        assert marker in text,(label,text[-2200:])
        if code is not None:assert 'Error '+str(code) in text,(label,text[-200:])
        assert not dest.exists() and git('worktree','list','--porcelain')==before
        assert git('for-each-ref','--format=%(refname) %(objectname)','refs/heads/')==refs
        return text
    for label,(more,code,marker) in REJECT.items():
        text=check(label,[*more,'DEST='+str(dest)],code,marker)
        assert [l for l in text.splitlines() if l.startswith('WORKTREE_INIT_')]==[marker]
        assert queued()==first
        observed[label]={'code':code,'diagnostic':marker,'queued':0}
    text=check('low',['KIND=governance','NAME=fixture','BASE=HEAD','DEST='+str(dest)],73,'WORKTREE_LOW_DISK ')
    line,=[l for l in text.splitlines() if l.startswith('WORKTREE_LOW_DISK ')]
    raw=line.removeprefix('WORKTREE_LOW_DISK ')
    report,end=json.JSONDecoder().raw_decode(raw)
    assert raw[end:]==REMINDER and set(report)=={'path','measured_path','available_percent','total_bytes','available_bytes','overridden'}
    assert report['path']==str(dest) and report['measured_path']==str(volume) and not report['overridden']
    assert report['total_bytes']==shutil.disk_usage(volume).total and 0<=report['available_percent']<5
    assert report['available_bytes']*100<report['total_bytes']*5
    assert abs(report['available_percent']-100.0*report['available_bytes']/report['total_bytes'])<1e-12
    new=queued()-first
    assert len(new)==1 and queued()==first|new and len(next(iter(new)))==32
    observed['low']={'code':73,'report':report,'remedy':raw[end:],'queued':1}
    if retired and probe_backend:
        for label,extra in [('override',['ALLOW_LOW_DISK=1','DEST='+str(dest)]),('existing',['DEST='+str(volume)]),('implicit',[]),('ample',['DEST='+str(root.parent/'fresh-backend-probe')])]:
            text=check(label,['KIND=governance','NAME=fixture','BASE=HEAD',*extra],None,'Meta/tools-release.json')
            assert 'WORKTREE_LOW_DISK ' not in text and queued()==first|new
            observed[label]={'archived_backend':'missing aggregate','queued':0}
    if retired:
        assert not any((root/name).exists() for name in ('tools','Meta/tools-release.json','build/tools-releases'))
    assert git('rev-parse','HEAD')==head
    return observed

def exercise(invoke,out):
    assert os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted'
    with restricted_volume() as volume:
        return {'head':git('rev-parse','HEAD'),'verified_outcomes':['missing-kind','missing-name','missing-base','invalid-override','low'],
                'backend':'archived','results':cases(invoke,out,volume,'admission',True,probe_backend=False)}

import hashlib
import sys
import tomllib


def measure(selection,archive,path):
    with archive.open('rb') as stream:
        assert hashlib.file_digest(stream,'sha256').hexdigest()==selection['aggregate']['sha256']
    source=Path.cwd()
    out=path.parent/'admission-logs'
    out.mkdir(exist_ok=True)
    rows={'system':platform.system(),'arch':platform.machine(),'cases':{},'refs':{},'installs':{}}
    def save():
        path.write_text(json.dumps(rows,indent=2)+'\n')
    def invoke(label,command):
        with (out/(label+'.log')).open('wb') as log:
            proc=subprocess.run(command,stdout=log,stderr=subprocess.STDOUT,timeout=360)
        return {'exit':proc.returncode,'timed_out':False}
    def fill(root,ref,files):
        for name in files:
            dest=root/name;dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_bytes(subprocess.check_output(['git','show',ref+':'+name],cwd=source))
    binary=(rows['system'],rows['arch']) in {('Darwin','arm64'),('Linux','x86_64')}
    profile=Path('Meta/worktree-allocator/admission')
    portable=profile/'source'
    common=['Makefile','.gitignore','.chrono-harness/worktree.json','Meta/worktree-allocator/mise.toml','.github/scripts/install-tools.py',
            '.config/mise/conf.d/reg-workspace.toml','.config/mise/conf.d/distribution.toml','.config/mise/conf.d/chrono-pr.toml',
            'Reg/lakefile.toml','Reg/lake-manifest.json','lean-toolchain','lake-manifest.json']
    with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as temp, restricted_volume() as volume:
        host=Path(temp).resolve()/'host';host.mkdir()
        os.environ.update(MISE_CEILING_PATHS=str(host.parent),MISE_TRUSTED_CONFIG_PATHS=str(host))
        os.chdir(host)
        fill(host,selection['base'],common+['Meta/tools-release.json'])
        git('init','-qb','dev');git('add','.');git('-c','user.name=Fixture','-c','user.email=test@example.com','commit','-qm','Original allocation host')
        cache=host/'build/tools-releases';cache.mkdir(parents=True)
        shutil.copyfile(archive,cache/(selection['aggregate']['sha256']+'.tar.gz'))
        for mode in ('historical','head','rollback','restored'):
            rev=selection['base' if mode=='historical' else mode];rows['refs'][mode]=rev
            if mode!='historical':
                fill(host,rev,common+[str(profile/'mise.toml'),str(portable/'mise.toml')])
                tool='http:chrono-worktree' if binary else 'cargo:chrono-harness/chrono-harness-worktree'
                location=profile if binary else portable
                prefix=['mise','-C',str(location)]
                subprocess.run([*prefix,'install',tool],check=True)
                exe=Path(subprocess.check_output([*prefix,'which','chrono-worktree','--tool',tool],text=True).strip())
                binding=tomllib.loads((location/'mise.toml').read_text())['tools'][tool]
                with exe.open('rb') as stream:sha=hashlib.file_digest(stream,'sha256').hexdigest()
                selected={'sha256':sha,'version':binding['version'],'tool':tool}
                if binary:
                    expected=binding['platforms']['macos-arm64' if rows['system']=='Darwin' else 'linux-x64']['checksum'];assert expected=='sha256:'+sha
                else:
                    packages=tomllib.loads((exe.parent.parent/'.crates.toml').read_text())['v1']
                    package,=[k for k,v in packages.items() if k.startswith('chrono-worktree ') and 'chrono-worktree' in v]
                    assert '#'+binding['version'][4:]+')' in package
                    selected['package']=package
                rows['installs'][mode]=selected
            if mode=='rollback':
                queue=Path('.git/worktree-maintenance/requests')
                before=set(queue.iterdir())
                cmd=['make','--no-print-directory','worktree','WORKTREE_ALLOCATOR=legacy','KIND=','NAME=','BASE=HEAD']
                r=invoke('rollback',cmd);log=(out/'rollback.log').read_text()
                assert r['exit']==2 and 'WORKTREE_INIT_MISSING_KIND' not in log and 'Meta/tools-release.json' not in log and set(queue.iterdir())==before,log
                rows['cases'][mode]={'exit':r['exit'],'stderr':log}
            else:
                rows['cases'][mode]=cases(invoke,out,volume,mode,mode!='historical')
            save()
            if mode=='historical':
                shutil.rmtree(host/'tools');shutil.rmtree(cache);(host/'Meta/tools-release.json').unlink()
                result=invoke('removed',['make','--no-print-directory','worktree','WORKTREE_ALLOCATOR=legacy','KIND=','NAME='])
                log=(out/'removed.log').read_text();assert result['exit']==2 and 'Meta/tools-release.json' in log and 'WORKTREE_INIT_MISSING_KIND' not in log
                rows['removed_original']=result;save()
        assert rows['installs']['head']==rows['installs']['restored'] and rows['installs']['head']['sha256']!=rows['installs']['rollback']['sha256']
        assert set(rows['cases']['historical'])==set(REJECT)|{'low'}
        for mode in ('head','restored'):
            for label in REJECT:assert rows['cases'][mode][label]==rows['cases']['historical'][label]
            for key in ('code','remedy','queued'):assert rows['cases'][mode]['low'][key]==rows['cases']['historical']['low'][key]
        save()
        os.chdir(source)

if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]),Path(sys.argv[3]))
