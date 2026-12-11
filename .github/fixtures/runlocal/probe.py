"""Replay the documented command and the host-selected original on disposable paths."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tarfile
import tempfile
import time

host=Path(sys.argv[1]).resolve()
binding=json.loads(Path(sys.argv[2]).read_bytes())
out=Path(os.environ['RUNNER_TEMP'])/'runlocal-result'
out.mkdir(exist_ok=True)
runner=os.environ['RUNLOCAL_RUNNER']
native=runner in ('macos-15','ubuntu-24.04') or (runner=='ubuntu-24.04-arm' and binding['native_arm'])
suffix='' if native else '/source'
profile=host/('Meta/worktree-runlocal'+suffix+'/mise.toml')
guide=(host/'docs/CONTRIBUTING.md').read_text()
line,=[s for s in guide.splitlines() if s.startswith('mise -C Meta/worktree-runlocal'+suffix+' exec ') and ' clean-manifest ' in s]
assert subprocess.check_output(['git','-C',host,'rev-parse','HEAD'],text=True).strip()==binding['candidate']
asset_dir=Path(os.environ['RUNNER_TEMP'])/'runlocal-original';asset_dir.mkdir()
lock=json.loads((host/'Meta/tools-release.json').read_bytes())
subprocess.run(['gh','release','download',lock['version'],'-R','the-omega-institute/trureturing-tools','--pattern','trureturing-tools.tar.gz','--dir',asset_dir],check=True)
archive=asset_dir/'trureturing-tools.tar.gz'
assert hashlib.file_digest(archive.open('rb'),'sha256').hexdigest()==lock['sha256']
script=asset_dir/'tools/scripts/agent/clean-runlocal.sh'
with tarfile.open(archive) as t:
    entries=[m for m in t if m.isfile() and (m.name.startswith('tools/scripts/worktree/') or m.name=='tools/scripts/agent/clean-runlocal.sh' or m.name.endswith('/maintenance_log.py'))]
    t.extractall(asset_dir,members=entries,filter='data')
def git(*args):
    return subprocess.check_output(['git','-C',host,*args],text=True)
records={}
current=profile.read_bytes()
assert hashlib.sha256(current).hexdigest()==binding['profiles'][profile.relative_to(host).as_posix()]
with tempfile.TemporaryDirectory(prefix='runlocal-adoption-',dir='/tmp') as temporary:
    scratch=Path(temporary).resolve()
    manifest=scratch/'manifest.json'
    env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host/'Meta'),repo=str(host),scratch_root=str(scratch),manifest=str(manifest))
    def invoke(mode,case,apply=False):
        extra=['--delete'] if apply else []
        args=['bash',script,'--source',host,'--root',scratch,'--manifest',manifest,*extra] if mode=='historical' else ['bash','-c',line+' "$@"','clean-manifest',*extra]
        result=subprocess.run(args,cwd=host,env=env,capture_output=True,text=True)
        (out/(mode+'-'+case+'.log')).write_text(result.stdout+'\n'+result.stderr)
        return result
    try:
        for mode in ('historical','selected','rollback','restored'):
            profile.write_bytes(binding['rollback'][suffix].encode() if mode=='rollback' else current)
            base=scratch/'payload';base.mkdir()
            old=base/'aged';old.write_text('old');old_time=time.time()-7200;os.utime(old,(old_time,old_time))
            recent=base/'recent';recent.write_text('new')
            link=base/'link';link.symlink_to(old)
            tree=base/'worktrees'/'lane';tree.parent.mkdir()
            git('worktree','add','--detach','--no-checkout',str(tree),'HEAD')
            paths=[str(scratch),str(host),str(link),str(recent),str(tree.parent),str(old),str(tree)]
            manifest.write_text(json.dumps({'paths':paths}))
            if mode=='rollback':
                result=invoke(mode,'apply',True)
                assert result.returncode and old.is_file() and tree.is_dir(),result
                assert 'worktree '+str(tree) in git('worktree','list','--porcelain').splitlines()
                records[mode]=dict(exit=result.returncode,preserved=True)
                git('worktree','remove','--force',str(tree))
                old.unlink()
            else:
                cases={}
                for case in ('preview','apply','repeat'):
                    result=invoke(mode,case,case!='preview')
                    assert result.returncode==0,(mode,case,result)
                    record=json.loads(result.stdout)
                    assert [e['path'] for e in record['entries']]==paths
                    assert [e['reason'] for e in record['entries'][:4]]==['is_root','outside_root','symlink','too_recent']
                    assert record['entries'][4]['reason']=='nested_worktree' if case!='repeat' else record['entries'][4]['reason']=='too_recent'
                    assert record['would_remove']==(paths[-2:] if case=='preview' else [])
                    assert record['removed']==(paths[-2:] if case=='apply' else [])
                    assert ('worktree '+str(tree) in git('worktree','list','--porcelain').splitlines())==(case=='preview')
                    assert old.exists()==(case=='preview') and recent.is_file() and link.is_symlink()
                    cases[case]=record
                records[mode]=cases
                if mode!='historical': assert cases==records['historical']
            link.unlink();recent.unlink();tree.parent.rmdir();base.rmdir()
    finally:
        profile.write_bytes(current)
(out/'result.json').write_text(json.dumps(dict(candidate=binding['candidate'],runner=runner,source=binding['source'],states=records),indent=2)+'\n')
