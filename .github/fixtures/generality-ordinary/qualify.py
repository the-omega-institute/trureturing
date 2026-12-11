from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shlex
import shutil
import subprocess
import sys

host,previous,fixtures,out=[Path(x).resolve() for x in sys.argv[1:]]
out.mkdir(exist_ok=True,parents=True)
spec=json.loads((fixtures/'binding.json').read_bytes())
guide=Path('skills/codex-formalize/SKILL.md');profile=Path('Meta/generality/mise.toml');pin=Path('Meta/tools-release.json')
def sha(path):return sha256(path.read_bytes()).hexdigest()
def git(root,*options):return subprocess.check_output(['git','-C',root,*options],text=True).strip()
def run(stage,name,cmd,cwd,env):
    target=out/stage;target.mkdir(exist_ok=True)
    log=target/(name+'.stdout');err=target/(name+'.stderr')
    with log.open('wb') as stdout,err.open('wb') as stderr:
        result=subprocess.run(cmd,cwd=cwd,env=env,stdout=stdout,stderr=stderr,timeout=2000)
    assert result.returncode==0,(stage,name,err.read_bytes()[-2200:])
    return log.read_text()
def settings(stage):
    return os.environ|dict(MISE_YES='1',MISE_QUIET='1',MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),PYTHONDONTWRITEBYTECODE='1')|{'MISE_'+s+'_DIR':str(scratch/'mise'/stage/s) for s in ('DATA','CONFIG','STATE','CACHE')}
assert git(host,'rev-parse','HEAD')==spec['head'] and git(previous,'rev-parse','HEAD')==spec['base']
assert json.loads((host/pin).read_bytes())==spec['original'] and sha(host/guide)==spec['guide']
with TemporaryDirectory(prefix='formalization source ') as temporary:
    scratch=Path(temporary);archive=scratch/'original.tar.gz'
    url=f"https://github.com/the-omega-institute/trureturing-tools/releases/download/{spec['original']['version']}/trureturing-tools.tar.gz"
    subprocess.run(['curl','--fail','--silent','--show-error','--location','--retry','2','--output',archive,url],check=True)
    assert sha(archive)==spec['original']['sha256']
    for folder in (previous,host):
        assert not (folder/'tools').exists()
        run('original',folder.name+'-install',[sys.executable,'-I','-B',folder/'.github/scripts/install-tools.py','--archive',archive],folder,settings('setup'))
        assert sha(folder/spec['script'])==spec['old_source']
    old=previous/spec['script']
    command=spec['command']
    assert ('`'+command+' REPO LEAN_FILE`') in (host/guide).read_text()
    active=host/profile;raw=active.read_bytes();assert sha(active)==spec['profile']
    new_guide=(host/guide).read_bytes();old_guide=(previous/guide).read_bytes()
    assert sha(previous/guide)==spec['guide_before']
    states={};binaries={}
    for stage in ('original','selected','withdrawn','restored','independent'):
        env=settings(stage)
        if stage=='withdrawn':
            active.unlink();(host/guide).write_bytes(old_guide)
        if stage=='restored':
            active.write_bytes(raw);(host/guide).write_bytes(new_guide)
        if stage=='independent':
            (host/pin).unlink()
            for path in (host/'tools',host/'build/tools-releases'):
                if path.exists():path.rename(scratch/('retired-'+path.name))
            assert not (host/'tools').exists()
        if stage in ('original','withdrawn'):
            executable=(previous if stage=='original' else host)/spec['script']
        else:
            assert ('`'+command+' REPO LEAN_FILE`') in (host/guide).read_text()
            wrapper=scratch/(stage+'-from-guide')
            wrapper.write_text('#!/bin/sh\ncd '+shlex.quote(str(host))+'\nexec '+command+' "$@"\n')
            wrapper.chmod(0o755);executable=wrapper
        incidents=host.parent/'reported';fix=host.parent/'corrected'
        result=run(stage,'comparison',[sys.executable,'-B',fixtures/'compare.py',executable,old,incidents,fix],host,env)
        assert 'PASS archived 14-edge report, clean G, non-G' in result
        paths = {'reported': (incidents,'D5/S3/ContinuousObservables/FreePermutationObserverDistance.lean'),
                 'clean': (fix,'D5/S0/Rewriting/GuardedBoxPaths.lean'), 'instance': (fix,'D5/S1/Digit/Raw.lean')}
        states[stage]={}
        scratchfile=Path('/tmp/sl010.out')
        fd=os.open(scratchfile,os.O_WRONLY|os.O_CREAT|os.O_EXCL,0o600)
        inode=os.fstat(fd).st_ino;os.close(fd)
        try:
            for name,(repo,entry) in paths.items():
                assert (repo/entry).is_file()
                proc=subprocess.run([executable,repo,entry],cwd=host,env=env,capture_output=True)
                assert proc.returncode==0 and not proc.stderr
                states[stage][name]=[proc.returncode,proc.stdout.decode(),proc.stderr.decode()]
        finally:
            if scratchfile.lstat().st_ino==inode:
                scratchfile.unlink()
        if stage in ('selected','restored','independent'):
            binary=Path(run(stage,'which',['mise','-C',str(active.parent),'which','--tool','http:trureturing-generality','trureturing-generality'],host,env).strip())
            binaries[stage]=sha(binary);assert binaries[stage] in spec['release']['binaries'].values()
    assert all(v==states['original'] for v in states.values()) and len(set(binaries.values()))==1
    assert git(host,'diff','--name-only')==str(pin)
    (host/pin).write_bytes((previous/pin).read_bytes())
    assert not git(host,'status','--porcelain') and not git(previous,'status','--porcelain')
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states,binary=binaries['selected']),indent=2)+'\n')
