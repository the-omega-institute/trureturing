from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shlex
import shutil
import subprocess
import sys

host, previous, controls, out = [Path(p).resolve() for p in sys.argv[1:]]
out.mkdir(parents=True, exist_ok=True)
spec=json.loads((controls/'binding.json').read_bytes())
incident=host.parent/'incident'
profile=host/'Meta/judge-surface/mise.toml'
guide=host/'docs/CONTRIBUTING.md'
pin=host/'Meta/tools-release.json'

def sha(p):
    return sha256(p.read_bytes()).hexdigest()

def checked(label, cmd, cwd, env, expected=0):
    stdout=out/(label+'.stdout');stderr=out/(label+'.stderr')
    stdout.parent.mkdir(parents=True,exist_ok=True)
    with stdout.open('wb') as a,stderr.open('wb') as b:
        proc=subprocess.run(cmd,cwd=cwd,env=env,stdout=a,stderr=b,timeout=1600)
    if expected is not None:
        assert proc.returncode==expected,(label,proc.returncode,stderr.read_bytes()[-600:],stdout.read_bytes()[-280:])
    return proc.returncode,stdout.read_bytes(),stderr.read_bytes()

def git(root,*args):
    return subprocess.check_output(['git','-C',root,*args],text=True).strip()

assert git(host,'rev-parse','HEAD')==spec['head'] and git(previous,'rev-parse','HEAD')==spec['base']
assert git(incident,'rev-parse','HEAD')=='9d9e9bbc509d304547e393679c1b03eb19f2ea7f'
assert sha(profile)==spec['profile'] and sha(guide)==spec['guide'] and sha(previous/'docs/CONTRIBUTING.md')==spec['guide_before']
assert json.loads(pin.read_bytes())==spec['original']
command=spec['command']
needle=chr(96)+command+' TREE'+chr(96)
assert needle in guide.read_text()
with TemporaryDirectory(prefix='candidate-operator-') as folder:
    work=Path(folder)
    def environment(stage):
        return os.environ|{'MISE_'+k+'_DIR':str(work/'mise'/stage/k) for k in ('DATA','CACHE','CONFIG','STATE')}|dict(
          MISE_YES='1',MISE_QUIET='1',MISE_TRUSTED_CONFIG_PATHS=str(host)+':'+str(previous),PYTHONDONTWRITEBYTECODE='1')
    begin=environment('setup')
    archive=work/'tools.tar.gz'
    url=f"https://github.com/the-omega-institute/trureturing-tools/releases/download/{spec['original']['version']}/trureturing-tools.tar.gz"
    checked('setup/fetch',['curl','--fail','--silent','--show-error','--location','--retry','2','--output',archive,url],host,begin)
    assert sha(archive)==spec['original']['sha256']
    for checkout in (host,previous):
        checked('setup/install-'+checkout.name,[sys.executable,'-I','-B',checkout/'.github/scripts/install-tools.py','--archive',archive],checkout,begin)
        assert sha(checkout/spec['script'])==spec['old_source']
    checked('setup/build-historical',['make','-C','tools','dotnet'],incident,begin)
    checked('setup/build-current',['make','-C','tools','dotnet'],previous,begin)
    prior=previous/spec['script']
    historical=incident/spec['script']
    original_guide=(previous/'docs/CONTRIBUTING.md').read_bytes()
    selected_guide=guide.read_bytes();selected_profile=profile.read_bytes()
    states={};binaries={};detached={}
    control=incident/'.github/workflows/surface-preflight-control.yml'
    assert not control.exists()
    for stage in ('original','selected','withdrawn','restored','independent'):
        env=environment(stage)
        if stage=='withdrawn':
            guide.write_bytes(original_guide);profile.unlink()
        if stage=='restored':
            guide.write_bytes(selected_guide);profile.write_bytes(selected_profile)
        if stage=='independent':
            pin.rename(work/'aggregate.json');(host/'tools').rename(work/'installed')
            artifacts=host/'build/tools-releases'
            if artifacts.exists():artifacts.rename(work/'archives')
        selected=stage not in ('original','withdrawn')
        if selected:
            assert needle in guide.read_text()
            wrapper=work/(stage+'-guide')
            wrapper.write_text('#!/bin/sh\ncd '+shlex.quote(str(host))+'\nexec '+command+' "$@"\n');wrapper.chmod(0o755)
            which=checked(stage+'/which',['mise','-C',profile.parent,'which','--tool','http:trureturing-judge-surface','trureturing-judge-surface'],host,env,expected=None)
            if which[0]:
                checked(stage+'/install',['mise','-C',profile.parent,'install','http:trureturing-judge-surface'],host,env)
                which=checked(stage+'/which',['mise','-C',profile.parent,'which','--tool','http:trureturing-judge-surface','trureturing-judge-surface'],host,env)
            binaries[stage]=sha(Path(which[1].decode().strip()))
            assert binaries[stage] in spec['release']['binaries'].values()
            command_for=lambda tree:[wrapper,tree]
        else:
            command_for=lambda tree:['bash',historical if tree==incident else prior,tree]
        states[stage]={}
        for case,tree in [('history',incident),('ordinary',previous),('rejected',incident)]:
            if case=='rejected':
                control.write_text("name: revision read\njobs:\n  inspect:\n    steps:\n      - run: git show HEAD~1:README.md\n")
                git(incident,'add','--',str(control.relative_to(incident)))
            try:
                refscript=historical if tree==incident else prior
                want=checked(stage+'/'+case+'-original',['bash',refscript,tree],tree,env,expected=None)
                got=checked(stage+'/'+case,command_for(tree),tree,env,expected=None)
                assert got==want and got[0] in (0,1),(case,got,want)
                states[stage][case]=[got[0],got[1].decode().splitlines()[-1]]
            finally:
                if case=='rejected':
                    git(incident,'rm','--cached','-f','--',str(control.relative_to(incident)));control.unlink()
        if stage=='independent':
            admission=host/'Meta/current-admission'
            checked(stage+'/admission-install',['mise','-C',admission,'install','http:trureturing-admission'],host,env)
            actual=checked(stage+'/admission-path',['mise','-C',admission,'which','--tool','http:trureturing-admission','trureturing-admission'],host,env)
            engine=Path(actual[1].decode().strip()).resolve().parent/'managed/StrataLint.Engine.dll'
            got=checked(stage+'/detached',[wrapper,host,'--engine',engine],host,env,expected=None)
            assert got[0] in (0,1) and b'REAL_SURFACE_RESULT' in got[1] and not got[2]
            assert not (host/'tools').exists() and not pin.exists()
            cli=host/'tools/StrataLint.Cli/bin/Release';cli.mkdir(parents=True)
            (cli/'net10.0').symlink_to(engine.parent,target_is_directory=True)
            try:
                want=checked(stage+'/detached-original',['bash',prior,host],host,env,expected=None)
                assert got==want,(got,want)
            finally:
                shutil.rmtree(host/'tools')
            detached=dict(exit=got[0],summary=got[1].decode().splitlines()[-1],engine=sha(engine))
        (out/stage/'comparison.stdout').write_text('PASS candidate surface preflight\n')
    (work/'aggregate.json').rename(pin)
    assert all(v==states['original'] for v in states.values()) and len(set(binaries.values()))==1
    assert all(not git(tree,'status','--porcelain') for tree in (host,previous,incident))
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states,binary=binaries['selected'],detached=detached),indent=2)+'\n')
