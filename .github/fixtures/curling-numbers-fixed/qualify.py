"""Follow the actual Library reference and reproduce its original finite report in six installation states."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import urlparse
import base64
import json
import os
import re
import shlex
import shutil
import subprocess
import sys

host, previous, fixtures, out = [Path(x).resolve() for x in sys.argv[1:]]
out.mkdir(exist_ok=True,parents=True)
spec = json.loads((fixtures/'binding.json').read_bytes())
expected = (fixtures/'expected.txt').read_bytes()
guide = Path('Library/Words/chaffin2013curling.md')
profile = Path('Meta/curling-numbers/mise.toml')
pin = Path('Meta/tools-release.json')
program = 'trureturing-curling-numbers'

def sha(data):
    return sha256(data).hexdigest()

def source_from_note(folder):
    script=spec['script']
    assert 'chaffin2013curling' in (folder/guide).read_text()
    contents=(folder/script).read_bytes()
    assert sha(contents)==spec['old_source']
    return contents

def run(stage, name, argv, folder, env):
    target=out/stage;target.mkdir(exist_ok=True)
    output=target/name;error=target/(name+'.stderr')
    with output.open('wb') as stdout,error.open('wb') as stderr:
        res=subprocess.run(argv,cwd=folder,env=env,stdout=stdout,stderr=stderr,timeout=400)
    assert res.returncode==0,(stage,name,error.read_bytes()[-1000:])
    return output.read_bytes()

with TemporaryDirectory(prefix='curling-replay-') as directory:
    scratch=Path(directory)
    archive=scratch/'original.tar.gz'
    api='repos/the-omega-institute/trureturing-tools/releases/assets/'+str(spec['asset'])
    with archive.open('wb') as stream:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',api],stdout=stream,check=True)
    assert sha(archive.read_bytes())==spec['original']['sha256']
    for folder in (host,previous):
        assert not (folder/'tools').exists()
        run('setup',folder.name+'-install',[sys.executable,'-I','-B',folder/'.github/scripts/install-tools.py','--archive',archive],folder,os.environ)
        assert sha((folder/spec['script']).read_bytes())==spec['old_source']
    assert subprocess.check_output(['git','-C',host,'rev-parse','HEAD'],text=True).strip()==spec['head']
    actual=(host/guide).read_bytes();original=(previous/guide).read_bytes();binding=(host/profile).read_bytes()
    assert sha(actual)==spec['guide'] and sha(original)==spec['guide_before'] and sha(binding)==spec['profile']
    states={};binaries={}
    for stage in ('original','archived','selected','withdrawn','restored','independent'):
        root=previous if stage=='original' else host
        if stage=='withdrawn':
            (host/profile).unlink();(host/guide).write_bytes(original)
        if stage=='restored':
            (host/profile).write_bytes(binding);(host/guide).write_bytes(actual)
        if stage=='independent':
            (host/pin).unlink()
            for item in ('tools','build/tools-releases'):
                src=host/item
                if src.exists():src.rename(scratch/('removed-'+src.name))
            assert not (host/'tools').exists() and not (host/pin).exists()
        fresh=scratch/stage;fresh.mkdir()
        env=os.environ|dict(MISE_DATA_DIR=str(fresh/'data'),MISE_CACHE_DIR=str(fresh/'cache'),MISE_STATE_DIR=str(fresh/'state'),MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(host.parent),MISE_ACTIVATE_AGGRESSIVE='1',MISE_QUIET='1',MISE_YES='1')
        if stage in ('original','withdrawn'):
            assert not (root/profile).exists()
            assert sha(source_from_note(root)) == spec['old_source']
            exe=fresh/'curling'
            subprocess.run(['cc','-O3',root/spec['script'],'-o',exe],check=True)
            argv=[exe,'12']
        elif stage=='archived':
            exe=fresh/'curling'
            subprocess.run(['cc','-O3',host/spec['script'],'-o',exe],check=True)
            argv=[exe,'12']
        else:
            command,=re.findall(r'From the repository root, run `([^`]+) 12`',(root/guide).read_text())
            assert command==spec['command'];argv=shlex.split(command)+['12']
        report=run(stage,'report.json',argv,root,env)
        assert report==expected,(stage,sha(report),sha(expected))
        states[stage]=sha(report)
        if stage in ('selected','restored','independent'):
            binary=Path(run(stage,'which',['mise','-C',str((root/profile).parent),'which','--tool','http:'+program,program],root,env).decode().strip())
            digest=sha(binary.read_bytes());assert digest in spec['release']['binaries'].values()
            binaries[stage]=digest
    assert len(set(binaries.values()))==1
    (out/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states,binaries=binaries),indent=2)+'\n')
