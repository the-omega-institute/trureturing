"""Exercise the committed capacity command on the aggregate-free revision."""
from hashlib import sha256
from pathlib import Path
import json
import os
import shlex
import subprocess
from headroom_caller import SPEC, PROFILE, PROGRAM, COMMAND, command

BINDING='Meta/headroom-input.json'
DATA='Meta/headroom-input.rows.json'
MARGINS=(-1,0,18,19,48,49,50,95,96,97,1000,1001)

def sha(bytes_):return sha256(bytes_).hexdigest()


def checkout_clean(host):
    assert not any((host/path).exists() for path in ('tools','Meta/tools-release.json','build/tools-releases'))
    assert not subprocess.check_output(['git','ls-tree','HEAD','--','Meta/tools-release.json','tools'],cwd=host).strip()


def execute(host,out,name,args,env=None):
    p=subprocess.run(list(map(str,args)),cwd=host,env=env,capture_output=True)
    (out/(name+'.stdout')).write_bytes(p.stdout)
    (out/(name+'.stderr')).write_bytes(p.stderr)
    return dict(argv=list(map(str,args)),exit=p.returncode,stdout=sha(p.stdout),stderr=sha(p.stderr))


def argv(host):
    cmd=command((host/SPEC).read_text())
    if cmd!=COMMAND:raise ValueError('The documented capacity command changed')
    return [str(host) if part=='$PWD' else part for part in shlex.split(cmd)]


def replay(host,out,expected,env=None):
    host=Path(host).resolve();out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    checkout_clean(host)
    declared=json.loads((host/BINDING).read_bytes())
    assert declared['archive_sha256']==expected['archive_sha256'] and declared['source']==expected['source']
    assert declared['path']==DATA and sha((host/DATA).read_bytes())==declared['sha256']
    entry=argv(host)
    cases={}
    for margin in MARGINS:
        label=str(margin)
        args=entry if margin==50 else entry+[label]
        facts=execute(host,out,'capacity-'+label,args,env)
        assert facts['exit']==0 and facts['stdout']==expected['reports'][label],(label,facts)
        assert (out/('capacity-'+label+'.stdout')).stat().st_size>0
        cases[label]=facts
    checkout_clean(host)
    result=dict(revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=host,text=True).strip(),command=COMMAND,
               archive_sha256=declared['archive_sha256'],source=declared['source'],projection=declared['sha256'],
               profile=sha((host/PROFILE).read_bytes()),cases=cases)
    (out/'capacity-verified.json').write_text(json.dumps(result,indent=2)+'\n')
    return result
