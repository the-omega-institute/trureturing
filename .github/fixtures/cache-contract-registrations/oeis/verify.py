"""Exercise the real external readings command, its source predecessor and one-pin rollback."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

assets=Path(__file__).resolve().parent
subject=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
historical_files=Path(sys.argv[3]).resolve()
mathlib=Path(sys.argv[4]).resolve()
out.mkdir(parents=True,exist_ok=True)

def run(*args, **options):
    return subprocess.check_output(list(map(str,args)),**options)

def digest(data):
    return sha256(data).hexdigest()

def normalized(output):
    text=output.decode()
    old='tools/scripts/agent/openproblem/prereg-readings.sh'
    text=text.replace(old,'trureturing-prereg-readings').replace('python3 tools/scripts/agent/openproblem/oeis-conjecture-scan.py --ids','trureturing-prereg-readings')
    text=text.replace('$ curl -s "', '$ curl -fsS --max-time 45 -A trureturing-openproblem/1.0 "')
    text=text.replace('git grep -n -I -E -e ','git grep -n -I -E ')
    text=re.sub(r"--include='?\*\.lean'? -iE (?:-e )?'?([\w.]+)'?",r'--include=*.lean -iE \1',text)
    return '\n'.join(line.rstrip() for line in text.splitlines() if line.strip())

assert digest((assets/'oeis.response').read_bytes())=='02d06383e7a54ac4738971bd5313ca085dc0855770221212b14e6788004aea84'
assert digest((assets/'arxiv.response').read_bytes())=='58924561563c9959c0bbfde2c1d3d7e20d8a6d20a7d848493399dcd902b9af11'
feed=ElementTree.fromstring((assets/'arxiv.response').read_bytes())
assert feed.findtext('{http://a9.com/-/spec/opensearch/1.1/}totalResults')=='0'
profile=Path('.config/mise/conf.d/oeis-readings.toml')
skill=Path('skills/autonomous-research/SKILL.md')
entry=Path('tools/scripts/agent/openproblem/prereg-readings.sh')
scanner=entry.with_name('oeis-conjecture-scan.py')
selected,=re.findall(r'`(mise exec http:trureturing-prereg-readings -- trureturing-prereg-readings) A123456 \[extra-grep-pattern \.\.\.\]`',(subject/skill).read_text())
installed=(subject/profile).read_bytes()
assert b'eca4ed215c00c17400a79aec297ae93ec400846e' in installed
assert (mathlib/'Data/Nat/Prime/Basic.lean').is_file()
historic=run('git','-C',subject,'rev-parse','HEAD').decode().strip()
objects=Path(run('git','-C',subject,'rev-parse','--path-format=absolute','--git-path','objects').decode().strip())
with tempfile.TemporaryDirectory() as name:
    workspace=Path(name)
    tracked=workspace/'checkout';remote=workspace/'origin.git'
    run('git','init','-q','--bare',remote);run('git','init','-q',tracked)
    for info in (remote/'objects/info', tracked/'.git/objects/info'):
        (info/'alternates').write_text(str(objects)+'\n')
    run('git','-C',remote,'update-ref','refs/heads/dev',historic)
    run('git','-C',tracked,'remote','add','origin',str(remote))
    run('git','-C',tracked,'update-ref','refs/remotes/origin/dev',historic)
    run('git','-C',tracked,'update-ref','HEAD',historic)
    run('git','-C',tracked,'read-tree',historic)
    old_work=tracked/'tools'
    tool=tracked/entry
    tool.parent.mkdir(parents=True)
    for file in (entry,scanner):
        shutil.copyfile(historical_files/file,tracked/file)
    host_profile=tracked/profile
    host_profile.parent.mkdir(parents=True)
    host_profile.write_bytes(installed)
    for name in ['mise.toml','.mise.toml']:
        if (subject/name).is_file():
            shutil.copyfile(subject/name,tracked/name)
    link=tracked/'.lake/packages/mathlib/Mathlib'
    link.parent.mkdir(parents=True)
    link.symlink_to(mathlib,target_is_directory=True)
    commands=workspace/'commands';commands.mkdir()
    capture=commands/'curl'
    shutil.copyfile(assets/'capture-curl.py',capture);capture.chmod(0o755)
    base=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(tracked),'MISE_CEILING_PATHS':str(workspace),'MISE_DATA_DIR':str(workspace/'data'),
        'MISE_STATE_DIR':str(workspace/'state'),'MISE_CACHE_DIR':str(workspace/'cache'),'MISE_QUIET':'1','PYTHONDONTWRITEBYTECODE':'1'}
    run('mise','install','http:trureturing-prereg-readings',cwd=tracked,env=base,stderr=subprocess.STDOUT)
    actual=Path(run('mise','which','--tool','http:trureturing-prereg-readings','trureturing-prereg-readings',cwd=tracked,env=base).decode().strip())
    env=base|{'READINGS_CAPTURE_DIR':str(assets),'PATH':str(commands)+os.pathsep+base['PATH'],'PYTHONPATH':str(assets)}
    tests={'read':['A034448'],'mathlib':['A034448','isPrime'],'arxiv-503':['A034448'],'missing-mathlib':['A034448'],'bad-id':['BAD']}
    raw_old=None
    evidence={}
    for stage in ('historical','selected','rollback','restored'):
        legacy=stage in ('historical','rollback')
        if not legacy:
            old_work.rename(workspace/'withdrawn-source')
            host_profile.write_bytes(installed)
        elif stage=='rollback':
            host_profile.unlink()
            (workspace/'withdrawn-source').rename(old_work)
        folder=out/stage;folder.mkdir(exist_ok=True)
        cases={}
        for case,args in tests.items():
            if case=='missing-mathlib':link.unlink()
            try:
                child=subprocess.run((['/bin/bash',str(tool)] if legacy else shlex.split(selected))+args,
                    cwd=tracked,env=env|{'READINGS_CASE':case},capture_output=True,timeout=180)
            finally:
                if case=='missing-mathlib':link.symlink_to(mathlib,target_is_directory=True)
            (folder/(case+'.stdout')).write_bytes(child.stdout);(folder/(case+'.stderr')).write_bytes(child.stderr)
            expected=2 if case=='bad-id' else (3 if case in ('missing-mathlib','arxiv-503') else 0)
            assert child.returncode==expected,(stage,case,child.returncode,child.stderr[-380:])
            if case in ('read','mathlib'):
                assert b'SETTLEMENT:' in child.stdout and b'http_code=200  opensearch:totalResults=0' in child.stdout
                assert historic.encode() in child.stdout
            elif case=='arxiv-503':
                assert b'http_code=503' in child.stdout and b'UNAVAILABLE' in child.stdout
            elif case=='missing-mathlib':
                assert b'UNAVAILABLE' in child.stdout and b'Mathlib' in child.stdout
            cases[case]={'exit':child.returncode,'report':digest(normalized(child.stdout).encode()),'raw':digest(child.stdout)}
        if raw_old is None:raw_old=cases
        else:
            for case in tests:
                assert cases[case]['report']==raw_old[case]['report'],(stage,case)
        evidence[stage]=cases
    result=dict(head=historic,pin=digest(installed),binary=digest(actual.read_bytes()),source='eca4ed215c00c17400a79aec297ae93ec400846e',
                captures={f:digest((assets/f).read_bytes()) for f in ('oeis.response','arxiv.response')},states=evidence)
    (out/'accepted.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:{n:d['exit'] for n,d in v.items()} for k,v in evidence.items()}))
