"""Exercise the targeted-build retry using the original research command."""
import hashlib
import shutil
import json
import os
from pathlib import Path
import platform
import re
import shlex
import subprocess
import sys
import tarfile
import tempfile

PROFILE="Meta/lock-retry-head/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-lock-retry-head"
ROOT="tools/scripts/agent/openproblem/"
def sha(data):return hashlib.sha256(data).hexdigest()
def raw(*args,cwd=None,env=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def js(p):return json.loads(p.read_bytes())
def save(p,v):p.parent.mkdir(exist_ok=True,parents=True);p.write_text(json.dumps(v,indent=2)+'\n')
def legacy(tmp,binding):
    root=tmp/'legacy';root.mkdir()
    pin=binding['aggregate']
    archive=tmp/'trureturing-tools.tar.gz'
    raw('gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','-p',archive.name,'-O',archive)
    assert sha(archive.read_bytes())==pin['sha256']
    with tarfile.open(archive) as t:
        for m in t:
            if not m.isfile() or not m.name.startswith(ROOT):continue
            assert '..' not in Path(m.name).parts and not Path(m.name).is_absolute()
            dst=root/m.name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(t.extractfile(m).read());dst.chmod(m.mode&0o777)
    raw('git','init','--quiet',root)
    raw('git','-C',root,'remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
    return root
def program(host,env,expected):
    scope=host/Path(PROFILE).parent
    raw('mise','-C',scope,'install',TOOL,cwd=host,env=env)
    exe=Path(raw('mise','-C',scope,'which','--tool',TOOL,'trureturing-scribe',cwd=host,env=env).decode().strip())
    natural=raw('mise','-C',scope,'exec',TOOL,'--','/bin/sh','-c','command -v trureturing-scribe',cwd=host,env=env).decode().strip()
    assert Path(natural).resolve()==exe.resolve()
    identity=dict(binary=sha(exe.read_bytes()),assembly_sha256=sha((exe.parent/'StrataLint.Scribe.dll').read_bytes()))
    assert all(expected[k]==v for k,v in identity.items()),(exe,identity,expected)
    return identity
DOSSIER='Problems/mirzavaziri-yaqubi-2026-gaussian-quotient-monotonicity-problem-7-2.md'
MODULE='D5/S3/Combinatorics/GaussianQuotient/MirzavaziriYaqubiMonotonicityRefutation'
PR=22568
HEAD='e7bd94cdf9dc4ce886dbc7328f8aefc9d1845830'
CASES=('success','rework','two-targets','quoted','next-line','invalid-first','invalid-tail','missing-command','missing-tree','missing-rest','bad-envelope','alias')
def prepare(host):
    dossier=(host/DOSSIER).read_bytes()
    assert dossier==raw('git','show','HEAD:'+DOSSIER,cwd=host)
    module=(host/(MODULE+'.lean')).read_bytes()
    assert module==raw('git','show','HEAD:'+MODULE+'.lean',cwd=host) and b'(#21322; Refuted)' in module
    pr=json.loads(raw('gh','pr','view',PR,'-R','the-omega-institute/trureturing','--json','headRefOid,body,url'))
    assert pr['headRefOid']==HEAD
    commands=re.findall(r'^\| Targeted Lean build \| `(make lean LEAN_TARGETS="[^"]+")` \| `([a-f0-9]{40})` \| exit 0 \|$',pr['body'],re.M)
    ((command,actual),)=commands
    assert actual==HEAD and command=='make lean LEAN_TARGETS="'+MODULE.replace('/','.')+'"'
    return dossier,dict(command=command,head=actual,pr=pr['url'],module=sha(module),dossier=sha(dossier))
def execute(cmd,env,fixture,host,source,dossier,key,out):
    if fixture.exists():shutil.rmtree(fixture)
    fixture.mkdir();tree=fixture/'lane';tree.mkdir()
    command=source['command'];target=MODULE.replace('/','.')
    prior=fixture/('rework-stage-a.md' if key=='rework' else 'previous.md')
    prior.write_bytes(dossier)
    envelope=fixture/'envelope.json';dest=fixture/'retry.md';dest.write_text('Existing retry Ω\n')
    inputs=[{'history':command},'LEAN_TARGETS=Later.Valid']
    if key=='two-targets':inputs=['make lean LEAN_TARGETS='+target+' D5.Other; make emit']
    if key=='quoted':inputs=["run `make lean LEAN_TARGETS='"+target+"'\u2003`"]
    if key=='next-line':inputs=['build LEAN_TARGETS='+target+'\nLater.Module']
    if key=='invalid-first':inputs=['LEAN_TARGETS=Bad./',command]
    if key=='invalid-tail':inputs=['LEAN_TARGETS='+target+' Reg.Bad-name']
    if key=='missing-command':inputs=['a pending check with no assignment']
    if key=='missing-tree':tree.rmdir()
    if key=='missing-rest':prior.unlink()
    if key=='alias':dest=prior
    save(envelope,dict(conclusion=dict(readings=inputs)))
    if key=='bad-envelope':envelope.write_text('{"conclusion":[]}')
    previous=sha(dest.read_bytes())
    args=['my2610','r2',envelope,tree,prior,dest]
    proc=subprocess.run(list(map(str,[*cmd,*args])),cwd=host,env=env|dict(OP_SCRATCH=str(fixture)),capture_output=True,timeout=120)
    out.mkdir(exist_ok=True,parents=True)
    (out/'stdout').write_bytes(proc.stdout);(out/'stderr').write_bytes(proc.stderr);(out/'head.md').write_bytes(dest.read_bytes())
    return dict(exit=proc.returncode,stdout=sha(proc.stdout),diagnostic=proc.stderr.split(None,1)[0].decode() if proc.stderr else '',
                previous=previous,head=sha(dest.read_bytes()))
def qualifier(host,out,pins,mode,hist):
    out.mkdir(exist_ok=True,parents=True)
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    path=host/PROFILE;current=path.read_bytes();manual=pins['manual'];guide=(host/GUIDE).read_text()
    assert manual['url'] in guide and guide.count('`'+manual['command']+'`')==1
    args=shlex.split(manual['command']);assert args[-6:]==['LANE','SUFFIX','ENVELOPE','WORKTREE','PREV_BRIEF','OUT']
    direct=[str(host) if s=='$PWD' else s for s in args[:-6]]
    project=Path(os.environ['RUNNER_TEMP'])/('lock-retry-head-'+mode);project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch]);dossier,source=prepare(host)
    (out/'source-brief.md').write_bytes(dossier);save(out/'historical/input.json',source)
    script=hist/manual['entry'];old=[sys.executable,script]
    def phase(label,command,child,keys=CASES):
        return {key:execute(command,child,project/'fixture',host,source,dossier,key,out/label/key) for key in keys}
    base=phase('historical',old,env)
    assert all(base[k]['exit']==0 for k in (*CASES[:5],'alias'))
    assert all(base[k]['exit']==13 for k in ('invalid-first','invalid-tail','missing-command','bad-envelope'))
    assert all(base[k]['exit']==11 for k in ('missing-rest','missing-tree'))
    assert all(v['previous']==v['head'] for v in base.values() if v['exit'])
    original=hist/'tools';offline=hist/'removed-tools';original.rename(offline)
    try:
        normal=phase('selected',direct,env);assert normal==base,[(k,normal[k],base[k]) for k in CASES if normal[k]!=base[k]]
        path.write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
        previous=phase('rollback',direct,env,('success',))['success'];assert previous['exit']==2 and previous['head']==previous['previous']
        path.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=phase('restored',direct,env,('success',))['success'];assert restored==base['success']
    finally:path.write_bytes(current);offline.rename(original)
    new=raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+manual['entry']+'?ref='+manual['head'])
    historical=script.read_bytes();_,body=historical.split(b'\n',1);assert new.endswith(body)
    installed=hist/PROFILE;installed.parent.mkdir(exist_ok=True,parents=True);installed.write_bytes(current)
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    helper=script.with_name('continuation.py');withdrawn=helper.with_suffix('.py.withdrawn')
    try:
        script.write_bytes(new[:-len(body)]+b'raise RuntimeError("original retry implementation withdrawn")\n')
        helper.rename(withdrawn)
        public=phase('stages/selected',old,child,('success','rework','invalid-tail'));assert all(row==base[k] for k,row in public.items())
        installed.write_text(pins['previous_profile']);rejected=phase('stages/rollback',old,child,('success',))['success']
        assert rejected['exit']==2 and rejected['head']==rejected['previous']
        installed.write_bytes(current);assert phase('stages/restored',old,child,('success','rework','invalid-tail'))==public
    finally:
        script.write_bytes(historical);installed.unlink()
        if withdrawn.exists():withdrawn.rename(helper)
    rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert rev==pins[mode]
    info=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=previous,restored=restored,normal=normal,public_rollback=rejected,boundary=public,
              owner=manual['head'],source=sha(dossier),inputs={n:sha((host/n).read_bytes()) for n in (PROFILE,GUIDE)},system=platform.system(),arch=platform.machine())
    save(out/'result.json',info);verify_one(info,out);shutil.rmtree(project);return info
def verify_one(info,folder):
    assert set(info['normal'])==set(CASES)
    source=js(folder/'historical/input.json');assert source['head']==HEAD and source['command']=='make lean LEAN_TARGETS="'+MODULE.replace('/','.')+'"'
    assert sha((folder/'source-brief.md').read_bytes())==source['dossier']==info['source'] and len(source['module'])==64 and source['pr'].endswith('/22568')
    def check(path,row):
        assert sha((path/'head.md').read_bytes())==row['head']
        data=(path/'stdout').read_bytes() if (path/'stdout').exists() else b''
        error=(path/'stderr').read_bytes() if (path/'stderr').exists() else b''
        assert sha(data)==row['stdout'] and (error.split(None,1)[0].decode() if error else '')==row['diagnostic']
    for phase in ('historical','selected'):
        for name,row in info['normal'].items():check(folder/phase/name,row)
    for phase in ('stages/selected','stages/restored'):
        for name,row in info['boundary'].items():check(folder/phase/name,row);assert row==info['normal'][name]
    assert info['restored']==info['normal']['success']
    assert b'do not fast-forward, merge or rebase' in (folder/'selected/rework/head.md').read_bytes()
    assert b'git fetch origin dev && git merge --no-edit origin/dev' in (folder/'selected/success/head.md').read_bytes()
    for key in ('rollback','public_rollback'):assert info[key]['exit']==2 and info[key]['head']==info[key]['previous']
    for phase,key in [('rollback','rollback'),('restored','restored'),('stages/rollback','public_rollback')]:check(folder/phase/'success',info[key])
def verify_evidence(info,path):
    joint=js(path/'joint/result.json');assert info['mode']=='normal' and joint['mode']=='joint' and info['inputs'][PROFILE]==joint['inputs'][PROFILE]
    for item,folder in [(info,path),(joint,path/'joint')]:assert item['rolled']!=item['selected'];verify_one(item,folder)
def main():
    host,joint,binding,out=(Path(s).resolve() for s in sys.argv[1:]);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        hist=legacy(Path(tmp),pins);first=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(first,out)
if __name__=='__main__':main()
