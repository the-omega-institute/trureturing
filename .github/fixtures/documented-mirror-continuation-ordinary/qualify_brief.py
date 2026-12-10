"""Exercise the two mirror continuation documents from real visibility findings."""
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

PROFILE="Meta/mirror-fix-continuation/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-mirror-fix-continuation"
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
FILE='D5/S3/Quantum/GeorgeTomamichelMaximalCorrelation.lean'
PRIOR='a500f44032e7724415c46459b6ca47758b272eee'
FIXED='e2da6e9725de57911abc520e2de0327d5e5537f6'
AGG='df78500cb7a36e40b40eae6c09ad25d1a66f8306'
POSITIONS=[41,136,184,202,265,317,344,376,383,397]
CASES=('success','rework','numeric','no-owner','reject-first','bad-row','bad-round','bad-target','same-file','symlink','second-write','missing-previous','missing-mirror','new')
def prepare(host,hist):
    issue=json.loads(raw('gh','api','repos/the-omega-institute/trureturing/issues/30995'))
    claim,=re.findall(r'`(Public helper occurs in no public statement and is consumed only by private proofs, contrary to the binding visibility rule\.)`',issue['body'])
    assert FILE+':'+','.join(map(str,POSITIONS)) in issue['body']
    def source(sha_):return raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing/contents/'+FILE+'?ref='+sha_)
    original=source(PRIOR).decode().splitlines();fixed=source(FIXED).decode().splitlines()
    fields=[]
    for pos in POSITIONS:
        statement=original[pos-1];name=re.match(r'lemma ([^ ]+)',statement)[1]
        assert fixed[pos-1]=='private '+statement
        fields.append(dict(file_line=f'{FILE}:{pos}',claim=claim,fix='Change '+name+' to private as in '+FIXED+'.'))
    old=(hist/ROOT/'templates/impl-base-brief.md').read_bytes()
    mirror=(hist/ROOT/'templates/mirror-check-template.md').read_bytes()
    metadata=dict(issue=issue['html_url'],path=FILE,prior=PRIOR,fixed=FIXED,rows=fields,implementation=sha(old),checklist=sha(mirror),archive=AGG)
    return old,mirror,metadata
def execute(cmd,env,fixture,host,prior,checklist,meta,key,out):
    if fixture.exists():shutil.rmtree(fixture)
    fixture.mkdir();tree=fixture/'research';tree.mkdir()
    prev=fixture/('rework-old.md' if key=='rework' else 'previous.md')
    mir=fixture/'previous-mirror.md';prev.write_bytes(prior);mir.write_bytes(checklist)
    dest=fixture/'continuation.md';newmir=fixture/'next-mirror.md';dest.write_text('Previous implementation output\n');newmir.write_text('Previous mirror output\n')
    paths=dict(implementation=dest,mirror=newmir)
    fields=[dict(row) for row in meta['rows']]
    if key=='numeric':fields[0].update(owner=0,fix={'visibility':'private','priorities':[1,2]})
    if key!='no-owner':fields[0].setdefault('owner','GTM research lane')
    conclusion=dict(verdict='reject',blocking_findings=fields)
    targets=[FILE[:-5].replace('/','.')];round_number='3'
    if key=='reject-first':conclusion['verdict']='approve'
    if key=='bad-row':fields[2].pop('fix')
    if key=='bad-round':round_number='03'
    if key=='bad-target':targets+=['Reg..Broken']
    if key=='same-file':newmir=dest
    if key=='symlink':newmir.unlink();newmir.symlink_to(dest)
    if key=='second-write':newmir=fixture/'missing'/'out.md'
    if key=='missing-previous':prev.unlink()
    if key=='missing-mirror':mir.unlink()
    if key=='new':dest.unlink();newmir.unlink()
    inp=fixture/'envelope.json';save(inp,dict(conclusion=conclusion))
    before={k:sha(p.read_bytes()) for k,p in paths.items() if p.is_file()}
    args=['gtm2505','r3',inp,tree,prev,mir,dest,newmir,round_number,*targets]
    proc=subprocess.run(list(map(str,[*cmd,*args])),cwd=host,env=env|dict(OP_SCRATCH=str(fixture)),capture_output=True,timeout=120)
    out.mkdir(exist_ok=True,parents=True);(out/'stdout').write_bytes(proc.stdout);(out/'stderr').write_bytes(proc.stderr)
    files={}
    for k,p in paths.items():
        if p.is_file():value=p.read_bytes();(out/(k+'.md')).write_bytes(value);files[k]=sha(value)
    return dict(exit=proc.returncode,stdout=sha(proc.stdout),diagnostic=proc.stderr.split(None,1)[0].decode() if proc.stderr else '',files=files,before=before)
def qualifier(host,out,pins,mode,hist):
    out.mkdir(exist_ok=True,parents=True)
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    path=host/PROFILE;current=path.read_bytes();manual=pins['manual'];guide=(host/GUIDE).read_text()
    assert manual['url'] in guide and guide.count('`'+manual['command']+'`')==1
    args=shlex.split(manual['command']);assert args[-10:]=='LANE SUFFIX ENV WORKTREE PREV PREV_MIRROR OUT OUT_MIRROR ROUND TARGETS...'.split()
    direct=[str(host) if s=='$PWD' else s for s in args[:-10]]
    project=Path(os.environ['RUNNER_TEMP'])/('mirror-fix-continuation-'+mode);project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch]);prev,checklist,meta=prepare(host,hist)
    (out/'source-brief.md').write_bytes(prev);save(out/'historical/input.json',meta);(out/'historical/checklist.md').write_bytes(checklist)
    script=hist/manual['entry'];old=[sys.executable,script]
    def phase(label,command,child,keys=CASES):
        return {k:execute(command,child,project/'fixture',host,prev,checklist,meta,k,out/label/k) for k in keys}
    base=phase('historical',old,env)
    assert all(base[k]['exit']==0 for k in (*CASES[:4],'new'))
    assert all(base[k]['exit']==13 for k in ('reject-first','bad-row','bad-round','bad-target','same-file','symlink'))
    assert all(base[k]['exit']==11 for k in ('second-write','missing-previous','missing-mirror'))
    assert base['second-write']['files']['implementation']==base['success']['files']['implementation']
    assert base['second-write']['files']['mirror']==base['second-write']['before']['mirror']
    assert all(row['files']==row['before'] for k,row in base.items() if row['exit'] and k!='second-write')
    original=hist/'tools';off=hist/'removed-tools';original.rename(off)
    try:
        normal=phase('selected',direct,env);assert normal==base,[(k,normal[k],base[k]) for k in CASES if normal[k]!=base[k]]
        path.write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
        rollback=phase('rollback',direct,env,('success',))['success'];assert rollback['exit']==2 and rollback['files']==rollback['before']
        path.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=phase('restored',direct,env,('success',))['success'];assert restored==base['success']
    finally:path.write_bytes(current);off.rename(original)
    new=raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+manual['entry']+'?ref='+manual['head'])
    historical=script.read_bytes();_,body=historical.split(b'\n',1);assert new.endswith(body)
    installed=hist/PROFILE;installed.parent.mkdir(exist_ok=True,parents=True);installed.write_bytes(current)
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    helper=script.with_name('continuation.py');withdrawn=helper.with_suffix('.py.withdrawn')
    try:
        script.write_bytes(new[:-len(body)]+b'raise RuntimeError("original mirror continuation withdrawn")\n')
        helper.rename(withdrawn)
        keys=('success','rework','bad-target','second-write');public=phase('stages/selected',old,child,keys)
        assert all(row==base[k] for k,row in public.items())
        installed.write_text(pins['previous_profile']);rejected=phase('stages/rollback',old,child,('success',))['success']
        assert rejected['exit']==2 and rejected['files']==rejected['before']
        installed.write_bytes(current);assert phase('stages/restored',old,child,keys)==public
    finally:
        script.write_bytes(historical);installed.unlink()
        if withdrawn.exists():withdrawn.rename(helper)
    rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert rev==pins[mode]
    info=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=rollback,restored=restored,normal=normal,public_rollback=rejected,boundary=public,
              owner=manual['head'],source=sha(prev),inputs={n:sha((host/n).read_bytes()) for n in (PROFILE,GUIDE)},system=platform.system(),arch=platform.machine())
    save(out/'result.json',info);verify_one(info,out);shutil.rmtree(project);return info
def verify_one(info,folder):
    assert set(info['normal'])==set(CASES)
    meta=js(folder/'historical/input.json');assert meta['prior']==PRIOR and meta['fixed']==FIXED and meta['path']==FILE
    assert meta['issue'].endswith('/30995') and [v['file_line'] for v in meta['rows']]==[f'{FILE}:{n}' for n in POSITIONS]
    assert sha((folder/'source-brief.md').read_bytes())==meta['implementation']==info['source']
    assert sha((folder/'historical/checklist.md').read_bytes())==meta['checklist']
    def check(path,row):
        assert {p.stem:sha(p.read_bytes()) for p in path.glob('*.md')}==row['files']
        stdout=(path/'stdout').read_bytes() if (path/'stdout').exists() else b''
        err=(path/'stderr').read_bytes() if (path/'stderr').exists() else b''
        assert sha(stdout)==row['stdout'] and (err.split(None,1)[0].decode() if err else '')==row['diagnostic']
    for phase in ('historical','selected'):
        for name,row in info['normal'].items():check(folder/phase/name,row)
    for phase in ('stages/selected','stages/restored'):
        for name,row in info['boundary'].items():check(folder/phase/name,row);assert row==info['normal'][name]
    implementation=(folder/'selected/success/implementation.md').read_bytes()
    assert b"Keep each declaration's visibility, label and consumers." in implementation and implementation.endswith((folder/'source-brief.md').read_bytes())
    assert all(row['file_line'].encode() in implementation for row in meta['rows'])
    assert (folder/'selected/success/mirror.md').read_bytes().endswith((folder/'historical/checklist.md').read_bytes())
    assert info['restored']==info['normal']['success']
    for k in ('rollback','public_rollback'):assert info[k]['exit']==2 and info[k]['files']==info[k]['before']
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
