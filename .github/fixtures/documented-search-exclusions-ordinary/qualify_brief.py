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

PROFILE="Meta/search-exclusions/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-search-exclusions"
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
SOURCE='60178d949f2310b771535c67ee6bc550ae3126d3'
PATHS=('abed-nikolaeva-novikov-2026-af-density-bound','abellanet-vidal-muller-rigat-rico-sanpera-2026-negativity-reduction-inclusion','abiad-flagg-ghasemi-nezhad-zeijlemaker-2026-grid-power-zero-forcing','abiad-ghasemi-nezhad-2026-compatible-fort-collections','fuchs-1996-thesis-logarithm-basis-question')
CASES={'success':(['--preregistrations','2604-2610'],0),'plain':([],0),'window':(['2609-2610'],0),'reversed':(['2610-2604'],0),'missing':([],11),'bad-window':(['bad'],13),'failed-query':(['--preregistrations'],16),'usage':(['a','b','c'],10)}
def write(p,data):
    p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(data if isinstance(data,bytes) else data.encode())
def prepare(fixture,history,project):
    op=Path(ROOT); fixture.mkdir()
    for name in ('briefgen/exclusions_compact.py','briefgen/common.py','pipeline/common.sh','pipeline/gptpro-search.sh','render-search-brief.sh','templates/search-brief.md','templates/search-brief-quick.md'):
        write(fixture/op/name,(history/op/name).read_bytes())
    source={}
    for name in PATHS:
        path='Problems/'+name+'.md'
        data=raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing/contents/'+path+'?ref='+SOURCE)
        write(fixture/path,data);source[path]=sha(data)
    rows={}
    for number in (18588,18772):
        item=json.loads(raw('gh','api','repos/the-omega-institute/trureturing/issues/'+str(number)))
        rows[str(number)]={'number':item['number'],'title':item['title']}
    assert 'quant-ph/9601020' in rows['18588']['title'] and '10.1007/s41478-026-01192-9' in rows['18772']['title']
    save(project/'titles.json',rows)
    gh=project/'bin/gh';write(gh,'#!'+sys.executable+'\n'+'''import os,sys,json
from pathlib import Path
a=sys.argv[1:];q=a[a.index('--search')+1]
assert a[:2]==['issue','list'] and q in ('Preregister in:title','preregistration in:title')
if '-R' in a:assert a[a.index('-R')+1]=='the-omega-institute/trureturing'
if os.getenv('RESEARCH_FAIL')==q:sys.exit(31)
data=json.loads(Path(os.environ['RECORDED_TITLES']).read_bytes())
rows=[data['18772']] if q.startswith('Preregister ') else list(data.values())
if '--jq' in a:
    for row in rows:print('#'+str(row['number'])+' '+row['title'])
else:print(json.dumps(rows))
''');gh.chmod(0o755)
    ps=gh.with_name('ps');write(ps,"#!/bin/sh\nprintf '1 0 init\\n'\n");ps.chmod(0o755)
    broker=fixture/'tools/scripts/agent/nyx/nyx.py';write(broker,'''import os,sys
from pathlib import Path
assert sys.argv[1]=='ask' and (Path(os.environ['OP_STATE'])/'gptpro.lock').is_dir()
Path(os.environ['BROKER_INPUT']).write_bytes(Path(sys.argv[2]).read_bytes())
Path(sys.argv[3]).write_text('local replay')
''')
    raw('git','init','--quiet','-b','dev',fixture)
    raw('git','-C',fixture,'add','Problems')
    raw('git','-C',fixture,'-c','user.name=Example','-c','user.email=example@localhost','commit','--no-gpg-sign','-qm','Replay five identified research dossiers',env=os.environ|dict(GIT_AUTHOR_DATE='2026-11-01T12:00:00Z',GIT_COMMITTER_DATE='2026-11-01T12:00:00Z'))
    raw('git','-C',fixture,'remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
    raw('git','-C',fixture,'update-ref','refs/remotes/origin/dev','HEAD')
    return dict(dev=SOURCE,files=source,titles=rows)
def qualifier(host,out,pins,mode,hist):
    out.mkdir(exist_ok=True,parents=True);rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert rev==pins[mode]
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    path=host/PROFILE;current=path.read_bytes();manual=pins['manual']
    guide=(host/GUIDE).read_text();assert guide.count('`'+manual['command']+'`')==1 and manual['url'] in guide
    args=shlex.split(manual['command']);assert args[-2:]==['[--preregistrations]','[YYMM-YYMM]']
    direct=[str(host) if a=='$PWD' else a for a in args[:-2]]
    project=Path(os.environ['RUNNER_TEMP'])/('exclusions-'+mode);project.mkdir()
    fixture=project/'repository';meta=prepare(fixture,hist,project);save(out/'historical/input.json',meta)
    scratch=project/'scratch';briefs=scratch/'briefs';write(briefs/'search-selection-block.md','selection Ω\n')
    script=fixture/manual['entry'];old=[sys.executable,str(script)]
    public_script=raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+manual['entry']+'?ref='+manual['head'])
    historical=script.read_bytes();_,body=historical.split(b'\n',1);assert public_script.endswith(body)
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1',SCRIBE_REVIEW_REPOSITORY=str(fixture),PATH=str(project/'bin')+os.pathsep+os.environ['PATH'],OP_SCRATCH=str(scratch),OP_STATE=str(project/'op-state'),RECORDED_TITLES=str(project/'titles.json'),OP_LOCK_ROUNDS='1',BROKER_INPUT=str(project/'broker-input.md'))
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch])
    def phase(label,command,child,keys=CASES):
        rows={}
        for key in keys:
            options,expected=CASES[key];target=briefs/'search-exclusions-compact.md';input_=briefs/'search-exclusions.md'
            if key=='missing':input_.unlink(missing_ok=True)
            else:write(input_,'- Excluded 2604.02420 A000123\n- Named 😀 problem — details\nNamed 😀 problem: repeated\nA summary\n')
            write(target,'prior bytes\n')
            run=subprocess.run([*command,*options],cwd=host,env=child|dict(RESEARCH_FAIL='preregistration in:title' if key=='failed-query' else ''),capture_output=True,timeout=120)
            dest=out/label/key;write(dest/'stdout',run.stdout);write(dest/'stderr',run.stderr);write(dest/'compact.md',target.read_bytes())
            rows[key]=dict(exit=run.returncode,stdout=sha(run.stdout),diagnostic=run.stderr.split(None,1)[0].decode() if run.stderr else '',markdown=sha(target.read_bytes()))
        return rows
    baseline=phase('historical',old,env)
    assert all(baseline[k]['exit']==v[1] for k,v in CASES.items())
    for key,c in CASES.items():
        if c[1]:assert baseline[key]['markdown']==sha(b'prior bytes\n')
    tools=fixture/'tools';off=fixture/'withdrawn-tools';tools.rename(off)
    try:
        normal=phase('selected',direct,env);assert normal==baseline,(normal,baseline)
        path.write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
        back=phase('rollback',direct,env,['success'])['success'];assert back['exit']==2 and back['markdown']==sha(b'prior bytes\n')
        path.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=phase('restored',direct,env,['success'])['success'];assert restored==baseline['success']
    finally:path.write_bytes(current);off.rename(tools)
    installed=fixture/PROFILE;write(installed,current)
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(fixture),MISE_CEILING_PATHS=str(fixture.parent))
    helper=script.with_name('common.py');withdrawn=helper.with_name('common.py.withdrawn')
    try:
        script.write_bytes(public_script[:-len(body)]+b'raise RuntimeError("withdrawn compact producer")\n');helper.rename(withdrawn)
        keys=['success','plain','bad-window','missing'];public=phase('stages/selected',old,child,keys);assert all(v==baseline[k] for k,v in public.items())
        installed.write_text(pins['previous_profile']);refusal=phase('stages/rollback',old,child,['success'])['success'];assert refusal['exit']==2 and refusal['markdown']==sha(b'prior bytes\n')
        installed.write_bytes(current);assert phase('stages/restored',old,child,['success'])['success']==baseline['success']
    finally:script.write_bytes(historical);withdrawn.rename(helper);installed.unlink()
    pipeline=fixture/ROOT/'pipeline/gptpro-search.sh';sent={}
    local=env|dict(GIT_CONFIG_COUNT='1',GIT_CONFIG_KEY_0='url.'+str(fixture)+'.insteadOf',GIT_CONFIG_VALUE_0='https://github.com/the-omega-institute/trureturing.git')
    for label in ('historical','selected'):
        compact=(out/label/'success/compact.md').read_bytes()
        write(briefs/'search-exclusions-compact.md',compact)
        for track,window in [('quick',['2604-2610']),('deep',[])]:
            result=raw('bash',pipeline,'recorded',track,*window,cwd=fixture,env=local)
            data=(project/'broker-input.md').read_bytes();assert b'NYX_OK' in result and data.endswith(b'\n'+compact+b'\n')
            write(out/label/(track+'.md'),data);sent[label+'-'+track]=sha(data)
    assert all(sent['historical-'+track]==sent['selected-'+track] for track in ('quick','deep'))
    info=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=back,public_rollback=refusal,restored=restored,normal=normal,boundary=public,reader=sent,owner=manual['head'],inputs={n:sha((host/n).read_bytes()) for n in (PROFILE,GUIDE)},system=platform.system(),arch=platform.machine())
    save(out/'result.json',info);verify_one(info,out);shutil.rmtree(project);return info
def verify_one(info,out):
    assert set(info['normal'])==set(CASES) and info['selected']!=info['rolled']
    def check(path,row):
        assert sha((path/'stdout').read_bytes())==row['stdout'] and sha((path/'compact.md').read_bytes())==row['markdown']
        data=(path/'stderr').read_bytes();assert (data.split(None,1)[0].decode() if data else '')==row['diagnostic']
    for phase in ('historical','selected'):
        for k,row in info['normal'].items():check(out/phase/k,row);assert row['exit']==CASES[k][1]
        for track in ('quick','deep'):assert sha((out/phase/(track+'.md')).read_bytes())==info['reader'][phase+'-'+track]==info['reader']['historical-'+track]
    for k,row in info['boundary'].items():check(out/'stages/selected'/k,row);assert row==info['normal'][k]
    assert b'quant-ph/9601020' in (out/'selected/success/compact.md').read_bytes() and b'2610.34388' in (out/'selected/success/compact.md').read_bytes()
    check(out/'stages/restored/success',info['restored']);check(out/'restored/success',info['restored']);assert info['restored']==info['normal']['success']
    for phase,key in [('rollback','rollback'),('stages/rollback','public_rollback')]:
        row=info[key];check(out/phase/'success',row);assert row['exit']==2 and row['markdown']==sha(b'prior bytes\n')
    meta=js(out/'historical/input.json');assert meta['dev']==SOURCE and len(meta['files'])==5 and set(meta['titles'])=={'18588','18772'}
def verify_evidence(info,path):
    joint=js(path/'joint/result.json');assert info['mode']=='normal' and joint['mode']=='joint' and info['inputs'][PROFILE]==joint['inputs'][PROFILE]
    for item,folder in [(info,path),(joint,path/'joint')]:verify_one(item,folder)
def main():
    host,joint,binding,out=(Path(s).resolve() for s in sys.argv[1:]);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        hist=legacy(Path(tmp),pins);first=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(first,out)
if __name__=='__main__':main()
