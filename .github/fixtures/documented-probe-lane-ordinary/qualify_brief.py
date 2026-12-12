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

PROFILE="Meta/probe-lane/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-probe-lane"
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
ROOT_PATH=Path(ROOT)
FLIGHT='2fc726b0f1fe784f694fd23d'
MODULE='D5/S3/Quantum/Foundation/FuchsLogarithmBasisRefutation'
SLUG='fuchs-1996-thesis-logarithm-basis-question'
CASES={'success':0,'proved':0,'nested':0,'partial':16,'bad-flight':13,'missing':11,'bad-shape':13,'lookup-failed':16}
def write(path,value):
    path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(value if isinstance(value,bytes) else value.encode())
def qualifier(host,out,pins,mode,hist):
    out.mkdir(exist_ok=True,parents=True);rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert rev==pins[mode]
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    path=host/PROFILE;current=path.read_bytes();manual=pins['manual'];guide=(host/GUIDE).read_text()
    assert guide.count('`'+manual['command']+'`')==1 and manual['url'] in guide
    args=shlex.split(manual['command']);assert args[-8:]=='KEY ISSUE SETTLEMENT MODULE WORKTREE FLIGHT DOSSIER_SLUG COMMIT_SUBJECT'.split()
    direct=[str(host) if a=='$PWD' else a for a in args[:-8]]
    project=Path(os.environ['RUNNER_TEMP'])/('probe-lane-'+mode);project.mkdir()
    fixture=project/'repository';op=fixture/ROOT_PATH;worktree=fixture/'worktree';worktree.mkdir(parents=True)
    for name in ('briefgen/lane_from_probe.py','briefgen/common.py','briefgen/lane_brief.py','templates/impl-base-brief.md','pipeline/common.sh','chains/runtime.py'):
        write(op/name,(hist/ROOT_PATH/name).read_bytes())
    raw('git','init','--quiet',fixture);raw('git','-C',fixture,'remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
    pr=json.loads(raw('gh','pr','view','20307','-R','the-omega-institute/trureturing','--json','body,headRefOid,files,commits,url'))
    title=json.loads(raw('gh','api','repos/the-omega-institute/trureturing/issues/18588'))['title']
    paths={f['path'] for f in pr['files']};assert FLIGHT in pr['body'] and {MODULE+'.lean','Problems/'+SLUG+'.md'}<=paths
    subject=pr['commits'][0]['messageHeadline']
    meta=dict(pr=pr['url'],head=pr['headRefOid'],flight=FLIGHT,module=MODULE,dossier='Problems/'+SLUG+'.md',title=title,subject=subject,source='Reconstructed envelope from the recorded research flight and delivered documents. The original PR reports that its rollout pointer is unavailable.')
    save(out/'historical/input.json',meta)
    gh=project/'bin/gh';write(gh,'#!'+sys.executable+'\n'+'''import os,sys
assert sys.argv[1:]==['issue','view','18588','-R','the-omega-institute/trureturing','--json','title','-q','.title']
if os.getenv('REJECT_GH'):sys.exit(31)
print(os.environ['PROBE_TITLE'])
''');gh.chmod(0o755)
    scratch=project/'scratch';flights=project/'flights';lane=scratch/'lanes'
    write(scratch/'briefs/goal-artifact.yaml','goal:\n  objective: Replay the Fuchs lane\n')
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1',SCRIBE_REVIEW_REPOSITORY=str(fixture),PATH=str(project/'bin')+os.pathsep+os.environ['PATH'],OP_SCRATCH=str(scratch),SSHX_HOME=str(flights),PROBE_TITLE=title)
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch])
    script=fixture/manual['entry'];old=[sys.executable,str(script)];original=script.read_bytes();_,old_body=original.split(b'\n',1)
    updated=raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+manual['entry']+'?ref='+manual['head']);assert updated.endswith(old_body)
    def collect():
        return {f.name:sha(f.read_bytes()) if f.is_file() else 'directory' for f in lane.iterdir()}
    def phase(label,command,child,keys=CASES):
        rows={}
        for case in keys:
            for folder in (flights,lane):shutil.rmtree(folder,ignore_errors=True)
            lane.mkdir(parents=True);write(lane/'fuchs.json','prior spec')
            target=lane/'fuchs.target.md'
            if case=='partial':target.mkdir()
            else:write(target,'prior target')
            before=collect()
            options=['fuchs','18588','Proved' if case=='proved' else 'Refuted',MODULE,'worktree','invalid' if case=='bad-flight' else FLIGHT,SLUG,subject]
            plan=[dict(module=MODULE,settlement='Refuted')];triage=dict(dossier='Problems/'+SLUG+'.md')
            data=dict(conclusion=dict(module_plan=plan,triage=triage))
            if case=='bad-shape':data['conclusion']['module_plan']=[]
            if case=='nested':
                data['conclusion'].update(triage=[{'Ω':'@plan@','😀':[True,None,1e-8]}],scratch_files=[{'path':'a😀.lean','role':{'x':None}}])
            if case!='missing':
                write(flights/FLIGHT/'attempt-2/result.json','{}')
                write(flights/FLIGHT/'attempt-10/result.json',json.dumps(data,ensure_ascii=False))
            proc=subprocess.run([*command,*options],cwd=host,env=child|dict(REJECT_GH='1' if case=='lookup-failed' else ''),capture_output=True,timeout=120)
            dest=out/label/case;write(dest/'stdout',proc.stdout);write(dest/'stderr',proc.stderr)
            for f in lane.iterdir():
                if f.is_file():write(dest/f.name,f.read_bytes())
            rows[case]=dict(exit=proc.returncode,stdout=sha(proc.stdout),diagnostic=proc.stderr.split(None,1)[0].decode() if proc.stderr else '',files=collect(),before=before)
        return rows
    base=phase('historical',old,env);assert all(base[k]['exit']==v for k,v in CASES.items())
    tools=fixture/'tools';off=fixture/'withdrawn-tools';tools.rename(off)
    try:
        normal=phase('selected',direct,env);assert normal==base,(normal,base)
        path.write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
        rollback=phase('rollback',direct,env,['success'])['success'];assert rollback['exit']==2 and rollback['files']==rollback['before']
        path.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=phase('restored',direct,env,['success'])['success'];assert restored==base['success']
    finally:path.write_bytes(current);off.rename(tools)
    installed=fixture/PROFILE;write(installed,current)
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(fixture),MISE_CEILING_PATHS=str(fixture.parent))
    helper=op/'pipeline/common.sh';withdrawn=helper.with_suffix('.withdrawn')
    try:
        script.write_bytes(updated[:-len(old_body)]+b'raise RuntimeError("withdrawn probe generator")\n');helper.rename(withdrawn)
        keys=['success','nested','partial','missing'];public=phase('stages/selected',old,child,keys);assert all(v==base[k] for k,v in public.items())
        installed.write_text(pins['previous_profile']);refusal=phase('stages/rollback',old,child,['success'])['success'];assert refusal['exit']==2 and refusal['files']==refusal['before']
        installed.write_bytes(current);assert phase('stages/restored',old,child,['success'])['success']==base['success']
    finally:script.write_bytes(original);withdrawn.rename(helper);installed.unlink()
    readers={}
    for label in ('historical','selected'):
        for n in ('fuchs.json','fuchs.target.md'):write(lane/n,(out/label/'success'/n).read_bytes())
        gid=raw(sys.executable,'-c','import sys;sys.path.insert(0,sys.argv[1]);from runtime import Chain;print(Chain("fuchs","worktree").spec["gid"])',op/'chains',cwd=host,env=env).decode().strip()
        assert gid==MODULE+'.result'
        raw(sys.executable,op/'briefgen/lane_brief.py',scratch,lane/'fuchs.json',cwd=host,env=env)
        result=(scratch/'briefs/impl-op-w1-fuchs.md').read_bytes();assert (lane/'fuchs.target.md').read_bytes().rstrip() in result
        write(out/label/'implementation.md',result);readers[label]={'gid':gid,'bytes':len(result),'markdown':sha(result)}
    assert readers['historical']==readers['selected']
    info=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=rollback,public_rollback=refusal,restored=restored,normal=normal,boundary=public,reader=readers,owner=manual['head'],inputs={n:sha((host/n).read_bytes()) for n in (PROFILE,GUIDE)},system=platform.system(),arch=platform.machine())
    save(out/'result.json',info);verify_one(info,out);shutil.rmtree(project);return info
def verify_one(info,out):
    assert set(info['normal'])==set(CASES) and info['selected']!=info['rolled']
    def check(path,row):
        assert sha((path/'stdout').read_bytes())==row['stdout']
        err=(path/'stderr').read_bytes();assert (err.split(None,1)[0].decode() if err else '')==row['diagnostic']
        actual={p.name:sha(p.read_bytes()) for p in path.glob('fuchs*')};assert actual=={k:v for k,v in row['files'].items() if v!='directory'}
    for phase in ('historical','selected'):
        for k,row in info['normal'].items():check(out/phase/k,row);assert row['exit']==CASES[k]
        assert sha((out/phase/'implementation.md').read_bytes())==info['reader'][phase]['markdown']
        target=(out/phase/'success/fuchs.target.md').read_text();assert json.loads((out/phase/'success/fuchs.json').read_bytes())['target_md']==target
        assert 'attempt-10' in target and FLIGHT in target and MODULE in target
        assert json.loads((out/phase/'partial/fuchs.json').read_bytes())['target_md']==(out/phase/'partial/fuchs.target.md.tmp').read_text()
    assert info['reader']['historical']==info['reader']['selected']
    for k,row in info['boundary'].items():check(out/'stages/selected'/k,row);assert row==info['normal'][k]
    for phase in ('restored','stages/restored'):check(out/phase/'success',info['restored'])
    assert info['restored']==info['normal']['success']
    for phase,key in [('rollback','rollback'),('stages/rollback','public_rollback')]:
        row=info[key];check(out/phase/'success',row);assert row['exit']==2 and row['files']==row['before']
    meta=js(out/'historical/input.json');assert meta['pr'].endswith('/20307') and meta['flight']==FLIGHT
def verify_evidence(info,path):
    joint=js(path/'joint/result.json');assert info['mode']=='normal' and joint['mode']=='joint' and info['inputs'][PROFILE]==joint['inputs'][PROFILE]
    for item,folder in [(info,path),(joint,path/'joint')]:verify_one(item,folder)
def main():
    host,joint,binding,out=(Path(s).resolve() for s in sys.argv[1:]);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        hist=legacy(Path(tmp),pins);first=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(first,out)
if __name__=='__main__':main()
