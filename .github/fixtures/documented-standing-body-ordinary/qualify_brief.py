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

PROFILE="Meta/standing-body/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-standing-body"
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
def exercise(out,fixture,op,env,direct,approved,uppercase,*,selected,wrapper_path=None):
    """Drive the original landing script, the operator command, and the shared preflight."""
    import hashlib,json,os,sys,subprocess
    out.mkdir(parents=True,exist_ok=True)
    def digest(x):return hashlib.sha256(x).hexdigest()
    def save(p,x):p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(x if isinstance(x,bytes) else x.encode())
    pr=approved['url'].rsplit('/',1)[1];head=approved['headRefOid'];body=approved['body']
    baseline={'rows':[f'| 1 | `{head}` | architecture | codex-cli | approve |'],'tally':'Round 1 tally: 1 approve','next':'Round 2 seat layout at `HEAD`'}
    exe=[sys.executable,op/'briefgen/standing_append.py']
    gh=fixture/'bin/gh'
    save(gh,'#!'+sys.executable+'\n'+'''import json,os,sys
from pathlib import Path
a=sys.argv[1:];pr=json.loads(Path(os.environ['INPUT_PR']).read_bytes());events=Path(os.environ['GH_EVENTS'])
with events.open('a') as f:f.write(json.dumps(a)+'\\n')
assert a[:1]==['pr'] and a[2]==pr['number'] and a[a.index('-R')+1]=='the-omega-institute/trureturing'
if a[1]=='view':
    if os.environ.get('FAIL_VIEW'):sys.exit(31)
    keys=a[a.index('--json')+1].split(',')
    print(json.dumps({k:pr[k] for k in keys}))
elif a[1]=='edit':
    raw=Path(a[a.index('--body-file')+1]).read_bytes()
    Path(os.environ['CAPTURED']).write_bytes(raw)
    if os.environ.get('FAIL_EDIT'):sys.exit(32)
else:raise SystemExit(2)
''');gh.chmod(0o755)
    env=env|dict(PATH=str(gh.parent)+os.pathsep+env['PATH'],PYTHONDONTWRITEBYTECODE='1')
    # Trace the real preflight's returned body without changing the function or its result.
    code="""import os,sys
from pathlib import Path
sys.path.insert(0,sys.argv[1])
from landing import Landing
from common import entry
def trace(frame,event,arg):
    if event=='return' and frame.f_code.co_name=='append_body' and frame.f_code.co_filename.endswith('standing-check.py') and isinstance(arg,str):
        Path(os.environ['PROPOSED']).write_bytes(arg.encode('utf-8'))
    return trace
sys.setprofile(trace)
sys.exit(entry(lambda argv:Landing().land(argv[1:]),[sys.argv[0],*sys.argv[2:]]))
"""
    cases={}
    def invoke(key,mode,prrow,curr_spec,*,votes=('approve','approve','approve'),params=None,expand=None,expected=0,capture=True):
        folder=out/key;folder.mkdir();snapshot=folder/'pr.json'
        num=prrow['url'].rsplit('/',1)[1];data={'state':'OPEN','headRefOid':prrow['headRefOid'],'body':prrow['body'],'number':num,'mergeCommit':None}
        snapshot.write_text(json.dumps(data));spec=folder/'spec.json';spec.write_text(json.dumps(curr_spec));log=folder/'calls.jsonl';edited=folder/'edit.md';proposed=folder/'proposed.md'
        child=env|dict(INPUT_PR=str(snapshot),GH_EVENTS=str(log),CAPTURED=str(edited),PROPOSED=str(proposed))|(params or {})
        args=[num,str(spec)]
        if expand is not None:args=expand(args)
        cmd=([sys.executable,'-c',code,op/'pipeline',num,'1',prrow['headRefOid'],*votes] if mode=='landing' else [*(direct if mode=='issued' else exe),*args])
        proc=subprocess.run(list(map(str,cmd)),cwd=fixture,env=child,capture_output=True,timeout=90)
        save(folder/'stdout',proc.stdout);save(folder/'stderr',proc.stderr)
        events=[json.loads(line)[1] for line in log.read_text().splitlines()] if log.exists() else []
        assert proc.returncode==expected and edited.exists()==capture,(key,proc.returncode,proc.stdout,proc.stderr,events)
        if mode=='landing' and capture:assert edited.read_bytes()==proposed.read_bytes()
        assert events.count('edit')==int(capture)
        diagnostic=proc.stderr.decode().split(None,1)[0] if proc.stderr else ''
        row=dict(exit=proc.returncode,stdout=digest(proc.stdout),diagnostic=diagnostic,calls=events,edited=digest(edited.read_bytes()) if capture else None,proposed=digest(proposed.read_bytes()) if proposed.is_file() else None)
        if expected==13 and proc.stderr.startswith(b'BRIEF_INVALID_INPUT ValueError:'):row['refusal']=proc.stderr.decode().rstrip()
        cases[key]=row
    invoke('landing-approved','landing',approved,baseline)
    invoke('landing-rejected','landing',approved,baseline,votes=('approve','reject','abstain'),expected=20)
    invoke('landing-refused','landing',uppercase,baseline,expected=13,capture=False)
    mode='issued' if direct else 'public'
    invoke('public-accepted',mode,approved,baseline)
    invoke('public-refused',mode,uppercase,baseline,expected=13,capture=False)
    invoke('public-view-failed',mode,approved,baseline,params={'FAIL_VIEW':'1'},expected=16,capture=False)
    invoke('public-edit-failed',mode,approved,baseline,params={'FAIL_EDIT':'1'},expected=16)
    invoke('no-input',mode,approved,baseline,expand=lambda args:[args[0],args[1]+'.absent'],expected=11,capture=False)
    invoke('bad-args',mode,approved,baseline,expand=lambda args:[*args,'additional'],expected=10,capture=False)
    for name,spec in [('narration',{**baseline,'rows':['Ω '*95+'all three seats decided']}),('adjudication',{**baseline,'tally':'Round 1 tally. Disagreement adjudication: the seats agree.'}),('missing-field',{'rows':[]})]:
        invoke(name,mode,approved,spec,expected=13,capture=False)
    for name,extra in [('no-layout','| round | head |\n|---|---|'),('stale','Round 2 is pending.\n'+body),('stale-merge','Merge is pending.\n'+body)]:
        invoke(name,mode,{**approved,'body':extra},baseline,expected=13,capture=False)
    invoke('empty-rows',mode,approved,{**baseline,'rows':[]})
    invoke('prior-row',mode,{**uppercase,'body':uppercase['body']+'\n| 1 | `old` | tests | codex-cli | approve |\n'},baseline)
    invoke('multiple-layout',mode,{**approved,'body':body+'\nRound 9 seat layout at `other`: final.\n'},baseline)
    invoke('literals',mode,approved,{**baseline,'next':r'Round 2 `HEAD` `HEAD` 😀 $1 \1'})
    return cases
def qualifier(host,out,pins,mode,hist):
    import ast
    out.mkdir(exist_ok=True,parents=True);rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert rev==pins[mode]
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    path=host/PROFILE;current=path.read_bytes();manual=pins['manual'];guide=(host/GUIDE).read_text()
    assert guide.count('`'+manual['command']+'`')==1 and manual['url'] in guide
    args=shlex.split(manual['command']);assert args[-2:]==['PR','SPEC.json']
    project=Path(os.environ['RUNNER_TEMP'])/('standing-'+mode);project.mkdir()
    fixture=project/'repository';op=fixture/ROOT
    direct=[str(host/Path(PROFILE).parent) if token==str(Path(PROFILE).parent) else str(host) if token=='$PWD' else token for token in args[:-2]]
    for n in ('briefgen/standing_append.py','briefgen/common.py','standing-check.py','pipeline/landing.py','pipeline/land.sh'):
        f=op/n;f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes((hist/ROOT/n).read_bytes())
    raw('git','init','--quiet',fixture);raw('git','-C',fixture,'remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
    historical=[]
    for num,expected in [('34953','b39bde282fa926ed2ac3627e9dab385780d788f3e007dcdfc19f13cacf9a5270'),('37193',None)]:
        record=json.loads(raw('gh','pr','view',num,'-R','the-omega-institute/trureturing','--json','headRefOid,state,url,body'))
        save(out/'historical'/('pr-'+num+'.json'),record);historical.append(record)
    scratch=fixture/'scratch';scratch.mkdir();profile=fixture/PROFILE
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=os.pathsep.join([str(host),str(fixture)]),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1',SCRIBE_REVIEW_REPOSITORY=str(fixture),OP_SCRATCH=str(scratch))
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch])
    def run(label,cmd=None):return exercise(out/label,fixture,op,env,cmd,*historical,selected=label!='historical')
    base=run('historical')
    for key,expected in [('landing-approved','b39bde282fa926ed2ac3627e9dab385780d788f3e007dcdfc19f13cacf9a5270'),('landing-rejected','2d6d39e7b528207115b3a110148859aef142c5e2d1dba5f8732ee197ac256bc2')]:assert base[key]['edited']==base[key]['proposed']==expected
    for file,function in [(manual['entry'],'main'),(manual['parser'],'append_body')]:
        dest=fixture/file;original=dest.read_text()
        updated=raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+file+'?ref='+manual['head']).decode()
        fn,=[n for n in ast.parse(original).body if isinstance(n,ast.FunctionDef) and n.name==function]
        old=''.join(original.splitlines(keepends=True)[fn.body[0].lineno-1:fn.end_lineno]);assert updated.count(old)==1
        dest.write_text(updated.replace(old,'    raise RuntimeError("withdrawn original '+function+'")\n'))
    profile.parent.mkdir(parents=True);profile.write_bytes(current)
    normal=run('selected',direct);public=run('stages/selected');assert base==normal==public,[(k,base[k],normal[k],public[k]) for k in base if base[k]!=normal[k] or base[k]!=public[k]]
    def control(label,cmd):
        dest=out/label;dest.mkdir(parents=True)
        target=dest/'edit.md';events=dest/'calls.jsonl';pr=out/'historical/landing-approved/pr.json';spec=out/'historical/public-accepted/spec.json'
        child=env|dict(INPUT_PR=str(pr),GH_EVENTS=str(events),CAPTURED=str(target),PROPOSED=str(dest/'proposed.md'),PATH=str(fixture/'bin')+os.pathsep+env['PATH'])
        proc=subprocess.run(list(map(str,cmd)),cwd=fixture,env=child,capture_output=True,timeout=100)
        (dest/'stdout').write_bytes(proc.stdout);(dest/'stderr').write_bytes(proc.stderr)
        names=[json.loads(l)[1] for l in events.read_text().splitlines()] if events.is_file() else []
        assert proc.returncode==2 and 'edit' not in names and not target.exists(),(label,proc.stderr,names)
        return dict(exit=proc.returncode,calls=names,edit=False)
    original_entry=[sys.executable,fixture/manual['entry']]
    try:
        path.write_text(pins['previous_profile']);profile.write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
        sample=['34953',str(out/'historical/public-accepted/spec.json')]
        rollback=control('rollback',[*direct,*sample]);refusal=control('stages/rollback',[*original_entry,*sample])
        # The landing preflight itself must reject before it can call the public updater.
        expression='import sys;sys.path.insert(0,sys.argv[1]);from landing import Landing;Landing().land(sys.argv[2:])'
        preflight=control('stages/rollback-preflight',[sys.executable,'-c',expression,op/'pipeline','34953','1',historical[0]['headRefOid'],'approve','approve','approve'])
        path.write_bytes(current);profile.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=run('restored',direct);assert restored==base
    finally:path.write_bytes(current);profile.unlink(missing_ok=True)
    info=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=rollback,public_rollback=refusal,preflight_rollback=preflight,restored=restored,normal=normal,boundary=public,owner=manual['head'],inputs={n:sha((host/n).read_bytes()) for n in (PROFILE,GUIDE)},system=platform.system(),arch=platform.machine())
    save(out/'result.json',info);verify_one(info,out);shutil.rmtree(project);return info
def verify_one(info,out):
    assert len(info['normal'])==19 and info['normal']==info['boundary']==info['restored'] and info['rolled']!=info['selected']
    for phase in ('historical','selected','stages/selected','restored'):
        for k,row in info['normal'].items():
            f=out/phase/k;assert sha((f/'stdout').read_bytes())==row['stdout']
            e=(f/'stderr').read_bytes();assert (e.split(None,1)[0].decode() if e else '')==row['diagnostic']
            for name,key in [('edit.md','edited'),('proposed.md','proposed')]:
                assert (sha((f/name).read_bytes()) if (f/name).is_file() else None)==row[key]
            assert len(row['calls'])==(len((f/'calls.jsonl').read_text().splitlines()) if (f/'calls.jsonl').exists() else 0)
    assert info['normal']['landing-approved']['exit']==0 and info['normal']['landing-rejected']['exit']==20 and info['normal']['landing-refused']['exit']==13
    for phase,key in [('rollback','rollback'),('stages/rollback','public_rollback'),('stages/rollback-preflight','preflight_rollback')]:
        assert (out/phase/'stderr').is_file() and info[key]['exit']==2 and not info[key]['edit'] and 'edit' not in info[key]['calls']
def verify_evidence(info,path):
    joint=js(path/'joint/result.json');assert info['mode']=='normal' and joint['mode']=='joint' and info['inputs'][PROFILE]==joint['inputs'][PROFILE]
    for item,folder in [(info,path),(joint,path/'joint')]:verify_one(item,folder)
def main():
    host,joint,binding,out=(Path(s).resolve() for s in sys.argv[1:]);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        hist=legacy(Path(tmp),pins);first=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(first,out)
if __name__=='__main__':main()
