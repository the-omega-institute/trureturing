"""Replay the documented Stage A command on a host checkout and its aggregate-free counterpart."""
import hashlib
import importlib.util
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
import tomllib

PROFILE="Meta/mirror-findings/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-mirror-findings"
SCRIPT="tools/scripts/agent/openproblem/gen_stage_briefs.py"
ROOT="tools/scripts/agent/openproblem/"
def sha(data):return hashlib.sha256(data).hexdigest()
def raw(*args,cwd=None,env=None):return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def js(p):return json.loads(p.read_bytes())
def save(p,v):p.parent.mkdir(exist_ok=True,parents=True);p.write_text(json.dumps(v,indent=2)+'\n')
def files_digest(source,files):return {name:sha((source/name).read_bytes()) for name in sorted(files) if (source/name).is_file()}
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
DOSSIER="Problems/bassler-heinrich-kliesch-2024-global-zz-gate-time-bound.md"
def repository_case(host):
    content=(host/DOSSIER).read_bytes()
    assert content==raw("git","show","HEAD:"+DOSSIER,cwd=host)
    text=content.decode()
    title,=re.findall(r"^# (.+)$",text,re.M)
    gid,=re.findall(r"^  - (D5/[^\n]+\.result)$",text,re.M)
    problem=text.split("## Problem\n",1)[1].split("\n## Motivation",1)[0].strip()
    module=gid.rsplit(".",1)[0]
    assert (host/(module+".lean")).is_file() and (host/("Golden/Frozen/state/"+module+".lean.json")).is_file()
    values=dict(lane="global-zz-gates",title=title,module=module,gid=gid,target_md=problem,
        worktree=str(host),branch="fixture/global-zz-gates",commit_subject=title)
    return ("repository-dossier",values,b"GoalArtifact:\n  from: "+DOSSIER.encode()+b"\n",{},["scratch","spec.json"])



from hashlib import sha256
def examples(real,verdict):
    key=b'<<MIRROR_FIXES>>'
    j=lambda d:json.dumps(d,ensure_ascii=False).encode()
    yes=j(dict(conclusion=dict(verdict='approve')))
    detail={'verdict':'reject','blocking_findings':[{'file_line':'Foo:2','claim':'β','fix':'🐜'},'short',None,3,[False,True],{'file_line':None}],'advisory_findings':['hello',{'β':'🚀','é':[1,None,False]},0]}
    def c(name,result,source=None):return name,real if source is None else source,result,['scratch','sample','mirror.json'],{}
    return [c('dossier',j(verdict)),c('approved',yes),c('flat',j(detail)),c('empty-conclusion',j(dict(conclusion={},**detail))),c('advisory',j({'verdict':'approve','advisory_findings':['µ','tab\t\n'] })),
      c('number-format',b'{"verdict":true,"blocking_findings":[-0,1.00,-0.0,1e16,1e15,0.00001,1e-7,1e309],"advisory_findings":[1.00,1e-5,1e309]}'),
      c('python-fields',j({'blocking_findings':[{'file_line':False,'claim':{'x':[None,'a"b',"'"]},'fix':2}]})),
      c('escaped',j({'advisory_findings':[{'nested':['<\\>','\\','\x00','\n','\r','\t','\b','\f','"','\u2028']},True,None]})),
      c('string-findings',j({'verdict':'revise','blocking_findings':'🥳析','advisory_findings':'λx'})),
      c('key-findings',j({'verdict':'revise','blocking_findings':{'first':0,'next':1},'advisory_findings':{'z':None}})),
      c('null',j({})),c('bad-root',j([])),c('invalid-result',b'{'),c('duplicate-object-keys',b'{"advisory_findings":[{"x":2,"x":4}]}'),
      c('bad-conclusion',j({'conclusion':['x']})),c('bad-list',j({'blocking_findings':5})),c('invalid-utf8',b'\xff'),c('bad-brief-utf8',yes,b'\xff'),
      c('two-markers',yes,key+key),c('no-marker',yes,b'other'),c('crlf',yes,b'\xef\xbb\xbf'+key+b'\r\n'),
      ('missing-result',real,None,['scratch','sample','mirror.json'],{}),('missing-brief',None,yes,['scratch','sample','mirror.json'],{}),
      ('bad-scratch',real,yes,['absent','sample','mirror.json'],{}),('arity',real,yes,[],{}),('bad-prefix',real,yes,['scratch','sample','mirror.json'],{'OP_NAME_PREFIX':'/no'})]
def replay(cmd,root,item,base,record=None,checkout=None):
    key,text,result,args,extra=item
    briefs=root/'scratch/briefs';briefs.mkdir(exist_ok=True,parents=True)
    src=briefs/'impl-op-w1-sample.stageB.md';dest=briefs/'impl-op-w1-sample.stageB.filled.md';mirror=root/'mirror.json'
    for p,data in [(src,text),(dest,b'unchanged output\n'),(mirror,result)]:
        if data is None:p.unlink(missing_ok=True)
        else:p.write_bytes(data)
    if checkout is not None and len(args)==3:
        args=[str(root/args[0]),args[1],str(root/args[2])]
    p=subprocess.run([*cmd,*args],cwd=checkout or root,env=base|extra,capture_output=True)
    if record:
        record.mkdir(parents=True,exist_ok=True);(record/'stdout').write_bytes(p.stdout);(record/'stderr').write_bytes(p.stderr);(record/'filled.md').write_bytes(dest.read_bytes())
    return dict(exit=p.returncode,stdout=p.stdout.decode(),diagnostic=p.stderr.split(None,1)[0].decode() if p.stderr else '',output=sha256(dest.read_bytes()).hexdigest())

INHERITED=('Meta/lane-brief/mise.toml','Meta/stage-brief-split/mise.toml','Meta/brief-door-base/mise.toml','Meta/staged-preparation/mise.toml')
def source_brief(host,env,out):
    _,real,goal,_,_=repository_case(host)
    scratch=Path(env['RUNNER_TEMP'])/('mirror-findings-source-'+out.parent.name+'-'+out.name)
    (scratch/'briefs').mkdir(parents=True);(scratch/'lanes').mkdir();real['lane']='sample'
    (scratch/'briefs/goal-artifact.yaml').write_bytes(goal);(scratch/'lanes/sample.json').write_text(json.dumps(real))
    caller,=re.findall(r'`(mise -C Meta/staged-preparation [^`\n]+ trureturing-scribe prepare-stage-briefs) LANE NYXID_SEAT`',(host/GUIDE).read_text())
    cmd=[str(host) if token=='$PWD' else token for token in shlex.split(caller)]
    raw(*cmd,'sample','quality',cwd=host,env=env|dict(OP_SCRATCH=str(scratch)))
    path=scratch/'briefs/impl-op-w1-sample.stageB.md';text=path.read_bytes()
    assert b'<<MIRROR_FIXES>>' in text and real['gid'].encode() in text
    (out/'source-brief.md').write_bytes(text);shutil.rmtree(scratch)
    return text
def prepare(hist,host,env,out,pins,real):
    manual=pins['manual'];entry=hist/manual['entry'];stage=hist/manual['script'];original=entry.read_bytes();archived=stage.read_bytes()
    def script(ref):return raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+manual['script']+'?ref='+ref)
    selected,prior=script(manual['head']),script(manual['base'])
    assert selected.replace(manual['selected'].encode(),manual['original'].encode())==prior
    sys.path.insert(0,str(entry.parent/'briefgen'))
    import selftest
    def execute(label):
        fixture=Path(env['RUNNER_TEMP'])/('mirror-finding-stage-'+out.parent.name)
        if fixture.exists():shutil.rmtree(fixture)
        child=selftest.prepare(fixture)
        (fixture/'scratch/briefs/impl-op-w1-sample.stageB.md').write_bytes(real)
        data=json.loads((fixture/'scratch/lanes/sample.json').read_bytes())
        _,dossier,_,_,_=repository_case(host);data['target_md']=dossier['target_md']
        (fixture/'scratch/lanes/sample.json').write_text(json.dumps(data))
        child.update({k:v for k,v in env.items() if k.startswith('MISE_')})
        child.update(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent),PYTHONDONTWRITEBYTECODE='1',REGEN='0')
        dest=out/label;dest.mkdir(parents=True)
        cmd=[sys.executable,str(entry),'--prepare','sample','quality','a'*24]
        p=subprocess.run(cmd,cwd=hist,env=child,capture_output=True,timeout=240)
        (dest/'stdout').write_bytes(p.stdout);(dest/'stderr').write_bytes(p.stderr)
        f=fixture/'scratch/briefs/impl-op-w1-sample.stageB.filled.md'
        if f.exists():shutil.copyfile(f,dest/'filled.md')
        row=dict(exit=p.returncode,stdout=sha(p.stdout),output=sha(f.read_bytes()) if f.exists() else None)
        if not p.returncode:assert data['target_md'] in f.read_text() and 'Pre-freeze review identity' in f.read_text()
        shutil.rmtree(fixture);return row
    try:
        baseline=execute('historical');assert baseline['exit']==0
        # The parent door profile, shared selector and SCM entry are the genuine version used by this dispatcher.
        common=entry.parent/'briefgen/common.sh';oldcommon=common.read_bytes()
        path=common.relative_to(hist).as_posix()
        common.write_bytes(raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+path+'?ref='+manual['head']))
        for name in ['Meta/brief-door-base/mise.toml',PROFILE]:
            dest=hist/name;dest.parent.mkdir(parents=True,exist_ok=True)
        (hist/'Meta/brief-door-base/mise.toml').write_bytes((host/'Meta/brief-door-base/mise.toml').read_bytes())
        stage.write_bytes(selected)
        assert execute('previous-host')==baseline
        (hist/PROFILE).write_bytes((host/PROFILE).read_bytes())
        assert execute('selected')==baseline
        marker=b'def legacy(argv):\n';assert original.count(marker)==1
        entry.write_bytes(original.replace(marker,marker+b"    raise AssertionError('Python mirror-findings fallback was called')\n"))
        assert execute('withdrawn')==baseline
        (hist/PROFILE).write_text(pins['previous_profile'])
        rolled=execute('rollback');assert rolled['exit']==3 and rolled['output'] is None
        (hist/PROFILE).write_bytes((host/PROFILE).read_bytes());assert execute('restored')==baseline
    finally:
        entry.write_bytes(original);stage.write_bytes(archived)
        if 'oldcommon' in locals():common.write_bytes(oldcommon)
        for name in ['Meta/brief-door-base/mise.toml',PROFILE]:(hist/name).unlink(missing_ok=True)
    return dict(reference=baseline,rollback=rolled,source=manual['head'])
def qualifier(host,out,pins,mode,hist):
    out.mkdir(parents=True,exist_ok=True);p=host/PROFILE;current=p.read_bytes();guide=(host/GUIDE).read_text()
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    call,=re.findall(r'`(mise -C Meta/mirror-findings [^`\n]+ trureturing-scribe fill-mirror-fixes) SCRATCH LANE RESULT\.json`',guide)
    cmd=[str(host) if s=='$PWD' else s for s in shlex.split(call)];assert pins['manual']['url'] in guide
    session=Path(os.environ['RUNNER_TEMP'])/('findings-session-'+mode);session.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(session/'data'),MISE_CACHE_DIR=str(session/'cache'),MISE_STATE_DIR=str(session/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()];identity=program(host,env,pins['release']['platforms'][arch])
    real=source_brief(host,env,out);entry=hist/pins['manual']['entry']
    verdict=js(entry.parent/'briefgen/testdata/input.json')['mirror'];cases=examples(real,verdict)
    fixture=session/'fixture';fixture.mkdir()
    def phase(key,command,items):
        return {i[0]:replay(command,fixture,i,env,out/key/i[0],checkout=host) for i in items}
    baseline=phase('historical',[sys.executable,str(entry)],cases)
    now=phase('selected',cmd,cases);assert baseline==now and len(now)==26 and now['dossier']['exit']==0
    stages=prepare(hist,host,env,out/'stages',pins,real)
    try:
        p.write_text(pins['previous_profile']);before=program(host,env,pins['rollback_identity'][arch])
        rolled=phase('rollback',cmd,cases[:1])['dossier'];assert rolled['exit']==2 and rolled['output']==sha(b'unchanged output\n')
    finally:p.write_bytes(current)
    assert program(host,env,pins['release']['platforms'][arch])==identity
    restored=phase('restored',cmd,cases[:1])['dossier'];assert restored==now['dossier']
    revision=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert revision==pins[mode]
    data=dict(revision=revision,mode=mode,selected=identity,rolled=before,rollback=rolled,restored=restored,normal=now,staged=stages,source=sha(real),
        inputs={k:sha((host/k).read_bytes()) for k in [PROFILE,GUIDE,*INHERITED]},system=platform.system(),arch=platform.machine())
    save(out/'result.json',data);shutil.rmtree(session);return data
def verify_evidence(info,path):
    for mode in ('normal','joint'):
        folder=path if mode=='normal' else path/'joint';item=info if mode=='normal' else js(folder/'result.json')
        assert item['mode']==mode and info['inputs'][PROFILE]==item['inputs'][PROFILE] and item['rolled']!=item['selected']
        assert sha((folder/'source-brief.md').read_bytes())==item['source'] and len(item['normal'])==26
        def raw_result(d,result):
            assert sha((d/'filled.md').read_bytes())==result['output'] and (d/'stdout').read_text()==result['stdout']
            err=(d/'stderr').read_bytes();assert (err.split(None,1)[0].decode() if err else '')==result['diagnostic']
        for name,row in item['normal'].items():
            for phase in ['historical','selected']: raw_result(folder/phase/name,row)
        assert item['restored']==item['normal']['dossier'] and item['rollback']['exit']==2
        raw_result(folder/'restored/dossier',item['restored']);raw_result(folder/'rollback/dossier',item['rollback'])
        for label in ['historical','previous-host','selected','withdrawn','rollback','restored']:
            stage=item['staged']['rollback' if label=='rollback' else 'reference'];d=folder/'stages'/label
            assert sha((d/'stdout').read_bytes())==stage['stdout']
            file=d/'filled.md';assert (sha(file.read_bytes()) if file.exists() else None)==stage['output']
            assert stage['exit']==(3 if label=='rollback' else 0)
def main():
    host,joint,binding,out=map(lambda v:Path(v).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins);row=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(row,out)
if __name__=='__main__':main()
