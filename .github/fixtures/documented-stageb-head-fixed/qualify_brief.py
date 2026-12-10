"""Exercise the issued Stage B implementation head through the mirror-chain guard."""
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

PROFILE="Meta/stage-b-head/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-stage-b-head"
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

PR=21369
HEAD='81ee1c2b0e268e0d57f55e7b5e2f9816dea47007'
CASES=('success','refuted','target-fallback','default-I','different-header','bad-issue','bad-settlement','bad-dossier','bad-gid','missing-spec')
CHAIN_CASES=('success','empty','existing')
CHAIN="""import ast,runpy,sys
from pathlib import Path
source,lane,tree=sys.argv[1:]
scope=runpy.run_path(source)
chain=scope['Chain'](lane,tree)
nodes=ast.parse(Path(source).read_text())
function,=[v for v in ast.walk(nodes) if isinstance(v,ast.FunctionDef) and v.name=='from_mirror']
start,=[i for i,v in enumerate(function.body) if isinstance(v,ast.Assign) and ast.unparse(v.targets[0])=='seat']
chosen=function.body[start:start+4]
assert [ast.unparse(v.targets[0]) for v in chosen[:2]]==['seat','head']
assert isinstance(chosen[2], ast.If) and "briefgen/implb_head.py" in ast.unparse(chosen[2])
assert 'stageB.filled.md' in ast.unparse(chosen[3])
exec(compile(ast.Module(body=chosen,type_ignores=[]),source,'exec'),scope|{'self':chain})
"""
def prepare(host):
    _,spec,_,_,_=repository_case(host)
    dossier=(host/DOSSIER).read_bytes()
    assert b'#21288' in dossier and 'This existence statement is proved' in spec['target_md']
    module=spec['module']+'.lean'
    lean=(host/module).read_bytes()
    assert lean==raw('git','show','HEAD:'+module,cwd=host) and b'   generality: I' in lean
    pr=json.loads(raw('gh','pr','view',PR,'-R','the-omega-institute/trureturing','--json','title,headRefName,headRefOid,url'))
    assert pr['headRefOid']==HEAD
    target='Preregistered issue **#21288**. Settlement: **Proved**. `'+DOSSIER+'`.\n'+spec['target_md']
    return spec|dict(title=pr['title'],branch=pr['headRefName'],target_md=target),lean,dossier,pr
def execute(cmd,env,fixture,host,source,lean,rest,key,out,chain=False):
    if fixture.exists():shutil.rmtree(fixture)
    briefs=fixture/'briefs';briefs.mkdir(parents=True)
    lanes=fixture/'lanes';lanes.mkdir()
    tree=fixture/'worktree';tree.mkdir()
    lane=source['lane']
    spec=source|dict(worktree=str(tree))
    module=tree/(spec['module']+'.lean')
    module.parent.mkdir(parents=True);module.write_bytes(lean)
    spec['target_md']+='\n`generality: G`\n**Library note.** One note for global ZZ gates, with the cited DOI.'
    if key=='target-fallback':module.unlink()
    if key=='default-I':
        module.unlink();spec['target_md']=spec['target_md'].replace('`generality: G`','')
    if key=='different-header':module.write_bytes(lean.replace(b'   generality: I',b'   generality: E',1))
    if key=='refuted':spec['target_md']=spec['target_md'].replace('Settlement: **Proved**','Settlement: **Refuted**')
    if key=='bad-issue':spec['target_md']=spec['target_md'].replace('issue **#','ticket **#')
    if key=='bad-settlement':spec['target_md']=spec['target_md'].replace('Settlement: **','Outcome: **')
    if key=='bad-dossier':spec['target_md']=spec['target_md'].replace('`Problems/','`Notes/')
    if key=='bad-gid':spec['gid']='D5/Other.result'
    inp=lanes/(lane+'.json')
    if key!='missing-spec':save(inp,spec)
    (lanes/(lane+'.target.md')).write_text(spec['target_md'])
    (briefs/('impl-op-w1-'+lane+'.stageB.filled.md')).write_bytes(rest)
    seat='implb-'+lane+'-r1'
    head=briefs/(seat+'.head.md');final=briefs/(seat+'.md')
    if key=='existing' or not chain:head.write_text('Existing reviewed head Ω\n')
    elif key=='empty':head.write_bytes(b'')
    final.write_text('Existing joined brief\n')
    paths=dict(head=head,joined=final)
    before={k:sha(f.read_bytes()) for k,f in paths.items() if f.is_file()}
    command=[*cmd,lane,tree] if chain else [*cmd,lane]
    child=env|dict(OP_SCRATCH=str(fixture),OP_PROVENANCE_MD='Reader: '+source['branch']+' {{literal}} Ω')
    proc=subprocess.run(list(map(str,command)),cwd=host,env=child,capture_output=True,timeout=120)
    out.mkdir(exist_ok=True,parents=True);(out/'stdout').write_bytes(proc.stdout);(out/'stderr').write_bytes(proc.stderr)
    files={}
    for k,f in paths.items():
        if f.is_file():
            data=f.read_bytes();(out/(k+'.md')).write_bytes(data);files[k]=sha(data)
    return dict(exit=proc.returncode,stdout=sha(proc.stdout),diagnostic=proc.stderr.split(None,1)[0].decode() if proc.stderr else '',files=files,before=before)
def qualifier(host,out,pins,mode,hist):
    out.mkdir(exist_ok=True,parents=True)
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    path=host/PROFILE;current=path.read_bytes();manual=pins['manual'];guide=(host/GUIDE).read_text()
    assert manual['url'] in guide and guide.count('`'+manual['command']+'`')==1
    args=shlex.split(manual['command']);assert args[-1]=='LANE'
    direct=[str(host) if s=='$PWD' else s for s in args[:-1]]
    project=Path(os.environ['RUNNER_TEMP'])/('stage-b-head-'+mode);project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch])
    spec,lean,dossier,pr=prepare(host)
    (out/'source-brief.md').write_bytes(dossier)
    save(out/'historical/input.json',dict(pr=pr,module=spec['module'],lean=sha(lean),dossier=sha(dossier),target=spec['target_md']))
    script=hist/manual['entry'];old=[sys.executable,script]
    helper=project/'chain.py';helper.write_text(CHAIN)
    chain=[sys.executable,helper,hist/ROOT/'chains/runtime.py']
    def phase(label,command,child,keys=CASES,chain_call=False):
        return {key:execute(command,child,project/'fixture',host,spec,lean,dossier,key,out/label/key,chain_call) for key in keys}
    base=phase('historical',old,env)
    before=phase('stages/original',chain,env,CHAIN_CASES,True)
    assert before['success']['files']['head']==base['success']['files']['head']
    assert before['success']['files']==before['empty']['files'] and before['existing']['files']['head']==before['existing']['before']['head']
    assert all(before[k]['exit']==0 for k in CHAIN_CASES)
    assert all(base[k]['exit']==0 for k in CASES[:5])
    assert all(base[k]['exit']==13 for k in CASES[5:-1]) and base['missing-spec']['exit']==11
    assert all(base[k]['files']==base[k]['before'] for k in CASES[5:])
    src=hist/'tools';offline=hist/'removed-tools';src.rename(offline)
    try:
        selected_cases=phase('selected',direct,env)
        assert selected_cases==base,[(k,selected_cases[k],base[k]) for k in CASES if selected_cases[k]!=base[k]]
        path.write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
        rollback=phase('rollback',direct,env,('success',))['success']
        assert rollback['exit']==2 and rollback['before']==rollback['files']
        path.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=phase('restored',direct,env,('success',))['success'];assert restored==base['success']
    finally:path.write_bytes(current);offline.rename(src)
    new=raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+manual['entry']+'?ref='+manual['head'])
    original=script.read_bytes();_,body=original.split(b'\n',1);assert new.endswith(body)
    installed=hist/PROFILE;installed.parent.mkdir(exist_ok=True,parents=True);installed.write_bytes(current)
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    try:
        script.write_bytes(new[:-len(body)]+b'raise RuntimeError("historical Stage B head withdrawn")\n')
        after=phase('stages/selected',chain,child,CHAIN_CASES,True);assert after==before
        installed.write_text(pins['previous_profile'])
        public=phase('stages/rollback',old,child,('success',))['success'];assert public['exit']==2 and public['before']==public['files']
        installed.write_bytes(current);assert phase('stages/restored',chain,child,CHAIN_CASES,True)==after
    finally:script.write_bytes(original);installed.unlink()
    rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert rev==pins[mode]
    info=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=rollback,restored=restored,normal=selected_cases,
              public_rollback=public,boundary=after,owner=manual['head'],source=sha(dossier),
              inputs={n:sha((host/n).read_bytes()) for n in (PROFILE,GUIDE)},system=platform.system(),arch=platform.machine())
    save(out/'result.json',info);verify_one(info,out);shutil.rmtree(project);return info
def verify_one(info,folder):
    assert set(info['normal'])==set(CASES) and set(info['boundary'])==set(CHAIN_CASES)
    meta=js(folder/'historical/input.json');assert meta['pr']['headRefOid']==HEAD and meta['pr']['url'].endswith('/pull/'+str(PR))
    assert sha((folder/'source-brief.md').read_bytes())==meta['dossier']==info['source'] and len(meta['lean'])==64
    def check(path,row):
        assert {p.stem:sha(p.read_bytes()) for p in path.glob('*.md')}==row['files']
        data=(path/'stdout').read_bytes() if (path/'stdout').exists() else b''
        error=(path/'stderr').read_bytes() if (path/'stderr').exists() else b''
        assert sha(data)==row['stdout'] and (error.split(None,1)[0].decode() if error else '')==row['diagnostic']
    for phase in ('historical','selected'):
        for key,row in info['normal'].items():check(folder/phase/key,row)
    for phase in ('stages/original','stages/selected','stages/restored'):
        for key,row in info['boundary'].items():
            case=folder/phase/key;check(case,row)
            assert (case/'joined.md').read_bytes()==(case/'head.md').read_bytes()+(folder/'source-brief.md').read_bytes()
    assert info['restored']==info['normal']['success']
    for key in ('rollback','public_rollback'):assert info[key]['exit']==2 and info[key]['before']==info[key]['files']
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
