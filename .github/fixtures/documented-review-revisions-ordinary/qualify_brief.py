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

PROFILE="Meta/review-revisions/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-review-revisions"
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





PR='42564'
HEAD='7795b2a456ad2c135382aba46555405545ef6daf'
BASE='0046989283a3971be86c95bb9f6a689c6e27bc0f'
BRANCH='feature/documented-brief-door-base-fixed-7795b2a456'
CASES=('real','duplicate','missing-later','missing-goal','bad-revisions','crlf','same-marker','literal')
OUTER=('pipeline','codex3','wrong-round')

def comparison_tree(project,env):
    tree=project/'comparison'
    raw('git','init','--quiet',tree)
    raw('git','-C',tree,'remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
    raw('git','-C',tree,'fetch','--quiet','--no-tags','--depth=2','--filter=blob:none','origin',HEAD,env=env)
    raw('git','-C',tree,'update-ref','HEAD',HEAD)
    assert raw('git','-C',tree,'rev-parse','HEAD^').decode().strip()==BASE
    raw('git','-C',tree,'update-ref','refs/remotes/origin/dev',BASE)
    differences=raw('git','-C',tree,'diff','--name-status','origin/dev...HEAD').decode().strip()
    pr=json.loads(raw('gh','pr','view',PR,'-R','the-omega-institute/trureturing','--json','headRefOid,title',env=env))
    assert pr['headRefOid']==HEAD and len(differences.splitlines())==3
    return tree,dict(head=HEAD,base=BASE,title=pr['title'],files=differences)


def outer(cmd,child,fixture,cwd,tree,raw_target,key,dest):
    if fixture.exists():shutil.rmtree(fixture)
    scratch=fixture/'scratch';briefs=scratch/'briefs';briefs.mkdir(parents=True)
    (briefs/'goal-artifact.yaml').write_text('GoalArtifact:\n  revisions:\n  - current case\n')
    target=fixture/'lane-target.md';target.write_text(raw_target)
    args=['sample',PR,BRANCH,str(tree),'implementation envelope λ',str(target),'quality']
    if key=='architecture':args[-1]='architecture'
    if key=='bad-seat':args[-1]='tests'
    if key=='missing':target.unlink()
    if key=='literal':target.write_text('\r\n\t__HEAD__ β 🦋\r__ROLE__\n')
    if key=='relative':
        args[3]=os.path.relpath(tree,cwd);args[5]=os.path.relpath(target,cwd)
    if key in OUTER:
        args.insert(0,'--pipeline' if key=='pipeline' else '--codex3')
        if key!='pipeline':args[-1]='2' if key=='codex3' else '0'
    p=subprocess.run([*cmd,*args],cwd=cwd,env=child|dict(OP_SCRATCH=str(scratch),OP_NAME_PREFIX='review-'),capture_output=True,timeout=120)
    dest.mkdir(parents=True)
    (dest/'stdout').write_bytes(p.stdout);(dest/'stderr').write_bytes(p.stderr)
    files={}
    for f in sorted(briefs.glob('review-*.md')):
        shutil.copyfile(f,dest/f.name);files[f.name]=sha(f.read_bytes())
    return dict(exit=p.returncode,stdout=sha(p.stdout),diagnostic=p.stderr.split(None,1)[0].decode() if p.stderr else '',files=files)


def execute(cmd,env,fixture,cwd,original,key,dest):
    if fixture.exists():shutil.rmtree(fixture)
    scratch=fixture/'scratch';briefs=scratch/'briefs';briefs.mkdir(parents=True)
    goal=briefs/'goal-artifact.yaml';goal.write_text('GoalArtifact:\n  revisions:\n    - verify δ __PR__\n  additional: true\n')
    names=list(original)
    for name,value in original.items():(briefs/name).write_bytes(value)
    if key=='duplicate':names.append(names[0])
    if key=='missing-later':(briefs/names[2]).unlink()
    if key=='missing-goal':goal.unlink()
    if key=='bad-revisions':goal.write_text('no revisions\n')
    if key=='crlf':goal.write_bytes(b'GoalArtifact:\r\n  revisions:\r    - marker\r')
    if key=='same-marker':(briefs/names[0]).write_text('\nrevisions: []\nline\nrevisions: []\n')
    if key=='literal':goal.write_text('  revisions: [$1, λ, __ROLE__]\n')
    p=subprocess.run([*cmd,*[str(briefs/name) for name in names]],cwd=cwd,env=env|dict(OP_SCRATCH=str(scratch),OP_NAME_PREFIX='review-'),capture_output=True)
    dest.mkdir(parents=True);(dest/'stdout').write_bytes(p.stdout);(dest/'stderr').write_bytes(p.stderr)
    by={}
    for file in sorted(briefs.glob('review-*.md')):
        by[file.name]=sha(file.read_bytes());shutil.copyfile(file,dest/file.name)
    return dict(exit=p.returncode,stdout=sha(p.stdout),diagnostic=p.stderr.split(None,1)[0].decode() if p.stderr else '',files=by)

def guide_cmd(host,name,command,args):
    guide=(host/GUIDE).read_text();call,=re.findall(r'`(mise -C Meta/'+name+r' [^`\n]+ trureturing-scribe '+command+r') '+re.escape(args)+r'`',guide)
    return [str(host) if s=='$PWD' else s for s in shlex.split(call)]

def qualifier(host,out,pins,mode,hist):
    out.mkdir(parents=True,exist_ok=True);profile=host/PROFILE;current=profile.read_bytes()
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    direct=guide_cmd(host,'review-revisions','apply-review-revisions','BRIEF [BRIEF ...]')
    render=guide_cmd(host,'review-briefs','review-briefs','LANE PR BRANCH WORKTREE IMPL_ENVELOPE TARGET_FILE NYXID_SEAT')
    manual=pins['manual'];assert manual['url'] in (host/GUIDE).read_text()
    project=Path(os.environ['RUNNER_TEMP'])/('review-revisions-'+mode);project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch]);tree,binding=comparison_tree(project,env)
    raw_target=repository_case(host)[1]['target_md'];(out/'source-brief.md').write_text(raw_target)
    tmp=project/'rendered';tmp.mkdir();target=tmp/'target.md';target.write_text(raw_target)
    raw(*render,'sample',PR,BRANCH,tree,'implementation envelope λ',target,'quality',cwd=host,env=env|dict(OP_SCRATCH=str(tmp)))
    source={f.name:f.read_bytes() for f in sorted((tmp/'briefs').glob('review-*.md'))}
    assert len(source)==3 and all(binding['title'].encode() in v for v in source.values())
    old=[sys.executable,str(hist/manual['entry'])];public=[sys.executable,str(hist/ROOT/'gen_review.py')]
    fixture=project/'fixture'
    def phase(label,cmd,child,keys=CASES):return {k:execute(cmd,child,fixture,host,source,k,out/label/k) for k in keys}
    def boundary(label,child):return {k:outer(public,child,fixture,host,tree,raw_target,k,out/'stages'/label/k) for k in OUTER}
    baseline=phase('historical',old,env);before=boundary('original',env)
    assert baseline['real']['exit']==0 and baseline['missing-later']['exit']==11 and baseline['bad-revisions']['exit']==13
    assert before['pipeline']['exit']==before['codex3']['exit']==0 and len(before['codex3']['files'])==6 and before['wrong-round']['exit']==13
    source_hashes={k:sha(v) for k,v in source.items()}
    archive=hist/'tools';offline=hist/'offline-archive';archive.rename(offline)
    try:
        now=phase('selected',direct,env);assert now==baseline
        profile.write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
        rollback=phase('rollback',direct,env,['real'])['real'];assert rollback['exit']==2 and rollback['files']==source_hashes
        profile.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=phase('restored',direct,env,['real'])['real'];assert restored==now['real']
    finally:
        profile.write_bytes(current);offline.rename(archive)
    def receive(revision,path):return raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+path+'?ref='+revision)
    script=hist/manual['script'];original=script.read_bytes();wrapped=receive(manual['head'],manual['script'])
    assert wrapped.replace(manual['selected'].encode(),manual['original'].encode())==receive(manual['base'],manual['script'])==original
    renderer=hist/ROOT/'gen_review.py';original_renderer=renderer.read_bytes()
    fixes=hist/manual['entry'];hidden=fixes.with_suffix('.offline')
    inherited='Meta/review-briefs/mise.toml'
    for path in (PROFILE,inherited):
        dest=hist/path;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes((host/path).read_bytes())
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    try:
        script.write_bytes(wrapped);renderer.write_bytes(receive(manual['base'],ROOT+'gen_review.py'));fixes.rename(hidden)
        observed=boundary('selected',child);assert observed==before
        (hist/PROFILE).write_text(pins['previous_profile'])
        public_rollback=outer(public,child,fixture,host,tree,raw_target,'pipeline',out/'stages/rollback/pipeline')
        assert public_rollback['exit']==2 and len(public_rollback['files'])==3
        (hist/PROFILE).write_bytes(current)
        recovered=outer(public,child,fixture,host,tree,raw_target,'pipeline',out/'stages/restored/pipeline')
        assert recovered==before['pipeline']
    finally:
        script.write_bytes(original);renderer.write_bytes(original_renderer)
        if hidden.exists():hidden.rename(fixes)
        for path in (PROFILE,inherited):(hist/path).unlink()
    revision=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert revision==pins[mode]
    result=dict(revision=revision,mode=mode,selected=selected,rolled=rolled,rollback=rollback,restored=restored,normal=now,public_rollback=public_rollback,boundary=observed,comparison=binding,owner=manual['head'],source=sha(raw_target.encode()),source_briefs=source_hashes,inputs={p:sha((host/p).read_bytes()) for p in (PROFILE,inherited,GUIDE)},system=platform.system(),arch=platform.machine())
    save(out/'result.json',result);shutil.rmtree(project);return result

def verify_evidence(info,path):
    empty=sha(b'')
    for mode in ('normal','joint'):
        folder=path if mode=='normal' else path/'joint';item=info if mode=='normal' else js(folder/'result.json')
        assert item['mode']==mode and info['inputs'][PROFILE]==item['inputs'][PROFILE] and item['rolled']!=item['selected']
        assert sha((folder/'source-brief.md').read_bytes())==item['source'] and set(item['normal'])==set(CASES)
        assert item['comparison']['head']==HEAD and item['comparison']['base']==BASE
        def check(d,entry):
            assert {p.name:sha(p.read_bytes()) for p in d.glob('*.md')}==entry['files']
            out=d/'stdout';err=d/'stderr'
            assert (sha(out.read_bytes()) if out.exists() else empty)==entry['stdout']
            assert (err.read_bytes().split(None,1)[0].decode() if err.exists() and err.stat().st_size else '')==entry['diagnostic']
        for name,row in item['normal'].items():
            for phase in ('historical','selected'):check(folder/phase/name,row)
        for name,row in item['boundary'].items():
            for phase in ('original','selected'):check(folder/'stages'/phase/name,row)
        assert item['restored']==item['normal']['real'] and item['rollback']['exit']==item['public_rollback']['exit']==2
        assert item['rollback']['files']==item['source_briefs'] and len(item['public_rollback']['files'])==3
        for phase,key,row in [('rollback','real',item['rollback']),('restored','real',item['restored']),('stages/rollback','pipeline',item['public_rollback']),('stages/restored','pipeline',item['boundary']['pipeline'])]:
            check(folder/phase/key,row)


def main():
    host,joint,binding,out=map(lambda v:Path(v).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins);row=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(row,out)
if __name__=='__main__':main()
