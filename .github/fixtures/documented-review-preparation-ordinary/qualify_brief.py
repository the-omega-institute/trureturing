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

PROFILE="Meta/review-preparation/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-review-preparation"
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
CASES=('architecture','quality','missing','bad-seat','literal','relative','blocks','invalid-block','no-goal','bad-goal')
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

def execute(cmd,child,fixture,cwd,tree,raw_target,key,dest):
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
    if key in ('blocks','invalid-block'):
        for n in ('review-oprc-clarification','review-verdict-use-block','review-trigger-fields-block','review-readonly-block'):
            (briefs/(n+'.md')).write_bytes(('\nSession Ω '+n+'\r\n').encode())
        if key=='invalid-block': (briefs/'review-readonly-block.md').write_bytes(b'\xff')
    if key=='no-goal': (briefs/'goal-artifact.yaml').unlink()
    if key=='bad-goal': (briefs/'goal-artifact.yaml').write_text('no revisions')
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

def qualifier(host,out,pins,mode,hist):
    out.mkdir(parents=True,exist_ok=True);profile=host/PROFILE;current=profile.read_bytes();guide=(host/GUIDE).read_text()
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    call,=re.findall(r'`(mise -C Meta/review-preparation [^`\n]+ trureturing-scribe prepare-review-round) LANE PR BRANCH WORKTREE ENVELOPE TARGET NYXID_SEAT`',guide)
    direct=[str(host) if arg=='$PWD' else arg for arg in shlex.split(call)]
    manual=pins['manual'];assert manual['url'] in guide
    project=Path(os.environ['RUNNER_TEMP'])/('review-preparation-'+mode);project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch]);tree,binding=comparison_tree(project,env)
    target=repository_case(host)[1]['target_md'];(out/'source-brief.md').write_text(target)
    old=['/bin/bash',str(hist/manual['script'])];outer=[sys.executable,str(hist/manual['entry'])];fixture=project/'fixture'
    def phase(label,cmd,child,keys=CASES):
        return {k:execute(cmd,child,fixture,host,tree,target,k,out/label/k) for k in keys}
    baseline=phase('historical',old,env);before=phase('stages/original',outer,env,OUTER)
    assert baseline['architecture']['exit']==baseline['quality']['exit']==baseline['blocks']['exit']==0
    assert baseline['missing']['exit']==baseline['invalid-block']['exit']==11
    assert baseline['no-goal']['exit']==11 and len(baseline['no-goal']['files'])==3
    assert before['pipeline']['exit']==before['codex3']['exit']==0 and before['wrong-round']['exit']==13
    assert binding['title'] in (out/'historical/quality/review-sample-tests.md').read_text()
    archive=hist/'tools';off=hist/'offline-archive';archive.rename(off)
    try:
        now=phase('selected',direct,env)
        assert now==baseline,[(k,now[k],baseline[k]) for k in CASES if now[k]!=baseline[k]]
        profile.write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
        rollback=phase('rollback',direct,env,['quality'])['quality'];assert rollback['exit']==2 and not rollback['files']
        profile.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=phase('restored',direct,env,['quality'])['quality'];assert restored==now['quality']
    finally:
        profile.write_bytes(current);off.rename(archive)
    def owner(revision,path):return raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+path+'?ref='+revision)
    script=hist/manual['script'];old_shell=script.read_bytes()
    updated=owner(manual['head'],manual['script']);prior=owner(manual['base'],manual['script'])
    assert updated.replace(manual['insert'].encode(),b'')==prior
    inherited=('Meta/review-briefs/mise.toml','Meta/review-revisions/mise.toml')
    for path in (PROFILE,*inherited):
        dest=hist/path;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes((host/path).read_bytes())
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    reader=hist/manual['entry'];source_reader=reader.read_bytes();fix=hist/ROOT/'briefgen/fix_review.py'
    withdrawn=[fix,*(hist/ROOT/'templates/blocks'/(s+'.md') for s in ('review-oprc-clarification','review-verdict-use-block','review-trigger-fields-block','review-readonly-block'))]
    try:
        script.write_bytes(updated[:updated.index(b'. "$BRIEF_ENTRY_DIR/common.sh"')]+b'echo "historical pipeline withdrawn" >&2\nexit 99\n')
        reader.write_bytes(owner(manual['head'],manual['entry']))
        for file in withdrawn:file.rename(file.with_suffix('.withdrawn'))
        observed=phase('stages/selected',outer,child,OUTER)
        assert observed==before
        (hist/PROFILE).write_text(pins['previous_profile'])
        public_rollback=phase('stages/rollback',outer,child,['pipeline'])['pipeline'];assert public_rollback['exit']==2 and not public_rollback['files']
        (hist/PROFILE).write_bytes(current)
        assert phase('stages/restored',outer,child,['pipeline'])['pipeline']==before['pipeline']
    finally:
        script.write_bytes(old_shell);reader.write_bytes(source_reader)
        for file in withdrawn:
            part=file.with_suffix('.withdrawn')
            if part.exists():part.rename(file)
        for path in (PROFILE,*inherited):(hist/path).unlink()
    revision=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert revision==pins[mode]
    result=dict(revision=revision,mode=mode,selected=selected,rolled=rolled,rollback=rollback,restored=restored,normal=now,public_rollback=public_rollback,boundary=observed,comparison=binding,owner=manual['head'],source=sha(target.encode()),inputs={p:sha((host/p).read_bytes()) for p in (PROFILE,*inherited,GUIDE)},system=platform.system(),arch=platform.machine())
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
        for k,row in item['normal'].items():
            for phase in ('historical','selected'):check(folder/phase/k,row)
        for k,row in item['boundary'].items():
            for phase in ('original','selected'):check(folder/'stages'/phase/k,row)
        assert item['restored']==item['normal']['quality'] and item['rollback']['exit']==item['public_rollback']['exit']==2
        assert not item['rollback']['files'] and not item['public_rollback']['files']
        for phase,key,row in [('rollback','quality',item['rollback']),('restored','quality',item['restored']),('stages/rollback','pipeline',item['public_rollback']),('stages/restored','pipeline',item['boundary']['pipeline'])]:
            check(folder/phase/key,row)


def main():
    host,joint,binding,out=map(lambda v:Path(v).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins);row=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(row,out)
if __name__=='__main__':main()
