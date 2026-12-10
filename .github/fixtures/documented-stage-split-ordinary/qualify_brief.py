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

PROFILE="Meta/stage-brief-split/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-stage-split"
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
def run(cmd,target,root,text,arguments,extra):
    before=b'original\n'
    for suffix in ('.stageA.md','.stageB.md'): (target/('impl-op-w1-a'+suffix)).write_bytes(before)
    (target/'mirror-check-a.md').write_bytes(before)
    src=target/'impl-op-w1-a.md'
    if text is None:src.unlink(missing_ok=True)
    else:src.write_bytes(text)
    env=os.environ|{'PYTHONDONTWRITEBYTECODE':'1'}|extra
    p=subprocess.run([*cmd,*arguments],cwd=root,env=env,capture_output=True)
    dest=Path(extra['STAGE_CASE_OUTPUT']);dest.mkdir(parents=True,exist_ok=True)
    (dest/'stdout').write_bytes(p.stdout);(dest/'stderr').write_bytes(p.stderr)
    for f in ['impl-op-w1-a.stageA.md','impl-op-w1-a.stageB.md','mirror-check-a.md']:shutil.copyfile(target/f,dest/f)
    return dict(exit=p.returncode,stdout=p.stdout.decode(),diagnostic=p.stderr.split(None,1)[0].decode() if p.stderr else '',
        files={name:hashlib.sha256((target/name).read_bytes()).hexdigest() for name in ['impl-op-w1-a.stageA.md','impl-op-w1-a.stageB.md','mirror-check-a.md']})

def examples(c):
    base=['scratch','a','/visible/worktree','lane/alpha','D5/Sample']
    simple=b'# Probe (probe-verified; deposit; open the PR, no auto-merge)\n\n## Steps\n1. Run\n5. **Deposit** once\n7. `git push\n## Result envelope\nend\n'
    cases=[('real',c,base,{}),('architecture',c,base+['architecture'],{}),('quality',c,base+['quality'],{}),
        ('minimal',simple,base,{}),('crlf',simple.replace(b'\n',b'\r\n'),base,{}),
        ('no-push',simple.replace(b'7. `git push',b'7. Finish'),base,{}),
        ('missing-step',c.replace(b'## Steps',b'## Instructions'),base,{}),('missing-envelope',simple.replace(b'## Result envelope',b'End'),base,{}),
        ('missing-deposit',simple.replace(b'5. **Deposit**',b'5. Freeze'),base,{}),('prior-primed',simple.replace(b'7. `git push','6′. existing\n7. `git push'.encode()),base,{}),
        ('mirror-variables',c,['scratch','a','__BRANCH__','🧪 λ','__WORKTREE__'],{}),('relative',c,['./scratch///',*base[1:]],{}),
        ('missing-input',None,base,{}),('missing-scratch',simple,['absent',*base[1:]],{}),('bad-seat',simple,base+['tests'],{}),
        ('bad-prefix',simple,base,{'OP_NAME_PREFIX':'/bad'}),('wrong-arity',simple,base[:4],{}),('invalid-argument',simple,['--invalid',*base[1:]],{}),
        ('nonutf8',b'\xff\x00',base,{}),('reversed-sections',b'## Result envelope\n## Steps\n5. **Deposit**\n',base,{})]
    return cases
LANE='http:trureturing-scribe-lane-brief'
LANE_CONFIG='Meta/lane-brief/mise.toml'
def real_input(host,env,out):
    _,data,goal,_,_=repository_case(host)
    source=host/'split-source';briefs=source/'briefs';briefs.mkdir(parents=True)
    spec=source/'lane.json';spec.write_text(json.dumps(data))
    (briefs/'goal-artifact.yaml').write_bytes(goal)
    doc=(host/GUIDE).read_text()
    call,=re.findall(r'`(mise -C Meta/lane-brief [^`\n]+ trureturing-scribe lane-brief) SCRATCH SPEC\.json`',doc)
    cmd=[str(host) if s=='$PWD' else s for s in shlex.split(call)]
    raw(*cmd,'split-source','split-source/lane.json',cwd=host,env=env)
    body=(briefs/('impl-op-w1-'+data['lane']+'.md')).read_bytes()
    assert data['target_md'].encode() in body and data['gid'].encode() in body
    (out/'source-brief.md').write_bytes(body);shutil.rmtree(source)
    return body
def phase(host,cmd,env,out,source):
    target=host/'scratch/briefs';target.mkdir(parents=True);records={}
    for key,data,args,changes in examples(source):
        row=run(cmd,target,host,data,args,env|changes|{'STAGE_CASE_OUTPUT':str(out/key)})
        records[key]=row
    shutil.rmtree(host/'scratch')
    return records
def staged(hist,host,env,out,binding,mode):
    script=hist/binding['manual']['script'];old=script.read_bytes()
    original=hist/SCRIPT;original_bytes=original.read_bytes()
    def owner_file(sha):
        path='repos/the-omega-institute/trureturing-tools/contents/'+binding['manual']['script']+'?ref='+sha
        return raw('gh','api','-H','Accept: application/vnd.github.raw+json',path)
    prior=owner_file(binding['manual']['base']);chosen=owner_file(binding['manual']['head'])
    start=chosen.index(b'if [ -f "$OP_REPO/Meta/stage-brief-split/mise.toml" ]; then');end=chosen.index(b'\nfi\n',start)
    assert chosen[:start]+binding['manual']['original'].encode()+chosen[end+3:]==prior
    stage_profile=hist/PROFILE;lane_profile=hist/LANE_CONFIG
    for p in [stage_profile,lane_profile]:p.parent.mkdir(parents=True,exist_ok=True)
    env=env|dict(MISE_CEILING_PATHS=str(hist.parent),MISE_TRUSTED_CONFIG_PATHS=str(hist))
    fixture=Path(env['RUNNER_TEMP'])/('stage-split-'+mode)
    sys.path.insert(0,str(hist/ROOT/'briefgen'))
    import selftest
    def execute(label):
        if fixture.exists():shutil.rmtree(fixture)
        envs=selftest.prepare(fixture)
        for k in ('MISE_DATA_DIR','MISE_CACHE_DIR','MISE_STATE_DIR','MISE_TRUSTED_CONFIG_PATHS','MISE_CEILING_PATHS','MISE_QUIET'):envs[k]=env[k]
        dest=out/label;dest.mkdir(parents=True)
        cmd=[sys.executable,str(original),'--lane-spec','sample','quality']
        p=subprocess.run(cmd,cwd=hist,env=envs,capture_output=True,timeout=210)
        (dest/'stdout').write_bytes(p.stdout);(dest/'stderr').write_bytes(p.stderr)
        names=[f for f in sorted((fixture/'scratch/briefs').glob('*.md')) if f.name.startswith(('impl-op-w1-sample','mirror-'))]
        for f in names:shutil.copyfile(f,dest/f.name)
        return dict(exit=p.returncode,files={f.name:sha(f.read_bytes()) for f in names},stdout=sha(p.stdout))
    try:
        first=execute('historical');assert first['exit']==0,(out/'historical/stderr').read_text()
        lane_profile.write_bytes((host/LANE_CONFIG).read_bytes());script.write_bytes(chosen)
        fallback=execute('previous-host');assert fallback==first
        stage_profile.write_bytes((host/PROFILE).read_bytes())
        normal=execute('selected');assert first==normal,(normal,(out/'selected/stderr').read_text())
        anchor=b'def legacy(argv):\n';assert original_bytes.count(anchor)==1
        # Keep the genuine --lane-spec entry usable while making any positional Python fallback reject.
        original.write_bytes(original_bytes.replace(anchor,anchor+b"    raise AssertionError('historical positional splitter was called')\n"))
        guarded=execute('positional-withdrawn');assert guarded==normal
        stage_profile.write_text(binding['previous_profile']);rolled=execute('rollback')
        assert rolled['exit']!=0 and 'impl-op-w1-sample.md' in rolled['files'] and 'mirror-check-sample.md' not in rolled['files']
        stage_profile.write_bytes((host/PROFILE).read_bytes());restored=execute('restored');assert restored==normal
    finally:
        original.write_bytes(original_bytes);script.write_bytes(old);lane_profile.unlink(missing_ok=True);stage_profile.unlink(missing_ok=True);shutil.rmtree(fixture,ignore_errors=True)
    return dict(source=binding['manual']['head'],prior=binding['manual']['base'],old_sha=sha(old),issued_sha=sha(chosen),reference=first,withdrawn=rolled)
def qualifier(host,out,pins,mode,historical):
    host=Path(host).resolve();out.mkdir(parents=True,exist_ok=True);doc=(host/GUIDE).read_text()
    invocation,=re.findall(r'`(mise -C Meta/stage-brief-split [^`\n]+ trureturing-scribe split-stage-brief) SCRATCH LANE WORKTREE BRANCH MODULE \[NYXID_SEAT\]`',doc)
    cmd=[str(host) if s=='$PWD' else s for s in shlex.split(invocation)]
    p=host/PROFILE;current=p.read_bytes();assert (host/'Meta/tools-release.json').exists()==(mode=='normal') and not (host/'tools').exists()
    tmp=Path(os.environ['RUNNER_TEMP'])/(mode+'-split-session');tmp.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(tmp/'data'),MISE_CACHE_DIR=str(tmp/'cache'),MISE_STATE_DIR=str(tmp/'state'),
        MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    identity=program(host,env,pins['release']['platforms'][arch])
    source=real_input(host,env,out)
    baseline=phase(host,[sys.executable,str(historical/SCRIPT)],env,out/'historical',source)
    now=phase(host,cmd,env,out/'selected',source);assert now==baseline
    stage=staged(historical,host,env,out/'stages',pins,mode)
    key,body,arguments,extra=examples(source)[0]
    target=host/'scratch/briefs';target.mkdir(parents=True)
    try:
        p.write_text(pins['previous_profile']);before=program(host,env,pins['rollback_identity'][arch])
        failure=run(cmd,target,host,body,arguments,env|dict(STAGE_CASE_OUTPUT=str(out/'rollback'/key)))
        assert failure['exit']!=0 and set(failure['files'].values())=={sha(b'original\n')}
    finally:p.write_bytes(current)
    program(host,env,pins['release']['platforms'][arch])
    restored=run(cmd,target,host,body,arguments,env|dict(STAGE_CASE_OUTPUT=str(out/'restored'/key)))
    assert restored==now[key];shutil.rmtree(host/'scratch');assert not (host/'tools').exists()
    head=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert head==pins[mode]
    result=dict(revision=head,mode=mode,inputs={GUIDE:sha((host/GUIDE).read_bytes()),PROFILE:sha(current),LANE_CONFIG:sha((host/LANE_CONFIG).read_bytes())},
        source=sha(source),system=platform.system(),arch=platform.machine(),normal=now,selected=identity,rolled=before,rollback=failure,restored=restored,staged=stage)
    save(out/'result.json',result);return result
def verify_evidence(info,path):
    for mode in ['normal','joint']:
        folder=path if mode=='normal' else path/'joint';item=info if mode=='normal' else js(folder/'result.json')
        assert sha((folder/'source-brief.md').read_bytes())==item['source'] and len(item['normal'])==20 and item['normal']['real']['exit']==0
        for name,row in item['normal'].items():
            for phase in ['historical','selected']:
                d=folder/phase/name
                assert {n:sha((d/n).read_bytes()) for n in row['files']}==row['files']
                assert (d/'stdout').read_text()==row['stdout'] and (d/'stderr').is_file()
        for phase in ['historical','previous-host','selected','positional-withdrawn','restored']:
            d=folder/'stages'/phase
            assert {p.name:sha(p.read_bytes()) for p in d.glob('*.md')}==item['staged']['reference']['files']
            assert sha((d/'stdout').read_bytes())==item['staged']['reference']['stdout']
        assert item['mode']==mode and item['rollback']['exit']!=0 and item['staged']['withdrawn']['exit']!=0
        assert item['restored']==item['normal']['real']
    assert info['inputs'][PROFILE]==js(path/'joint/result.json')['inputs'][PROFILE]
def main():
    host,joint,binding,out=map(lambda s:Path(s).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins)
        r=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(r,out)
if __name__=='__main__':main()
