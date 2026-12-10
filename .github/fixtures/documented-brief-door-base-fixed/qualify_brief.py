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

PROFILE="Meta/brief-door-base/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-brief-door-base"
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

def stages(hist,host,env,out,pins,mode):
    manual=pins['manual']
    paths=manual['scripts']
    def read_ref(head,name):
        return raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+name+'?ref='+head)
    original={name:(hist/name).read_bytes() for name in paths}
    selected={name:read_ref(manual['head'],name) for name in paths}
    prior={name:read_ref(manual['base'],name) for name in paths}
    for name in paths[:2]:
        assert selected[name].replace(b'op_fix_door_base ',manual['previous'].encode())==prior[name]
    assert selected[paths[2]].startswith(prior[paths[2]].rstrip()+b'\n')
    scripts=hist/ROOT
    old=scripts/'briefgen/fix_door_base.py'
    preserved=old.read_bytes()
    sys.path.insert(0,str(scripts/'briefgen'))
    import selftest
    fixture=Path(env['RUNNER_TEMP'])/('door-fixture-'+mode)
    inherited=['Meta/lane-brief/mise.toml','Meta/stage-brief-split/mise.toml']
    for name in [*inherited,PROFILE]:(hist/name).parent.mkdir(parents=True,exist_ok=True)
    def execute(label):
        if fixture.exists():shutil.rmtree(fixture)
        child=selftest.prepare(fixture)
        child.update({k:v for k,v in env.items() if k.startswith('MISE_')})
        child.update(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent),PYTHONDONTWRITEBYTECODE='1')
        dest=out/label;dest.mkdir(parents=True)
        _,data,goal,_,_=repository_case(host)
        data.update(lane='sample',worktree=str(fixture/'tree'))
        scratch=fixture/'scratch';briefs=scratch/'briefs'
        (scratch/'lanes/sample.json').write_text(json.dumps(data));(briefs/'goal-artifact.yaml').write_bytes(goal)
        def invoke(key,program,args):
            run=subprocess.run([sys.executable,str(scripts/program),*args],cwd=hist,env=child,capture_output=True,timeout=240)
            folder=dest/key;folder.mkdir()
            (folder/'stdout').write_bytes(run.stdout);(folder/'stderr').write_bytes(run.stderr)
            texts={p.name:p.read_bytes() for p in briefs.glob('*.md') if p.name.startswith(('impl-op-w1-sample','mirror-check-sample'))}
            for name,content in texts.items():(folder/name).write_bytes(content)
            return dict(exit=run.returncode,stdout=sha(run.stdout),files={n:sha(v) for n,v in texts.items()},
                residual=[i for i in run.stdout.decode().splitlines() if 'moving_ref_left' in i])
        staged=invoke('lane','gen_stage_briefs.py',['--lane-spec','sample','quality'])
        missing=invoke('missing-mirror','fill_mirror_fixes.py',['--prepare','sample','quality','f'*24])
        assert missing['exit']==11 and not (briefs/'impl-op-w1-sample.stageB.filled.md').exists()
        filled=invoke('mirror','fill_mirror_fixes.py',['--prepare','sample','quality','a'*24])
        if filled['exit']==0:
            body=(briefs/'impl-op-w1-sample.stageB.filled.md').read_text()
            assert data['target_md'] in body and '<<MIRROR_FIXES>>' not in body and 'Pre-freeze review identity' in body
        return dict(lane=staged,mirror=filled,missing=missing)
    try:
        reference=execute('historical')
        assert reference['lane']['exit']==reference['mirror']['exit']==0
        assert len(reference['lane']['residual'])==3 and len(reference['mirror']['residual'])==1
        for name in paths:(hist/name).write_bytes(selected[name])
        for name in inherited:(hist/name).write_bytes((host/name).read_bytes())
        assert execute('previous-host')==reference
        scope=hist/PROFILE;scope.write_bytes((host/PROFILE).read_bytes())
        assert execute('selected')==reference
        old.unlink()
        assert execute('withdrawn')==reference
        scope.write_text(pins['previous_profile'])
        rolled=execute('rollback')
        assert rolled['lane']['exit']==rolled['mirror']['exit']==2 and not rolled['lane']['residual'] and not rolled['mirror']['residual']
        scope.write_bytes((host/PROFILE).read_bytes())
        assert execute('restored')==reference
        return dict(historical=reference,rollback=rolled,source=manual['head'],scripts={p:sha(v) for p,v in selected.items()})
    finally:
        old.write_bytes(preserved)
        for name,data in original.items():(hist/name).write_bytes(data)
        for name in [*inherited,PROFILE]:(hist/name).unlink(missing_ok=True)
        shutil.rmtree(fixture,ignore_errors=True)

def qualifier(host,out,pins,mode,hist):
    out.mkdir(parents=True,exist_ok=True)
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    original=(host/PROFILE).read_bytes()
    guide=(host/GUIDE).read_text();assert pins['manual']['url'] in guide and PROFILE in guide
    project=Path(os.environ['RUNNER_TEMP'])/('door-session-'+mode)
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),
        MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch])
    proof=stages(hist,host,env,out/'stages',pins,mode)
    try:
        (host/PROFILE).write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
    finally:(host/PROFILE).write_bytes(original)
    assert program(host,env,pins['release']['platforms'][arch])==selected
    revision=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert revision==pins[mode]
    result=dict(revision=revision,mode=mode,selected=selected,rolled=rolled,staged=proof,
        inputs={p:sha((host/p).read_bytes()) for p in (PROFILE,GUIDE,'Meta/lane-brief/mise.toml','Meta/stage-brief-split/mise.toml')},
        system=platform.system(),arch=platform.machine())
    save(out/'result.json',result)
    shutil.rmtree(project)
    return result

def verify_evidence(info,path):
    for mode in ('normal','joint'):
        folder=path if mode=='normal' else path/'joint'
        row=info if mode=='normal' else js(folder/'result.json')
        assert row['mode']==mode
        for label in ('historical','previous-host','selected','withdrawn','rollback','restored'):
            phase=row['staged']['rollback' if label=='rollback' else 'historical']
            for stage,key in [('lane','lane'),('mirror','mirror'),('missing-mirror','missing')]:
                d=folder/'stages'/label/stage
                output=(d/'stdout').read_bytes();assert sha(output)==phase[key]['stdout']
                assert {p.name:sha(p.read_bytes()) for p in d.glob('*.md')}==phase[key]['files']
                assert [s for s in output.decode().splitlines() if 'moving_ref_left' in s]==phase[key]['residual']
                assert phase[key]['exit']==(11 if key=='missing' else 2 if label=='rollback' else 0)
                assert (d/'stderr').is_file()
        assert row['rolled']!=row['selected']
        assert row['inputs'][PROFILE]==info['inputs'][PROFILE]
def main():
    host,joint,binding,out=map(lambda v:Path(v).resolve(),sys.argv[1:])
    out.mkdir(exist_ok=True);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins)
        row=qualifier(host,out,pins,'normal',hist)
        qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(row,out)
if __name__=='__main__':main()
