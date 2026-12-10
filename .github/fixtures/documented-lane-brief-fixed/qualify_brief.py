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

PROFILE="Meta/lane-brief/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-lane-brief"
SCRIPT="tools/scripts/agent/openproblem/briefgen/lane_brief.py"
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
spec={"lane":"demo","title":"A π proof 🤖","branch":"lane/math/sample","worktree":"/tmp/lane x","module":"D5/Test/Term","gid":"D5/Test/Term.result","target_md":"Target π\n","commit_subject":"Deposit 🙂"}
def run(root,cmd,case,edit,goal,envs,argv):
    cfg=spec.copy();cfg.update(edit)
    path=root/'spec.json'
    path.write_bytes((json.dumps(cfg) if case not in ('broken-json','non-object') else ('{' if case=='broken-json' else '[]')).encode())
    dest=root/'scratch/briefs';dest.mkdir(parents=True,exist_ok=True)
    gl=dest/'goal-artifact.yaml';gl.write_bytes(goal)
    lane=cfg.get('lane','demo')
    target=dest/('impl-op-w1-'+(lane if re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]*',lane) else 'demo')+'.md');target.write_bytes(b'sentinel\n')
    if case=='no-goal':gl.unlink()
    if case=='no-spec':path.unlink()
    env=envs["environment"]|{'OP_SCRATCH':str(root/'scratch'),'OP_PROVENANCE_MD':'Agent line ✓\n','PYTHONDONTWRITEBYTECODE':'1'}
    env.update({k:v for k,v in envs.items() if k!="environment"})
    r=subprocess.run([*cmd,*argv],cwd=root,env=env,capture_output=True)
    folder=Path(envs["environment"]["BRIEF_OUTPUT"])/case
    folder.mkdir(parents=True,exist_ok=True)
    (folder/"stdout").write_bytes(r.stdout);(folder/"stderr").write_bytes(r.stderr);(folder/"brief.md").write_bytes(target.read_bytes())
    return dict(code=r.returncode,stdout=r.stdout.decode(),diagnostic=r.stderr.split(None,1)[0].decode() if r.stderr else '',file=sha(target.read_bytes()),stderr=r.stderr.decode(errors='replace'))

def examples():
    g=b'wrapper\n  goal: active\n    value: nested\n'
    cases=[
        ('valid',{},g,{},['scratch','spec.json']),('relative',{},g,{},['./scratch///','./spec.json']),
        ('worktree-literal',{'worktree':'one/{{branch}}/two'},g,{},['scratch','spec.json']),
        ('eol-bom',{},b'\xef\xbb\xbfwrap\r\n  \xce\xb1\r  \xf0\x9f\x98\x80\r\n',{},['scratch','spec.json']),
        ('no-provenance',{},g,{'OP_PROVENANCE_MD':''},['scratch','spec.json']),
        ('bad-lane',{'lane':'../bad'},g,{},['scratch','spec.json']),
        ('bad-module',{'module':'D5/1x'},g,{},['scratch','spec.json']),
        ('bad-gid',{'gid':'D5/Else.x'},g,{},['scratch','spec.json']),
        ('bad-prefix',{},g,{'OP_NAME_PREFIX':'../bad'},['scratch','spec.json']),
        ('missing-field',{'title':None},g,{},['scratch','spec.json']),
        ('malformed-goal',{},b'wrapper',{},['scratch','spec.json']),
        ('leftover',{'title':'op-w1-ppn'},g,{},['scratch','spec.json']),
        ('nested-replacement',{'target_md':'## Target\nD5/S3/PrimeForms/PrimaryPseudoperfectPorts <<OP_SCRATCH>>'},g,{},['scratch','spec.json']),
        ('no-goal',{},g,{},['scratch','spec.json']),('no-spec',{},g,{},['scratch','spec.json']),
        ('wrong-arity',{},g,{},['scratch']),('missing-scratch',{},g,{},['absent','spec.json']),
        ('broken-json',{},g,{},['scratch','spec.json']),('non-object',{},g,{},['scratch','spec.json']),
        ('invalid-argument',{},g,{},['--invalid','spec.json'])]
    return g,cases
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
def phase(host,cmd,env,out):
    _,tests=examples();tests.append(repository_case(host));results={}
    for name,edit,goal,extra,args in tests:
        rec=run(host,cmd,name,edit,goal,dict(environment=env|dict(BRIEF_OUTPUT=str(out)),**extra),args)
        rec.pop('stderr')
        results[name]=rec
    shutil.rmtree(host/'scratch')
    (host/'spec.json').unlink(missing_ok=True)
    return results

def staged(historic,host,env,out,binding,mode):
    script=historic/binding['manual']['script'];old=script.read_bytes()
    tracked=historic/SCRIPT
    saved=historic/'legacy-lane-reader.bak'
    legacy_sha=sha(old)
    endpoint='repos/the-omega-institute/trureturing-tools/contents/'+binding['manual']['script']+'?ref='+binding['manual']['head']
    selected=raw('gh','api','-H','Accept: application/vnd.github.raw+json',endpoint)
    anchor=binding['manual']['original'].encode()
    a=selected.index(b'if [ -f "$OP_REPO/Meta/lane-brief/mise.toml" ]')
    b=selected.index(b'\nfi\n',a)
    assert selected[:a]+anchor+selected[b+3:]==old
    profile=historic/PROFILE;profile.parent.mkdir(parents=True,exist_ok=True)
    env=env|dict(MISE_CEILING_PATHS=str(historic.parent),MISE_TRUSTED_CONFIG_PATHS=str(historic))
    fixture=Path(env['RUNNER_TEMP'])/('staged-'+mode)
    sys.path.insert(0,str(tracked.parent))
    import selftest
    def execute(label):
        if fixture.exists():shutil.rmtree(fixture)
        envs=selftest.prepare(fixture)
        for k in ('MISE_DATA_DIR','MISE_CACHE_DIR','MISE_STATE_DIR','MISE_TRUSTED_CONFIG_PATHS','MISE_CEILING_PATHS','MISE_QUIET'):
            envs[k]=env[k]
        directory=out/label;directory.mkdir(parents=True)
        cmd=[sys.executable,str(historic/ROOT/'gen_stage_briefs.py'),'--lane-spec','sample','quality']
        call=subprocess.run(cmd,cwd=historic,env=envs,capture_output=True,timeout=210)
        (directory/'stdout').write_bytes(call.stdout);(directory/'stderr').write_bytes(call.stderr)
        names=[f for f in sorted((fixture/'scratch/briefs').glob('*.md')) if f.name.startswith(('impl-op-w1-sample','mirror-'))]
        for f in names:shutil.copyfile(f,directory/f.name)
        return dict(exit=call.returncode,files={f.name:sha(f.read_bytes()) for f in names},stdout=sha(call.stdout))
    try:
        first=execute('historical');assert first['exit']==0,(out/'historical/stderr').read_text()
        script.write_bytes(selected)
        # Without the host profile the published dispatcher retains its historical path.
        fallback=execute('previous-host');assert fallback==first
        profile.write_bytes((host/PROFILE).read_bytes())
        tracked.rename(saved)
        now=execute('selected');assert now==first,(now,first,(out/'selected/stderr').read_text())
        profile.write_text(binding['previous_profile'])
        rolled=execute('rollback')
        assert rolled['exit']!=0 and 'impl-op-w1-sample.md' not in rolled['files'],rolled
        profile.write_bytes((host/PROFILE).read_bytes())
        restored=execute('restored');assert restored==now
    finally:
        if saved.exists():saved.rename(tracked)
        script.write_bytes(old);profile.unlink(missing_ok=True)
        shutil.rmtree(fixture,ignore_errors=True)
    return dict(source=binding['manual']['head'],old_sha=legacy_sha,issued_sha=sha(selected),reference=first,withdrawn=rolled)

def qualifier(host,out,pins,mode,historical):
    host=Path(host).resolve();out.mkdir(parents=True,exist_ok=True)
    doc=(host/GUIDE).read_text()
    invocation,=re.findall(r'`(mise -C Meta/lane-brief [^`\n]+ trureturing-scribe lane-brief) SCRATCH SPEC\.json`',doc)
    cmd=[str(host) if s=='$PWD' else s for s in shlex.split(invocation)]
    p=host/PROFILE;current=p.read_bytes()
    assert (host/'Meta/tools-release.json').exists()==(mode=='normal') and not (host/'tools').exists()
    tmp=Path(os.environ["RUNNER_TEMP"])/(mode+'-lane-session');tmp.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(tmp/'data'),MISE_CACHE_DIR=str(tmp/'cache'),MISE_STATE_DIR=str(tmp/'state'),
        MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    identity=program(host,env,pins['release']['platforms'][arch])
    historic=phase(host,[sys.executable,str(historical/SCRIPT)],env,out/'historical')
    selected=phase(host,cmd,env,out/'selected');assert selected==historic,{k:(historic[k],v) for k,v in selected.items() if v!=historic[k]}
    stage=staged(historical,host,env,out/'stages',pins,mode)
    g,_=examples()
    try:
        p.write_text(pins['previous_profile'])
        before=program(host,env,pins['rollback_identity'][arch])
        failed=run(host,cmd,'valid',{},g,dict(environment=env|dict(BRIEF_OUTPUT=str(out/'rollback'))),['scratch','spec.json'])
        assert failed['code']!=0 and failed['file']==sha(b'sentinel\n')
    finally:p.write_bytes(current)
    program(host,env,pins['release']['platforms'][arch])
    restored=run(host,cmd,'valid',{},g,dict(environment=env|dict(BRIEF_OUTPUT=str(out/'restored'))),['scratch','spec.json'])
    restored.pop('stderr');failed.pop('stderr');assert restored==selected['valid']
    shutil.rmtree(host/'scratch');(host/'spec.json').unlink(missing_ok=True)
    assert not (host/'tools').exists()
    commit=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert commit==pins[mode]
    data=dict(revision=commit,mode=mode,inputs={GUIDE:sha((host/GUIDE).read_bytes()),PROFILE:sha(current)},
        system=platform.system(),arch=platform.machine(),normal=selected,selected=identity,rolled=before,rollback=failed,restored=restored,staged=stage)
    save(out/'result.json',data);return data

def verify_evidence(info,path):
    for mode in ['normal','joint']:
        folder=path if mode=='normal' else path/'joint'
        item=info if mode=='normal' else js(folder/'result.json')
        assert len(item['normal'])==21 and item['normal']['repository-dossier']['code']==0
        for name,row in item['normal'].items():
            for phase in ['historical','selected']:
                d=folder/phase/name
                assert sha((d/'brief.md').read_bytes())==row['file'] and (d/'stdout').read_text()==row['stdout']
                assert (d/'stderr').is_file()
        for phase in ['historical','previous-host','selected','restored']:
            d=folder/'stages'/phase
            assert {p.name:sha(p.read_bytes()) for p in d.glob('*.md')}==item['staged']['reference']['files']
            assert sha((d/'stdout').read_bytes())==item['staged']['reference']['stdout']
        assert item['mode']==mode and item['rollback']['code']!=0 and item['staged']['withdrawn']['exit']!=0
        assert item['restored']==item['normal']['valid']
    assert info['inputs'][PROFILE]==js(path/'joint/result.json')['inputs'][PROFILE]

def main():
    host,joint,binding,out=map(lambda s:Path(s).resolve(),sys.argv[1:])
    out.mkdir(exist_ok=True);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins)
        r=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(r,out)
if __name__=='__main__':main()
