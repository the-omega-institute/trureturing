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

PROFILE="Meta/staged-preparation/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-staged-preparation"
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


BLOCKS = "compile-cost cost-gate definition-fidelity dossier-sections escape-audit gate-disclosure importer-repin lean-report library-locator mirror-import-rule mirror-module-admission mirror-proofshape mirror-reuse no-preflight opr-shape result-node reuse-sweep scribe-vocab stagea-scribe-build stagea-stop stageb-body-rules".split()
INHERITED = ("Meta/lane-brief/mise.toml","Meta/stage-brief-split/mise.toml","Meta/brief-door-base/mise.toml")
CASES = ("dossier","architecture","session-overrides","bad-seat","missing-goal","bad-block","missing-spec","wrong-arity")
def replay(command,cwd,env,fixture,key,real,goal,dest):
    if fixture.exists():shutil.rmtree(fixture)
    scratch=fixture/'scratch';briefs=scratch/'briefs';briefs.mkdir(parents=True)
    lanes=scratch/'lanes';lanes.mkdir()
    data=real|{'lane':'sample','worktree':str(fixture/'worktree')}
    datafile=lanes/'sample.json';datafile.write_text(json.dumps(data))
    goalfile=briefs/'goal-artifact.yaml';goalfile.write_bytes(goal)
    args=['sample','quality']
    if key=='architecture':args[1]='architecture'
    if key=='bad-seat':args[1]='tests'
    if key=='missing-goal':goalfile.unlink()
    if key=='missing-spec':datafile.unlink()
    if key=='wrong-arity':args=[]
    if key=='bad-block':(briefs/'mirror-reuse-block.md').write_bytes(b'\xff')
    if key=='session-overrides':
        for b in BLOCKS:(briefs/(b+'-block.md')).write_bytes(('\n## session '+b+' µ🧪\r\n'+b+'\r\n').encode())
    child=env|dict(OP_SCRATCH=str(scratch),OP_PROVENANCE_MD='Current host research dossier.\n',OP_NAME_PREFIX='research-')
    p=subprocess.run([*command,*args],cwd=cwd,env=child,capture_output=True,timeout=240)
    dest.mkdir(parents=True)
    for name,value in [('stdout',p.stdout),('stderr',p.stderr)]:(dest/name).write_bytes(value)
    files={f.name:sha(f.read_bytes()) for f in sorted(briefs.glob('*.md')) if f.name.startswith(('impl-op-w1-sample','mirror-check-sample'))}
    for name in files:shutil.copyfile(briefs/name,dest/name)
    # .NET and CPython supply their own exception detail for undecodable external bytes.
    return dict(exit=p.returncode,stdout=sha(p.stdout),diagnostics=[l.split(None,1)[0].decode() for l in p.stderr.splitlines() if l.strip()],
        files=files,folders=sorted(f.name for f in scratch.iterdir() if f.is_dir()))
def qualifier(host,out,pins,mode,hist):
    out.mkdir(parents=True,exist_ok=True);p=host/PROFILE;current=p.read_bytes();guide=(host/GUIDE).read_text()
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    command,=re.findall(r'`(mise -C Meta/staged-preparation [^`\n]+ trureturing-scribe prepare-stage-briefs) LANE NYXID_SEAT`',guide)
    cmd=[str(host) if s=='$PWD' else s for s in shlex.split(command)]
    assert pins['manual']['url'] in guide
    session=Path(os.environ['RUNNER_TEMP'])/('staged-session-'+mode);session.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(session/'data'),MISE_CACHE_DIR=str(session/'cache'),MISE_STATE_DIR=str(session/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    identity=program(host,env,pins['release']['platforms'][arch])
    _,real,goal,_,_=repository_case(host);fixture=session/'public-case'
    entry=hist/pins['manual']['entry'];old=[sys.executable,str(entry),'--lane-spec']
    def phase(label,command,cwd,child,keys=CASES):
        return {k:replay(command,cwd,child,fixture,k,real,goal,out/label/k) for k in keys}
    before=phase('historical',old,hist,env)
    assert before['dossier']['exit']==0 and len(before['dossier']['files'])==4
    assert before['bad-seat']['exit']==13 and len(before['bad-seat']['files'])==1
    assert before['bad-block']['exit']==11 and before['missing-spec']['exit']==11 and before['wrong-arity']['exit']==10
    # The exact archived program, templates and sibling tools leave their original path before any direct-host replay.
    archive=hist/'tools';offline=hist/'offline-archive';archive.rename(offline)
    try:
        selected=phase('selected',cmd,host,env)
        assert selected==before,[(k,before[k],selected[k]) for k in CASES if selected[k]!=before[k]]
        recheck=phase('repeat',cmd,host,env,['dossier']);assert recheck['dossier']==before['dossier']
        p.write_text(pins['previous_profile']);rolled_id=program(host,env,pins['rollback_identity'][arch])
        rollback=phase('rollback',cmd,host,env,['dossier'])['dossier']
        assert rollback['exit']==2 and not rollback['files']
        p.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==identity
        restored=phase('restored',cmd,host,env,['dossier'])['dossier'];assert restored==before['dossier']
    finally:
        p.write_bytes(current);offline.rename(archive)
    # The immutable Tools #213 dispatcher runs only as the historical reference. The updated owner selects the same issued command.
    scripts=pins['manual'];stage=hist/scripts['script']
    original=stage.read_bytes()
    def source(ref):
        return raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+scripts['script']+'?ref='+ref)
    candidate,previous=source(scripts['head']),source(scripts['base'])
    inserted=scripts['insert'].encode();assert candidate.count(inserted)==1 and candidate.replace(inserted,b'')==previous
    for name in [PROFILE,*INHERITED]:
        dest=hist/name;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes((host/name).read_bytes())
    orig_cmd=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    try:
        stage.write_bytes(candidate)
        public=phase('stages/public',old,hist,orig_cmd,['dossier'])['dossier'];assert public==before['dossier'],(public,before['dossier'])
        (hist/PROFILE).write_text(pins['previous_profile'])
        public_rollback=phase('stages/rollback',old,hist,orig_cmd,['dossier'])['dossier'];assert public_rollback['exit']==2 and not public_rollback['files']
        (hist/PROFILE).write_bytes(current)
        assert phase('stages/restored',old,hist,orig_cmd,['dossier'])['dossier']==public
    finally:
        stage.write_bytes(original)
        for name in [PROFILE,*INHERITED]:(hist/name).unlink(missing_ok=True)
    revision=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert revision==pins[mode]
    result=dict(revision=revision,mode=mode,normal=before,selected=identity,rolled=rolled_id,rollback=rollback,restored=restored,
        public=public,public_rollback=public_rollback,source=scripts['head'],inputs={v:sha((host/v).read_bytes()) for v in [PROFILE,GUIDE,*INHERITED]},
        system=platform.system(),arch=platform.machine())
    save(out/'result.json',result);shutil.rmtree(session);return result
def verify_evidence(info,path):
    for mode in ('normal','joint'):
        folder=path if mode=='normal' else path/'joint';row=info if mode=='normal' else js(folder/'result.json')
        assert row['mode']==mode and row['selected']!=row['rolled'] and row['inputs'][PROFILE]==info['inputs'][PROFILE]
        def files(d,result):
            assert sha((d/'stdout').read_bytes())==result['stdout']
            assert [l.split(None,1)[0].decode() for l in (d/'stderr').read_bytes().splitlines() if l.strip()]==result['diagnostics']
            assert {f.name:sha(f.read_bytes()) for f in d.glob('*.md')}==result['files']
        for key,x in row['normal'].items():
            for phase in ('historical','selected'):files(folder/phase/key,x)
        good=row['normal']['dossier']
        assert good==row['restored']==row['public'] and good['exit']==0 and len(good['files'])==4
        for name in ('repeat','restored','stages/public','stages/restored'):files(folder/name/'dossier',good)
        for label,key in [('rollback','rollback'),('stages/rollback','public_rollback')]:
            assert row[key]['exit']==2 and not row[key]['files'];files(folder/label/'dossier',row[key])
def main():
    host,joint,binding,out=map(lambda v:Path(v).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins);row=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(row,out)
if __name__=='__main__':main()
