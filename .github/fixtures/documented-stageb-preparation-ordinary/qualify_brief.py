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

PROFILE="Meta/stage-b-preparation/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-stage-b-preparation"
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




INHERITED=('Meta/lane-brief/mise.toml','Meta/stage-brief-split/mise.toml','Meta/brief-door-base/mise.toml','Meta/staged-preparation/mise.toml','Meta/mirror-findings/mise.toml')
BLOCKS='lean-report scoped-doors ci-gate dossier-sections frozen-state-contract sync-before-emit one-builder-commit reuse-sweep'.split()
CASES=('existing','regenerate','numeric-judgement','session-overrides','missing-mirror','missing-judgement','bad-seat','bad-regen','missing-marker','empty-conclusion')
def source_brief(host,env,out):
    _,real,goal,_,_=repository_case(host)
    parent=Path(env['RUNNER_TEMP'])/('stage-b-source-'+out.name+'-'+out.parent.name);briefs=parent/'briefs';briefs.mkdir(parents=True)
    lane=parent/'lanes';lane.mkdir();real['lane']='sample';(lane/'sample.json').write_text(json.dumps(real));(briefs/'goal-artifact.yaml').write_bytes(goal)
    call,=re.findall(r'`(mise -C Meta/staged-preparation [^`\n]+ trureturing-scribe prepare-stage-briefs) LANE NYXID_SEAT`',(host/GUIDE).read_text())
    cmd=[str(host) if s=='$PWD' else s for s in shlex.split(call)];raw(*cmd,'sample','quality',cwd=host,env=env|dict(OP_SCRATCH=str(parent)))
    source=(briefs/'impl-op-w1-sample.stageB.md').read_bytes();assert real['gid'].encode() in source and b'<<MIRROR_FIXES>>' in source
    (out/'source-brief.md').write_bytes(source);shutil.rmtree(parent);return source,real,goal
def execute(cmd,cwd,env,fixture,key,source,real,goal,verdict,dest):
    if fixture.exists():shutil.rmtree(fixture)
    scratch=fixture/'scratch';briefs=scratch/'briefs';briefs.mkdir(parents=True)
    (scratch/'lanes').mkdir();tree=fixture/'tree';tree.mkdir()
    spec=real|{'lane':'sample','worktree':str(tree)}
    (scratch/'lanes/sample.json').write_text(json.dumps(spec));(briefs/'goal-artifact.yaml').write_bytes(goal)
    (briefs/'impl-op-w1-sample.stageB.md').write_bytes(source)
    flights=fixture/'flights';mirror='a'*24;jf='b'*24
    def result(fid,index,row):
        d=flights/fid/('attempt-'+str(index));d.mkdir(parents=True);(d/'result.json').write_text(json.dumps(row,ensure_ascii=False))
    result(mirror,1,verdict)
    child=env|dict(OP_SCRATCH=str(scratch),SSHX_HOME=str(flights),OP_NAME_PREFIX='research-',REGEN='0',ORCH_NOTE='',JF_FLIGHT='')
    args=['sample','quality',mirror]
    if key=='regenerate':child.pop('REGEN')
    if key=='numeric-judgement':
        result(mirror,2,{'conclusion':{'verdict':'old'}});result(mirror,10,{'conclusion':{'verdict':'revise','blocking_findings':['read the target']}})
        result(jf,3,{'conclusion':{'verdict':'reject','blocking_findings':[{'claim':'β','fix':'𝟛'},'other']}});child['JF_FLIGHT']=jf
    if key=='session-overrides':
        for block in BLOCKS:(briefs/(block+'-block.md')).write_bytes(('\n## session '+block+' µ\r\n').encode())
        note=fixture/'note.md';note.write_text('Session note Ω\n');child['ORCH_NOTE']=str(note)
    if key=='missing-judgement':child['JF_FLIGHT']=jf
    if key=='missing-mirror':args[-1]='f'*24
    if key=='bad-seat':args[1]='tests'
    if key=='bad-regen':child['REGEN']='later'
    if key=='missing-marker':(briefs/'impl-op-w1-sample.stageB.md').write_text('no marker\n')
    if key=='empty-conclusion':(flights/mirror/'attempt-1/result.json').write_text('{"verdict":"approve","conclusion":null}')
    # The archived waiter's DONE preset reads a completed result and exits without launching another flight.
    dispatch=key.startswith('dispatch-');record=fixture/'scratch/preset/research-implb-sample-r1'
    if dispatch:
        record.parent.mkdir(parents=True);record.write_text('DONE '+str(flights/mirror/'attempt-1/result.json')+'\n')
        if key=='dispatch-missing':args[-1]='f'*24
    initial=cwd;relative=key in ('note-from-caller','note-from-main')
    if relative:
        initial=fixture/'caller';initial.mkdir();(initial/'stage-b-note.md').write_text('NOTE_FROM_CALLER\n')
        child['ORCH_NOTE']='stage-b-note.md'
        if key=='note-from-main':(cwd/'stage-b-note.md').write_text('NOTE_FROM_MAIN\n')
    try:p=subprocess.run([*cmd,*args],cwd=initial,env=child,capture_output=True,timeout=240)
    finally:
        if relative:(cwd/'stage-b-note.md').unlink(missing_ok=True)
    dest.mkdir(parents=True)
    (dest/'stdout').write_bytes(p.stdout);(dest/'stderr').write_bytes(p.stderr)
    files={}
    for f in sorted(briefs.glob('*.md')):
        if f.name.startswith(('impl-op-w1-sample','mirror-check-sample')):
            shutil.copyfile(f,dest/f.name);files[f.name]=sha(f.read_bytes())
    row=dict(exit=p.returncode,stdout=sha(p.stdout),diagnostic=p.stderr.split(None,1)[0].decode() if p.stderr else '',files=files)
    if dispatch:
        row['preset_consumed']=not record.exists()
        assert (b'DISPATCH_EXIT=0' in p.stdout)==row['preset_consumed']
        if p.returncode==0:assert b'PRESET research-implb-sample-r1' in p.stdout and row['preset_consumed']
        else:assert p.returncode==11 and not row['preset_consumed']
    if relative:
        filled=(briefs/'impl-op-w1-sample.stageB.filled.md').read_text()
        assert ('NOTE_FROM_MAIN' in filled)==(key=='note-from-main') and 'NOTE_FROM_CALLER' not in filled
    return row
def qualifier(host,out,pins,mode,hist):
    out.mkdir(parents=True,exist_ok=True);p=host/PROFILE;current=p.read_bytes();guide=(host/GUIDE).read_text()
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    call,=re.findall(r'`(mise -C Meta/stage-b-preparation [^`\n]+ trureturing-scribe prepare-stage-b) LANE NYXID_SEAT MIRROR_FLIGHT`',guide)
    cmd=[str(host) if s=='$PWD' else s for s in shlex.split(call)];assert pins['manual']['url'] in guide
    project=Path(os.environ['RUNNER_TEMP'])/('stage-b-session-'+mode);project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    identity=program(host,env,pins['release']['platforms'][arch]);source,real,goal=source_brief(host,env,out)
    manual=pins['manual'];entry=hist/manual['entry'];fixture=project/'fixture';old=[sys.executable,str(entry),'--prepare']
    verdict=js(entry.parent/'briefgen/testdata/input.json')['mirror']
    def phase(label,command,cwd,child,keys=CASES):
        return {k:execute(command,cwd,child,fixture,k,source,real,goal,verdict,out/label/k) for k in keys}
    baseline=phase('historical',old,hist,env)
    dispatcher=['bash',str(hist/manual['script']),'--dispatch']
    before_boundary=phase('stages/original-dispatch',dispatcher,hist,env,['dispatch-done','dispatch-missing'])
    before_notes=phase('stages/original-notes',old,hist,env,['note-from-caller','note-from-main'])
    assert baseline['existing']['exit']==baseline['regenerate']['exit']==baseline['numeric-judgement']['exit']==0
    assert baseline['missing-mirror']['exit']==baseline['missing-judgement']['exit']==11 and len(baseline['missing-judgement']['files'])==2
    archive=hist/'tools';offline=hist/'offline-archive';archive.rename(offline)
    try:
        now=phase('selected',cmd,host,env)
        assert now==baseline,[(k,baseline[k],now[k]) for k in CASES if now[k]!=baseline[k]]
        p.write_text(pins['previous_profile']);before=program(host,env,pins['rollback_identity'][arch])
        rollback=phase('rollback',cmd,host,env,['existing'])['existing'];assert rollback['exit']==2 and len(rollback['files'])==1
        p.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==identity
        restored=phase('restored',cmd,host,env,['existing'])['existing'];assert restored==now['existing']
    finally:
        p.write_bytes(current);offline.rename(archive)
    script=hist/manual['script'];original=script.read_bytes()
    owner=lambda rev:raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+manual['script']+'?ref='+rev)
    selected,prior=owner(manual['head']),owner(manual['base']);assert selected.replace(manual['insert'].encode(),b'')==prior
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    for name in [PROFILE,*INHERITED]:
        dest=hist/name;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes((host/name).read_bytes())
    try:
        script.write_bytes(selected)
        public=phase('stages/public',old,hist,child,['existing','regenerate','missing-judgement'])
        assert all(v==now[k] for k,v in public.items())
        boundary=phase('stages/selected-dispatch',dispatcher,hist,child,['dispatch-done','dispatch-missing'])
        notes=phase('stages/selected-notes',old,hist,child,['note-from-caller','note-from-main'])
        assert boundary==before_boundary and notes==before_notes
        (hist/PROFILE).write_text(pins['previous_profile']);withdrawn=phase('stages/rollback',old,hist,child,['existing'])['existing'];assert withdrawn['exit']==2
        (hist/PROFILE).write_bytes(current);assert phase('stages/restored',old,hist,child,['existing'])['existing']==now['existing']
    finally:
        script.write_bytes(original)
        for name in [PROFILE,*INHERITED]:(hist/name).unlink(missing_ok=True)
    revision=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert revision==pins[mode]
    data=dict(revision=revision,mode=mode,selected=identity,rolled=before,rollback=rollback,restored=restored,normal=now,public=public,public_rollback=withdrawn,
        boundary=boundary,notes=notes,owner=manual['head'],source=sha(source),inputs={v:sha((host/v).read_bytes()) for v in [PROFILE,GUIDE,*INHERITED]},system=platform.system(),arch=platform.machine())
    save(out/'result.json',data);shutil.rmtree(project);return data
def verify_evidence(info,path):
    for mode in ('normal','joint'):
        folder=path if mode=='normal' else path/'joint';item=info if mode=='normal' else js(folder/'result.json')
        assert item['mode']==mode and info['inputs'][PROFILE]==item['inputs'][PROFILE] and item['rolled']!=item['selected']
        assert sha((folder/'source-brief.md').read_bytes())==item['source'] and len(item['normal'])==len(CASES)
        def check(d,entry):
            assert {p.name:sha(p.read_bytes()) for p in d.glob('*.md')}==entry['files']
            assert sha((d/'stdout').read_bytes())==entry['stdout'];err=(d/'stderr').read_bytes()
            assert (err.split(None,1)[0].decode() if err else '')==entry['diagnostic']
        for name,row in item['normal'].items():
            for phase in ('historical','selected'):check(folder/phase/name,row)
        for tag,bucket in [('dispatch','boundary'),('notes','notes')]:
            for k,rec in item[bucket].items():
                for source in ['original','selected']:check(folder/'stages'/(source+'-'+tag)/k,rec)
        assert item['boundary']['dispatch-done']['preset_consumed'] and not item['boundary']['dispatch-missing']['preset_consumed']
        for k,row in item['public'].items():assert row==item['normal'][k];check(folder/'stages/public'/k,row)
        assert item['restored']==item['normal']['existing'] and item['rollback']['exit']==item['public_rollback']['exit']==2
        for phase,row in [('rollback',item['rollback']),('restored',item['restored']),('stages/rollback',item['public_rollback']),('stages/restored',item['restored'])]:
            check(folder/phase/'existing',row)
def main():
    host,joint,binding,out=map(lambda v:Path(v).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins);row=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(row,out)
if __name__=='__main__':main()
