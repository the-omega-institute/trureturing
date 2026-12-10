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

PROFILE="Meta/codex-review-round/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-codex-review-round"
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
CASES=('round-one','rework','padded','unicode','zero','missing','existing-rule','override','bad-rule','second-refusal')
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


def execute(command,env,fixture,cwd,tree,target_text,key,dest):
    if fixture.exists():shutil.rmtree(fixture)
    scratch=fixture/'scratch';briefs=scratch/'briefs';briefs.mkdir(parents=True)
    (briefs/'goal-artifact.yaml').write_text('GoalArtifact:\n  revisions:\n    - complete\n')
    target=fixture/'target.md';target.write_text(target_text)
    round_id={'rework':'2','padded':'002','unicode':'٢','zero':'0'}.get(key,'1')
    if key=='missing':target.unlink()
    if key=='existing-rule':(briefs/'review-readonly-block.md').write_text('\n## Import rule (binding, every lane)\nfrom local role\n')
    if key=='override':(briefs/'mirror-import-rule-block.md').write_bytes('\r\nSession import Ω\r\n'.encode())
    if key=='bad-rule':(briefs/'mirror-import-rule-block.md').write_bytes(b'\xff')
    child=env|dict(OP_SCRATCH=str(scratch),OP_NAME_PREFIX='review-')
    if key=='second-refusal':
        shim=fixture/'bin';shim.mkdir()
        fake=shim/'gh';fake.write_text('#!/bin/sh\ncase " $* " in *" headRefOid "*) if [ -f "$SECOND_PASS_STAMP" ]; then exit 24; fi; touch "$SECOND_PASS_STAMP";; esac\nexec "$ORIGINAL_REVIEW_GH" "$@"\n');fake.chmod(0o755)
        child.update(PATH=str(shim)+':'+child['PATH'],ORIGINAL_REVIEW_GH=shutil.which('gh',path=child['PATH']),SECOND_PASS_STAMP=str(fixture/'seen'))
    args=['sample',PR,BRANCH,str(tree),'implementation envelope λ',str(target),round_id]
    result=subprocess.run([*command,*args],cwd=cwd,env=child,capture_output=True,timeout=240)
    return record(dest,briefs,result)

def record(dest,briefs,p):
    dest.mkdir(parents=True);(dest/'stdout').write_bytes(p.stdout);(dest/'stderr').write_bytes(p.stderr)
    outputs={}
    for f in sorted(briefs.glob('review-sample-*.md')):
        shutil.copyfile(f,dest/f.name);outputs[f.name]=sha(f.read_bytes())
    return dict(exit=p.returncode,stdout=sha(p.stdout),diagnostic=p.stderr.split(None,1)[0].decode() if p.stderr else '',files=outputs)

def callers(hist,child,project,tree,target_text,mode,out):
    fixture=project/'caller-fixture'
    if fixture.exists():shutil.rmtree(fixture)
    scratch=fixture/'scratch';briefs=scratch/'briefs';briefs.mkdir(parents=True)
    (briefs/'goal-artifact.yaml').write_text('GoalArtifact:\n  revisions:\n    - complete\n')
    lanes=scratch/'lanes';lanes.mkdir();target=lanes/'sample.target.md';target.write_text(target_text)
    spec=dict(lane='sample',branch=BRANCH,worktree=str(tree),module='D5/Example',gid='D5/Example.result',title='Review',target_md=target_text,commit_subject='Review')
    (lanes/'sample.json').write_text(json.dumps(spec));logs=scratch/'logs';logs.mkdir()
    flight='a'*24;flights=fixture/'flights';result=flights/flight/'attempt-1/result.json';result.parent.mkdir(parents=True)
    result.write_text('{"conclusion":{"verdict":"done"}}\n');(logs/'implb-sample-r1.log').write_text('FLIGHT '+flight+'\n')
    env=child|dict(OP_SCRATCH=str(scratch),SSHX_HOME=str(flights),OP_NAME_PREFIX='review-',REAL_REVIEW_GIT=shutil.which('git',path=child['PATH']))
    if mode=='postb':
        # Use the completed canonical PR evidence for the watch input, with a depth-one fetch of the same named refs.
        controls=fixture/'bin';controls.mkdir();shim=controls/'git'
        shim.write_text('#!/bin/sh\nif [ "$1" = fetch ]; then shift; exec "$REAL_REVIEW_GIT" fetch --depth=1 --no-tags --filter=blob:none "$@"; fi\nexec "$REAL_REVIEW_GIT" "$@"\n');shim.chmod(0o755)
        env['PATH']=str(controls)+':'+env['PATH']
        makefile=hist/'Makefile';assert not makefile.exists()
        watch=fixture/'completed-pr.py'
        watch.write_text('import json,os,subprocess,sys\np,h=sys.argv[1:]\nassert p=="42564" and h=="7795b2a456ad2c135382aba46555405545ef6daf"\nrepo="repos/the-omega-institute/trureturing/"\ndef api(path):return json.loads(subprocess.check_output(["gh","api",repo+path]))\nrun=api("actions/runs/48473705860/attempts/1")\nassert run["head_sha"]==h and run["event"]=="pull_request" and run["conclusion"]=="success"\nj=api("actions/runs/48473705860/attempts/1/jobs?per_page=100")\nrequired,=[v for v in j["jobs"] if v["name"]=="required"]\nassert required["conclusion"]=="success" and required["head_sha"]==h\nprint("PR_WATCH_RESULT outcome=green pr="+p+" head="+h+" run=48473705860 required="+str(required["id"]))\n')
        env['COMPLETED_REVIEW_CHECK']=str(watch)
        makefile.write_text('pr-watch:\n\t@python3 "$$COMPLETED_REVIEW_CHECK" "$(PR)" "$(HEAD_SHA)"\n')
        try:p=subprocess.run(['/bin/bash',hist/ROOT/'briefgen/postb3.sh','sample',PR],cwd=hist,env=env,capture_output=True,timeout=240)
        finally:makefile.unlink()
        row=record(out,briefs,p)
        assert p.returncode==0 and p.stdout.rstrip().endswith(b'READY') and b'run=48473705860 required=' in p.stdout,(p.stdout,p.stderr)
    else:
        # Execute the exact rework call from the original runtime through its real Chain.python method.
        helper=fixture/'rework-call.py'
        helper.write_text('import ast,runpy,sys\nfrom pathlib import Path\nsource,lane,pr,tree,result,round_number=sys.argv[1:]\nchain=runpy.run_path(source)["Chain"](lane,tree)\nm=ast.parse(Path(source).read_text());stmt,=[s for s in ast.walk(m) if isinstance(s,ast.Expr) and isinstance(s.value,ast.Call) and isinstance(s.value.func,ast.Attribute) and s.value.func.attr=="python" and s.value.args and isinstance(s.value.args[0],ast.Constant) and s.value.args[0].value=="gen_review.py"]\nexec(compile(ast.Module(body=[stmt],type_ignores=[]),source,"exec"),globals())\nprint((chain.logs/("genreview-"+lane+"-r"+round_number+".log")).read_text(),end="")\n')
        p=subprocess.run([sys.executable,helper,hist/ROOT/'chains/runtime.py','sample',PR,tree,result,'2'],cwd=hist,env=env,capture_output=True,timeout=240)
        row=record(out,briefs,p);assert p.returncode==0,(p.stdout,p.stderr)
    assert len(row['files'])==6
    return row

def qualifier(host,out,pins,mode,hist):
    out.mkdir(parents=True,exist_ok=True);p=host/PROFILE;current=p.read_bytes();guide=(host/GUIDE).read_text()
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').exists()==(mode=='normal')
    call,=re.findall(r'`(mise -C Meta/codex-review-round [^`\n]+ trureturing-scribe prepare-codex-reviews) LANE PR BRANCH WORKTREE ENVELOPE TARGET ROUND`',guide)
    direct=[str(host) if arg=='$PWD' else arg for arg in shlex.split(call)]
    manual=pins['manual'];assert manual['url'] in guide
    project=Path(os.environ['RUNNER_TEMP'])/('numbered-review-'+mode);project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/'data'),MISE_CACHE_DIR=str(project/'cache'),MISE_STATE_DIR=str(project/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    arch={'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
    selected=program(host,env,pins['release']['platforms'][arch]);tree,binding=comparison_tree(project,env)
    target=repository_case(host)[1]['target_md'];(out/'source-brief.md').write_text(target)
    script=hist/manual['entry'];old=[sys.executable,str(script),'--codex3'];fixture=project/'fixture'
    def phase(label,cmd,child,keys=CASES):
        return {k:execute(cmd,child,fixture,host,tree,target,k,out/label/k) for k in keys}
    baseline=phase('historical',old,env)
    before={key:callers(hist,env,project,tree,target,key,out/'stages/original'/key) for key in ('postb','rework')}
    assert len(baseline['round-one']['files'])==6 and baseline['round-one']['exit']==0
    assert baseline['second-refusal']['exit']==3 and len(baseline['second-refusal']['files'])==5
    archive=hist/'tools';off=hist/'offline-archive';archive.rename(off)
    try:
        now=phase('selected',direct,env);assert now==baseline,[(k,now[k],baseline[k]) for k in CASES if now[k]!=baseline[k]]
        p.write_text(pins['previous_profile']);rolled=program(host,env,pins['rollback_identity'][arch])
        rollback=phase('rollback',direct,env,['round-one'])['round-one'];assert rollback['exit']==2 and not rollback['files']
        p.write_bytes(current);assert program(host,env,pins['release']['platforms'][arch])==selected
        restored=phase('restored',direct,env,['round-one'])['round-one'];assert restored==now['round-one']
    finally:
        p.write_bytes(current);off.rename(archive)
    def owner(revision,path):return raw('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing-tools/contents/'+path+'?ref='+revision)
    saved=script.read_bytes();updated=owner(manual['head'],manual['entry']);prior=owner(manual['base'],manual['entry'])
    assert updated.replace(manual['insert'].encode(),b'')==prior
    inherited=('Meta/review-preparation/mise.toml','Meta/review-briefs/mise.toml','Meta/review-revisions/mise.toml')
    for name in (PROFILE,*inherited):
        dest=hist/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes((host/name).read_bytes())
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    prior_shell=hist/ROOT/'briefgen/review.sh';hidden=prior_shell.with_suffix('.offline')
    import_rule=hist/ROOT/'templates/blocks/mirror-import-rule-block.md';imp_off=import_rule.with_suffix('.offline')
    try:
        begin=updated.index(b"        for nyx, roles in ");end=updated.index(b"        return 0\n",begin)
        script.write_bytes(updated[:begin]+b'        raise RuntimeError("numbered Python loop withdrawn")\n'+updated[end:])
        prior_shell.rename(hidden);import_rule.rename(imp_off)
        observed={key:callers(hist,child,project,tree,target,key,out/'stages/selected'/key) for key in ('postb','rework')}
        assert observed==before
        (hist/PROFILE).write_text(pins['previous_profile'])
        withdrawn=phase('stages/rollback',old,child,['round-one'])['round-one'];assert withdrawn['exit']==2 and not withdrawn['files']
        (hist/PROFILE).write_bytes(current)
        assert phase('stages/restored',old,child,['round-one'])['round-one']==restored
    finally:
        script.write_bytes(saved)
        if hidden.exists():hidden.rename(prior_shell)
        if imp_off.exists():imp_off.rename(import_rule)
        for name in (PROFILE,*inherited):(hist/name).unlink()
    rev=raw('git','rev-parse','HEAD',cwd=host).decode().strip();assert rev==pins[mode]
    result=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=rollback,restored=restored,normal=now,public_rollback=withdrawn,boundary=observed,comparison=binding,owner=manual['head'],source=sha(target.encode()),inputs={n:sha((host/n).read_bytes()) for n in (PROFILE,*inherited,GUIDE)},system=platform.system(),arch=platform.machine())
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
        assert item['restored']==item['normal']['round-one'] and item['rollback']['exit']==item['public_rollback']['exit']==2
        assert not item['rollback']['files'] and not item['public_rollback']['files']
        for phase,key,row in [('rollback','round-one',item['rollback']),('restored','round-one',item['restored']),('stages/rollback','round-one',item['public_rollback']),('stages/restored','round-one',item['restored'])]:
            check(folder/phase/key,row)


def main():
    host,joint,binding,out=map(lambda v:Path(v).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins);row=qualifier(host,out,pins,'normal',hist);qualifier(joint,out/'joint',pins,'joint',hist)
    verify_evidence(row,out)
if __name__=='__main__':main()
