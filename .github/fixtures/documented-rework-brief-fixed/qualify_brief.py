"""Exercise the published implementation rework brief and its original optional chain input."""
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

PROFILE="Meta/rework-brief/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-rework-brief"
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





PR='42564'
PR = 21369
HEAD = "81ee1c2b0e268e0d57f55e7b5e2f9816dea47007"
CASES = ("success","session","third","math","missing","literal","invalid-block")
CHAIN = """import ast,runpy,sys
from pathlib import Path
source,spec,lane,tree=sys.argv[1:]
scope=runpy.run_path(source)
chain=scope['Chain'](lane,tree)
target='rework-'+lane+'-r2'
args=['', '', '', '', '', '', '', spec]
node, = [n for n in ast.walk(ast.parse(Path(source).read_text())) if isinstance(n,ast.If) and ast.unparse(n.test)=='len(args) == 8' and "briefgen/rework_brief.py" in ast.unparse(n)]
scope.update(chain=chain,seat=target,args=args,lane=lane)
exec(compile(ast.Module(body=[node],type_ignores=[]),source,'exec'),scope)
"""

def real_spec(host):
    info=json.loads(raw("gh","pr","view",PR,"-R","the-omega-institute/trureturing","--json","title,headRefOid,headRefName,body"))
    assert info["headRefOid"]==HEAD
    rows=re.findall(r"^\| 1 \| `6ec5e6a45f` \| .+$",info["body"],re.M)
    assert len(rows)==3
    disposition,=re.findall(r"^Round 1 disposition:.+$",info["body"],re.M)
    tally,=re.findall(r"^Round 1 tally:.+$",info["body"],re.M)
    next_layout,=re.findall(r"^Round 2 seat layout on head .+$",info["body"],re.M)
    history=json.loads(raw("gh","api","repos/the-omega-institute/trureturing/pulls/"+str(PR)+"/commits?per_page=100"))
    titles={v["sha"]:v["commit"]["message"].splitlines()[0] for v in history}
    builder=titles["6ec5e6a45f386ed87c6217dbdd07e2d4607525a6"]
    source=titles["572ed5c831e9ee8103f3cde4e34b5664924993d9"]
    _,lane,goal,_,_=repository_case(host)
    return lane|dict(title=info["title"],branch=info["headRefName"],pr=PR,head=HEAD,fixes=disposition,
                     standing_rows=rows,tally_line=tally,next_layout_line=next_layout,next_round=2,commit_source=source,commit_builder=builder),goal

def execute(cmd,env,fixture,host,spec,goal,key,out,chain=False):
    if fixture.exists():shutil.rmtree(fixture)
    briefs=fixture/"briefs";briefs.mkdir(parents=True)
    lanes=fixture/"lanes";lanes.mkdir();lane=spec["lane"]
    original=lanes/("rework-"+lane+".json");values=dict(spec)
    (lanes/(lane+".json")).write_text(json.dumps(spec))
    (lanes/(lane+".target.md")).write_text(spec["target_md"])
    (briefs/"goal-artifact.yaml").write_bytes(goal)
    dest=briefs/("rework-"+lane+".md")
    if key=="session":
        (briefs/"actions-cache-block.md").write_bytes("session <PR> Ω\r\n".encode())
        (briefs/"rework-mirror-block.md").write_text("session mirror 😀\n")
    if key in ("third","math"):
        for i in (1,2):(lanes/(f"rework-{lane}-old{i}.json")).write_text("{}")
        dest.write_text("previous review\n")
        if key=="math":values["mathematical_defect"]={"reason":"incorrect implication"}
    if key=="missing":(briefs/"goal-artifact.yaml").unlink()
    if key=="literal":values["fixes"]="{{next_layout_line}} $1 Ω 😀"
    if key=="invalid-block":(briefs/"actions-cache-block.md").write_bytes(b"\xff")
    original.write_text(json.dumps(values))
    argv=[*cmd,original,lane,str(host)] if chain else [*cmd,original]
    p=subprocess.run(list(map(str,argv)),cwd=host,env=env|{"OP_SCRATCH":str(fixture)},capture_output=True,timeout=120)
    out.mkdir(parents=True,exist_ok=True)
    (out/"stdout").write_bytes(p.stdout);(out/"stderr").write_bytes(p.stderr)
    files={}
    for result in briefs.glob("rework-"+lane+"*.md"):
        value=result.read_bytes();(out/result.name).write_bytes(value);files[result.name]=sha(value)
    return dict(exit=p.returncode,stdout=sha(p.stdout),diagnostic=p.stderr.split(None,1)[0].decode() if p.stderr else "",files=files)

def qualifier(host,out,pins,mode,hist):
    out.mkdir(parents=True,exist_ok=True)
    assert not (host/"tools").exists() and (host/"Meta/tools-release.json").exists()==(mode=="normal")
    path=host/PROFILE;current=path.read_bytes();guide=(host/GUIDE).read_text();manual=pins["manual"]
    assert manual["url"] in guide and guide.count("`"+manual["command"]+"`")==1
    direct=[str(host) if arg=="$PWD" else arg for arg in shlex.split(manual["command"])[:-1]]
    project=Path(os.environ["RUNNER_TEMP"])/("rework-brief-"+mode);project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/"data"),MISE_CACHE_DIR=str(project/"cache"),MISE_STATE_DIR=str(project/"state"),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET="1",PYTHONDONTWRITEBYTECODE="1")
    arch={"Darwin":"macos-aarch64","Linux":"linux-aarch64"}[platform.system()]
    selected=program(host,env,pins["release"]["platforms"][arch]);spec,goal=real_spec(host)
    (out/"source-brief.md").write_text(spec["target_md"]);save(out/"historical/spec.json",spec)
    script=hist/manual["entry"];old=[sys.executable,str(script)]
    helper=project/"chain-call.py";helper.write_text(CHAIN)
    chain=[sys.executable,helper,hist/ROOT/"chains/runtime.py"]
    fixture=project/"fixture"
    def phase(label,cmd,child,keys=CASES,original_chain=False):
        return {key:execute(cmd,child,fixture,host,spec,goal,key,out/label/key,original_chain) for key in keys}
    baseline=phase("historical",old,env);before=phase("stages/original",chain,env,("success",),True)["success"]
    assert before["exit"]==baseline["success"]["exit"]==0 and len(before["files"])==2
    assert baseline["third"]["exit"]==13 and baseline["math"]["exit"]==0 and baseline["missing"]["exit"]==11
    archive=hist/"tools";off=hist/"removed-tools";archive.rename(off)
    try:
        now=phase("selected",direct,env)
        assert now==baseline,[(k,now[k],baseline[k]) for k in CASES if now[k]!=baseline[k]]
        path.write_text(pins["previous_profile"]);rolled=program(host,env,pins["rollback_identity"][arch])
        rollback=phase("rollback",direct,env,("success",))["success"]
        assert rollback["exit"]==2 and not rollback["files"]
        path.write_bytes(current);assert program(host,env,pins["release"]["platforms"][arch])==selected
        restored=phase("restored",direct,env,("success",))["success"];assert restored==now["success"]
    finally:
        path.write_bytes(current);off.rename(archive)
    new=raw("gh","api","-H","Accept: application/vnd.github.raw+json","repos/the-omega-institute/trureturing-tools/contents/"+manual["entry"]+"?ref="+manual["head"])
    old_source=script.read_bytes();marker=b"from common import fail\n"
    assert old_source.count(marker)==new.count(marker)==1 and new.split(marker,1)[1]==old_source.split(marker,1)[1]
    installed=hist/PROFILE;installed.parent.mkdir(parents=True,exist_ok=True);installed.write_bytes(current)
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    blocks=hist/ROOT/"templates/blocks";hidden=blocks.with_name("original-blocks-withdrawn");blocks.rename(hidden)
    try:
        script.write_bytes(new.split(marker,1)[0]+b'raise RuntimeError("old renderer withdrawn")\n')
        after=phase("stages/selected",chain,child,("success",),True)["success"];assert after==before
        installed.write_text(pins["previous_profile"])
        withdrawn=phase("stages/rollback",old,child,("success",))["success"]
        assert withdrawn["exit"]==2 and not withdrawn["files"]
        installed.write_bytes(current);assert phase("stages/restored",chain,child,("success",),True)["success"]==after
    finally:
        script.write_bytes(old_source);hidden.rename(blocks);installed.unlink()
    rev=raw("git","rev-parse","HEAD",cwd=host).decode().strip();assert rev==pins[mode]
    result=dict(revision=rev,mode=mode,selected=selected,rolled=rolled,rollback=rollback,restored=restored,normal=now,public_rollback=withdrawn,boundary=after,owner=manual["head"],
                source=sha(spec["target_md"].encode()),inputs={n:sha((host/n).read_bytes()) for n in (PROFILE,GUIDE)},system=platform.system(),arch=platform.machine())
    save(out/"result.json",result);shutil.rmtree(project);return result

def verify_evidence(info,path):
    for mode in ("normal","joint"):
        folder=path if mode=="normal" else path/"joint"
        item=info if mode=="normal" else js(folder/"result.json")
        assert item["mode"]==mode and info["inputs"][PROFILE]==item["inputs"][PROFILE] and item["rolled"]!=item["selected"]
        assert sha((folder/"source-brief.md").read_bytes())==item["source"] and set(item["normal"])==set(CASES)
        spec=js(folder/"historical/spec.json")
        assert spec["pr"]==PR and spec["head"]==HEAD and len(spec["standing_rows"])==3
        def check(d,row):
            assert {p.name:sha(p.read_bytes()) for p in d.glob("*.md")}==row["files"]
            assert sha((d/"stdout").read_bytes() if (d/"stdout").exists() else b"")==row["stdout"]
            err=(d/"stderr").read_bytes() if (d/"stderr").exists() else b""
            assert (err.split(None,1)[0].decode() if err else "")==row["diagnostic"]
        for name,row in item["normal"].items():
            for phase in ("historical","selected"):check(folder/phase/name,row)
        assert item["restored"]==item["normal"]["success"] and item["rollback"]["exit"]==item["public_rollback"]["exit"]==2
        assert len(item["boundary"]["files"])==2 and len(set(item["boundary"]["files"].values()))==1
        for phase,row in [("rollback",item["rollback"]),("restored",item["restored"]),("stages/original",item["boundary"]),("stages/selected",item["boundary"]),("stages/rollback",item["public_rollback"]),("stages/restored",item["boundary"])]:
            check(folder/phase/"success",row)

def main():
    host,joint,binding,out=map(lambda v:Path(v).resolve(),sys.argv[1:]);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins);row=qualifier(host,out,pins,"normal",hist);qualifier(joint,out/"joint",pins,"joint",hist)
    verify_evidence(row,out)
if __name__=="__main__":main()
