"""Exercise the published Stage A continuation from the public mirror-result entry."""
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

PROFILE="Meta/continuation-head/mise.toml"
GUIDE="skills/autonomous-research/SKILL.md"
TOOL="http:trureturing-scribe-continuation-head"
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

FLIGHT="a"*24
CASES=("success","owners","session","unicode","recent","empty","missing","malformed","invalid")
def execute(cmd,env,fixture,host,spec,key,out):
    if fixture.exists():shutil.rmtree(fixture)
    briefs=fixture/"briefs";briefs.mkdir(parents=True)
    flight=fixture/"flights"/FLIGHT;flight.mkdir(parents=True)
    sweep=briefs/"self-sweep-block.md"
    if key=="session":sweep.write_bytes("session sweep Ω\r\n".encode())
    target=fixture/"continuation.md";target.write_text("previous head\n")
    module=spec["module"]+".lean"
    source=(host/module).read_text().splitlines()
    index,line=next((i,line) for i,line in enumerate(source,1) if "theorem " in line)
    finding=dict(file_line=module+":"+str(index),claim=line.strip(),compiled_route={"module":module,"gid":spec["gid"]},fix="Compare the declaration against the public dossier.")
    rows=[finding]
    if key=="unicode":rows=[dict(locations="🍎"*305,compiled_route="Ω😀"*254,claim=["β",True],fix={"line":index})]
    if key=="empty":rows=[]
    if key=="malformed":rows=["malformed"]
    def result(n,value):
        d=flight/n;d.mkdir();(d/"result.json").write_text(json.dumps(value))
    if key!="missing":
        result("attempt-2",{"conclusion":{"blocking_findings":["earlier"]}})
        result("attempt-١٠" if key=="recent" else "attempt-10",{"conclusion":{"verdict":"reject","blocking_findings":rows}})
        (flight/"attempt-51").mkdir()
    args=[spec["lane"],"21288","r2",("bad-id" if key=="invalid" else FLIGHT),host,str(target)]
    if key=="owners":args+=[module,spec["gid"]]
    child=env|dict(OP_SCRATCH=str(fixture),SSHX_HOME=str(fixture/"flights"))
    p=subprocess.run(list(map(str,[*cmd,*args])),cwd=host,env=child,capture_output=True,timeout=120)
    out.mkdir(parents=True,exist_ok=True);(out/"stdout").write_bytes(p.stdout);(out/"stderr").write_bytes(p.stderr)
    value=target.read_bytes();(out/"continuation.md").write_bytes(value)
    return dict(exit=p.returncode,stdout=sha(p.stdout),diagnostic=p.stderr.split(None,1)[0].decode() if p.stderr else "",files={"continuation.md":sha(value)})

def qualifier(host,out,pins,mode,hist):
    out.mkdir(parents=True,exist_ok=True)
    assert not (host/"tools").exists() and (host/"Meta/tools-release.json").exists()==(mode=="normal")
    path=host/PROFILE;current=path.read_bytes();guide=(host/GUIDE).read_text();manual=pins["manual"]
    assert manual["url"] in guide and guide.count("`"+manual["command"]+"`")==1
    direct=[str(host) if arg=="$PWD" else arg for arg in shlex.split(manual["command"])[:-7]]
    project=Path(os.environ["RUNNER_TEMP"])/("continuation-"+mode);project.mkdir()
    env=os.environ|dict(MISE_DATA_DIR=str(project/"data"),MISE_CACHE_DIR=str(project/"cache"),MISE_STATE_DIR=str(project/"state"),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET="1",PYTHONDONTWRITEBYTECODE="1")
    arch={"Darwin":"macos-aarch64","Linux":"linux-aarch64"}[platform.system()]
    selected=program(host,env,pins["release"]["platforms"][arch]);_,spec,_,_,_=repository_case(host)
    (out/"source-brief.md").write_text(spec["target_md"]);save(out/"historical/spec.json",spec)
    script=hist/manual["entry"];old=[sys.executable,str(script)]
    fixture=project/"fixture"
    def phase(label,cmd,child,keys=CASES):
        return {key:execute(cmd,child,fixture,host,spec,key,out/label/key) for key in keys}
    baseline=phase("historical",old,env);before=phase("stages/original",old,env,("owners",))["owners"]
    assert before["exit"]==baseline["success"]["exit"]==0 and len(before["files"])==1
    assert baseline["malformed"]["exit"]==13 and baseline["recent"]["exit"]==0 and baseline["missing"]["exit"]==11
    archive=hist/"tools";off=hist/"removed-tools";archive.rename(off)
    try:
        now=phase("selected",direct,env)
        assert now==baseline,[(k,now[k],baseline[k]) for k in CASES if now[k]!=baseline[k]]
        path.write_text(pins["previous_profile"]);rolled=program(host,env,pins["rollback_identity"][arch])
        rollback=phase("rollback",direct,env,("success",))["success"]
        assert rollback["exit"]==2 and rollback["files"]=={"continuation.md":sha(b"previous head\n")}
        path.write_bytes(current);assert program(host,env,pins["release"]["platforms"][arch])==selected
        restored=phase("restored",direct,env,("success",))["success"];assert restored==now["success"]
    finally:
        path.write_bytes(current);off.rename(archive)
    new=raw("gh","api","-H","Accept: application/vnd.github.raw+json","repos/the-omega-institute/trureturing-tools/contents/"+manual["entry"]+"?ref="+manual["head"])
    old_source=script.read_bytes();marker=b"from common import Context, REPO, entry\n"
    assert old_source.count(marker)==new.count(marker)==1 and new.split(marker,1)[1]==old_source.split(marker,1)[1]
    installed=hist/PROFILE;installed.parent.mkdir(parents=True,exist_ok=True);installed.write_bytes(current)
    child=env|dict(MISE_TRUSTED_CONFIG_PATHS=str(hist),MISE_CEILING_PATHS=str(hist.parent))
    blocks=hist/ROOT/"templates/blocks";hidden=blocks.with_name("original-blocks-withdrawn");blocks.rename(hidden)
    try:
        script.write_bytes(new.split(marker,1)[0]+b'raise RuntimeError("old renderer withdrawn")\n')
        after=phase("stages/selected",old,child,("owners",))["owners"];assert after==before
        installed.write_text(pins["previous_profile"])
        withdrawn=phase("stages/rollback",old,child,("success",))["success"]
        assert withdrawn["exit"]==2 and withdrawn["files"]==rollback["files"]
        installed.write_bytes(current);assert phase("stages/restored",old,child,("owners",))["owners"]==after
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
        assert spec["gid"]=="D5/S3/Quantum/Optimization/GlobalZZGateTimeBound.result"
        def check(d,row):
            assert {p.name:sha(p.read_bytes()) for p in d.glob("*.md")}==row["files"]
            assert sha((d/"stdout").read_bytes() if (d/"stdout").exists() else b"")==row["stdout"]
            err=(d/"stderr").read_bytes() if (d/"stderr").exists() else b""
            assert (err.split(None,1)[0].decode() if err else "")==row["diagnostic"]
        for name,row in item["normal"].items():
            for phase in ("historical","selected"):check(folder/phase/name,row)
        assert item["restored"]==item["normal"]["success"] and item["rollback"]["exit"]==item["public_rollback"]["exit"]==2
        assert item["boundary"]==item["normal"]["owners"]
        for phase,row in [("rollback",item["rollback"]),("restored",item["restored"]),("stages/original",item["boundary"]),("stages/selected",item["boundary"]),("stages/rollback",item["public_rollback"]),("stages/restored",item["boundary"])]:
            check(folder/phase/("owners" if phase in ("stages/original","stages/selected","stages/restored") else "success"),row)

def main():
    host,joint,binding,out=map(lambda v:Path(v).resolve(),sys.argv[1:]);pins=js(binding)
    with tempfile.TemporaryDirectory(dir=out.parent) as name:
        hist=legacy(Path(name),pins);row=qualifier(host,out,pins,"normal",hist);qualifier(joint,out/"joint",pins,"joint",hist)
    verify_evidence(row,out)
if __name__=="__main__":main()
