"""Render the implementation brief and execute its module lookup on the original research branch."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

host, previous, fixtures, out = [Path(v).resolve() for v in sys.argv[1:]]
out.mkdir(exist_ok=True, parents=True)
spec = json.loads((fixtures / "binding.json").read_bytes())
profile = Path("Meta/inflight-modules/mise.toml")
aggregate = Path("Meta/tools-release.json")
template = Path(spec["template"])
base = template.parents[1]
subject = spec["subject"]
name = "TrinomialOddDiagonalRationalSeries"
module = "D5/S1/Recurrence/Invariants/" + name
branch = "refs/remotes/origin/" + subject["branch"]

def digest(path):return sha256(path.read_bytes()).hexdigest()

def run(stage, name, argv, cwd, env=None, expected=0):
    folder=out/stage
    folder.mkdir(exist_ok=True)
    stdout=folder/(name+".stdout")
    stderr=folder/(name+".stderr")
    with stdout.open("wb") as so, stderr.open("wb") as se:
        result=subprocess.run(argv,cwd=cwd,env=env,stdout=so,stderr=se)
    assert result.returncode==expected,(stage,name,result.returncode,stderr.read_bytes()[-1200:])
    return stdout

def settings(stage):
    return os.environ | {"PYTHONDONTWRITEBYTECODE":"1","MISE_TRUSTED_CONFIG_PATHS":os.pathsep.join([str(host),str(previous)]),
        "MISE_CEILING_PATHS":str(host.parent),"MISE_ACTIVATE_AGGRESSIVE":"1"} | {
        "MISE_"+k+"_DIR":str(scratch/"mise"/stage/k) for k in ("DATA","CACHE","STATE","CONFIG")}

def install(stage, folder, pin, asset, hashes):
    archive=scratch/(stage+".tar.gz")
    with archive.open("wb") as dest:
        subprocess.run(["gh","api","--allow-escape-sequences","-H","Accept: application/octet-stream",
            "repos/the-omega-institute/trureturing-tools/releases/assets/"+str(asset)],stdout=dest,check=True)
    assert digest(archive)==pin["sha256"] and json.loads((folder/aggregate).read_bytes())==pin
    run(stage,"install",[sys.executable,"-I","-B",folder/".github/scripts/install-tools.py","--archive",archive],folder,settings("setup"))
    assert all(digest(folder/p)==h for p,h in hashes.items())

def render(stage,folder):
    work=scratch/stage
    briefs=work/"briefs";briefs.mkdir(parents=True)
    target=(folder/template).read_text()
    goal=target.split("## GoalArtifact (complete; cite in visible_inputs)\n```yaml\n",1)[1].split("\n```",1)[0]
    (briefs/"goal-artifact.yaml").write_text("GoalArtifact:\n"+"\n".join("  "+line for line in goal.splitlines())+"\n")
    lane=dict(lane="a077864",module=module,title="A077864",branch=subject["branch"],worktree=str(graph),gid=module+".result",
              target_md="Check incoming work on A077864.",commit_subject="A077864 mathematical research lane")
    data=work/"lane.json";data.write_text(json.dumps(lane))
    run(stage,"brief",[sys.executable,"-B",folder/base/"briefgen/lane_brief.py",work,data],folder,settings("setup"))
    emitted=briefs/"impl-op-w1-a077864.md"
    text=emitted.read_text()
    assert module in text and subject["branch"] in text and "inflight_mods.sh" in text
    assert (spec["new"] in text)==(folder==host)
    shutil.copyfile(emitted,out/stage/"implementation.md")
    return text

def exercise(stage,folder,brief):
    selected=(folder/profile).is_file()
    cmd=spec["new"] if selected else spec["old"]
    if selected:
        assert "`"+cmd+' "$PWD"`' in brief
    else:assert cmd.removeprefix("bash ") in brief
    command=[str(folder) if part=="$PWD" else part for part in shlex.split(cmd)]
    env=settings(stage)
    result={}
    for case,expected in (("absent",b""),("active",(name+"\n").encode()),("removed",b"")):
        if case=="active":git(graph,"update-ref",branch,subject["head"],"0"*40)
        if case=="removed":git(graph,"update-ref","-d",branch,subject["head"])
        artifact=run(stage,case,[*command,graph],folder,env);assert artifact.read_bytes()==expected
        redirected=run(stage,case+"-file",[*command,graph,"module-list"],folder,env)
        assert redirected.read_bytes()==b"" and (graph/"module-list").read_bytes()==expected
        result[case]=digest(artifact)
    if selected:
        binary=Path(run(stage,"which",["mise","-C",folder/profile.parent,"which","--tool","http:trureturing-inflight-modules",
                                "trureturing-inflight-modules"],folder,env).read_text().strip())
        binaries[stage]=digest(binary);assert binaries[stage] in spec["release"]["binaries"].values()
    return result

def git(repo,*args):return subprocess.check_output(["git","-C",repo,*args],text=True).strip()

with TemporaryDirectory(prefix="in-flight research ") as tmp:
    scratch=Path(tmp)
    graph=scratch/"graph.git";graph.mkdir()
    git(graph,"init","--bare","-q")
    origin=host.parent/"dispatch-graph"
    (graph/"objects/info/alternates").write_text(git(origin,"rev-parse","--path-format=absolute","--git-path","objects")+"\n")
    shallow=Path(git(origin,"rev-parse","--path-format=absolute","--git-path","shallow"))
    if shallow.is_file():shutil.copyfile(shallow,graph/"shallow")
    assert git(graph,"rev-parse",subject["head"]+"^")==subject["base"]
    git(graph,"update-ref","refs/remotes/origin/dev",subject["base"])
    for folder,expected in ((host,spec["head"]),(previous,spec["base"])):assert git(folder,"rev-parse","HEAD")==expected
    install("original",previous,spec["previous"],spec["old_asset"],spec["old_sources"])
    install("ordinary",host,spec["selected"],spec["new_asset"],spec["new_sources"])
    assert digest(host/profile)==spec["profile"] and not (previous/profile).exists()
    old=render("original",previous);new=render("ordinary",host)
    states={};binaries={}
    states["original"]=exercise("original",previous,old)
    states["ordinary"]=exercise("ordinary",host,new)
    raw=(host/profile).read_bytes();(host/profile).unlink()
    states["withdrawn"]=exercise("withdrawn",host,new)
    (host/profile).write_bytes(raw);states["restored"]=exercise("restored",host,new)
    (host/aggregate).unlink()
    (host/"tools").rename(scratch/"retired-tools")
    for path in (host/"build/tools-releases",):
        if path.exists():path.rename(scratch/"retired-releases")
    assert not (host/"tools").exists()
    states["independent"]=exercise("independent",host,new)
    assert all(row==states["original"] for row in states.values())
    (out/"accepted.json").write_text(json.dumps(dict(head=spec["head"],subject=subject["head"],states=states,binaries=binaries),indent=2)+"\n")
