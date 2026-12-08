"""Exercise the two documented research paths with immutable input and installed archives."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib

GUIDE="CLAUDE.md"
PROFILE=".config/mise/conf.d/search-brief.toml"
SKILL="skills/autonomous-research/SKILL.md"
OPEN="tools/scripts/agent/openproblem/"
LEGACY=OPEN+"render-search-brief.sh"
BASE="http:trureturing-search-brief"
SCRIBE="http:trureturing-scribe-search-brief"
PINS={
 "226":("v0.1.1-pr.226.346.g0a658f91eff9","52225403dac10bdc180239ddd139fea5f1e82e6efff4ef2bf6fef929096b8a40"),
 "229":("v0.1.1-pr.229.347.gae0a5e284599","0e9dee83bcc8a134be601e34d3eb8ad2df94bbf68c206de55a52f442e4205b52")}

def sha(data):
    return sha256(data).hexdigest()

def do(*args,cwd=None,env=None):
    return subprocess.check_output([str(a) for a in args],cwd=cwd,env=env)

def js(path,data):
    path.write_text(json.dumps(data,indent=2,ensure_ascii=False)+"\n")

def command_from(guide,argument):
    select, = (phrase for phrase in re.findall(r"`([^`]+)`",guide)
               if phrase.startswith("mise exec ") and phrase.endswith(" "+argument))
    return select.removesuffix(" "+argument).split()

def execute(host,cmd,args,env,out,directory,label,expected):
    out.write_bytes(b"already written\n")
    call=subprocess.run([*map(str,cmd),*map(str,args)],cwd=host,capture_output=True,env=env,timeout=240)
    assert call.returncode==expected,(label,call.returncode,call.stderr[-3000:])
    result=out.read_bytes()
    if expected!=0:assert result==b"already written\n",(label,result[:120])
    for suffix,data in (("md",result),("stdout",call.stdout),("stderr",call.stderr)):
        (directory/(label+"."+suffix)).write_bytes(data)
    return dict(exit=call.returncode,file=sha(result),stdout=sha(call.stdout),stderr=sha(call.stderr),bytes=len(result))

def qualify_host(host,output):
    host,output=Path(host).resolve(),Path(output).resolve()
    output.mkdir(parents=True,exist_ok=True)
    guide=(host/GUIDE).read_text()
    assert (host/'AGENTS.md').is_symlink() and os.readlink(host/'AGENTS.md')=='CLAUDE.md'
    positional=command_from(guide,"SEAT_ID OUT [deep|quick] [WINDOW]")
    codex=command_from(guide,"LETTER ROUND [deep|quick] [WINDOW]")
    assert positional==["mise","exec",BASE,"--","trureturing-search-brief"]
    assert codex==["mise","exec",BASE,SCRIBE,"--","trureturing-scribe","codex-search"]
    assert positional==command_from((host/SKILL).read_text(),"SEAT_ID OUT [deep|quick] [WINDOW]")
    p=host/PROFILE
    current=p.read_bytes()
    config=tomllib.loads(current.decode())["tools"]
    assert set(config)=={BASE,SCRIBE}
    assert not (host/"tools").exists()
    head=do("git","rev-parse","HEAD",cwd=host).decode().strip()
    actual_dev=do("git","ls-remote","--heads","https://github.com/the-omega-institute/trureturing.git","refs/heads/dev").split()[0].decode()
    with tempfile.TemporaryDirectory(dir=output.parent) as name:
        tmp=Path(name)
        frozen=tmp/"origin.git"
        do("git","init","--bare","--quiet",frozen)
        do("git","-C",frozen,"fetch","--no-tags","--filter=tree:0","--depth=1",
           "https://github.com/the-omega-institute/trureturing.git",actual_dev+":refs/heads/dev")
        do("git","-C",frozen,"symbolic-ref","HEAD","refs/heads/dev")
        # Each actual git fetch will resolve the same captured, public origin/dev.
        original_url=do("git","remote","get-url","origin",cwd=host).decode().strip()
        env=os.environ | {"GIT_CONFIG_COUNT":"1","GIT_CONFIG_KEY_0":"url."+str(frozen)+".insteadOf",
            "GIT_CONFIG_VALUE_0":original_url,"MISE_DATA_DIR":str(tmp/"mise-data"),
            "MISE_CACHE_DIR":str(tmp/"mise-cache"),"MISE_STATE_DIR":str(tmp/"mise-state"),
            "MISE_TRUSTED_CONFIG_PATHS":str(host),"MISE_CEILING_PATHS":str(host.parent),
            "MISE_ACTIVATE_AGGRESSIVE":"1","PYTHONDONTWRITEBYTECODE":"1"}
        git=shutil.which("git")
        gh=shutil.which("gh")
        assert git and gh
        snapshots=output/"queries"
        snapshots.mkdir(exist_ok=True)
        for q in ("Preregister","preregistration"):
            listing=do(gh,"issue","list","-R","the-omega-institute/trureturing","--state","open","--search",q+" in:title",
                       "--limit","500","--json","number,title")
            assert len(json.loads(listing))==500
            (snapshots/(q+".json")).write_bytes(listing)
        bins=tmp/"bin"
        bins.mkdir()
        shim=bins/"gh"
        shim.write_text("""#!/usr/bin/env python3
import json,os,sys
from pathlib import Path
a=sys.argv[1:]
assert a[:5]==['issue','list','--state','open','--search'] and a[6:11]==['--limit','500','--json','number,title','--jq'] and len(a)==12
query=a[5].split()[0]
assert query in ('Preregister','preregistration') and a[5]==query+' in:title'
if os.environ.get('BRIEF_FAIL_QUERY') and query=='preregistration':sys.exit(7)
for row in json.loads((Path(os.environ['BRIEF_QUERIES'])/(query+'.json')).read_bytes()):print('#'+str(row['number'])+' '+row['title'])
""")
        shim.chmod(0o755)
        scratch=tmp/"session"
        (scratch/"briefs").mkdir(parents=True)
        row=json.loads((snapshots/"Preregister.json").read_bytes())[0]
        excluded=scratch/"excluded.md"
        excluded.write_text("#"+str(row["number"])+" "+row["title"]+"\n")
        env.update(BRIEF_QUERIES=str(snapshots),OP_SCRATCH=str(scratch),OP_SEARCH_WORKTREE=str(host),
                   OP_SEARCH_OUTPUT_DIR=str(tmp/"results"),OP_CODEX_EXCLUSIONS=str(excluded),
                   OP_NAME_PREFIX="host-",PATH=str(bins)+os.pathsep+env["PATH"])
        posfile=scratch/"briefs/position.md"
        codfile=scratch/"briefs/codex-search-A-r1.md"
        records={}
        def phase(label,order,work,position,codexcmd):
            folder=output/label
            folder.mkdir(exist_ok=True)
            cases={
                "deep":(position,["research-seat",str(posfile),"deep"],posfile,{},0),
                "quick":(position,["nyxid-oracle:research",str(posfile),"quick","2611-2612"],posfile,{},0),
                "codex-deep":(codexcmd,["A","1","deep"],codfile,{},0),
                "codex-quick":(codexcmd,["A","1","quick","2611-2612"],codfile,{},0),
                "missing":(codexcmd,["A","1","deep"],codfile,{"OP_CODEX_EXCLUSIONS":""},11),
                "invalid":(codexcmd,["A","1","other"],codfile,{},13),
                "failed-query":(codexcmd,["A","1","quick","2611"],codfile,{"BRIEF_FAIL_QUERY":"1"},16),
                "restored":(codexcmd,["A","1","quick","2611-2612"],codfile,{},0)}
            results={}
            for key in order:
                cmd,args,path,extra,exit_code=cases[key]
                results[key]=execute(work,cmd,args,env|extra,path,folder,key,exit_code)
            records[label]=results
        allcases=("deep","quick","codex-deep","codex-quick","missing","invalid","failed-query","restored")
        for n,(tag,wanted) in PINS.items():
            historical=tmp/("historical-"+n)
            historical.mkdir()
            do("git","init","--quiet",cwd=historical)
            (historical/".git/objects/info/alternates").write_text(str(frozen/"objects")+"\n")
            (historical/".git/shallow").write_text(actual_dev+"\n")
            do("git","update-ref","refs/heads/dev",actual_dev,cwd=historical)
            do("git","symbolic-ref","HEAD","refs/heads/dev",cwd=historical)
            do("git","remote","add","origin",str(frozen),cwd=historical)
            released=historical/"trureturing-tools.tar.gz"
            do(gh,"release","download",tag,"-R","the-omega-institute/trureturing-tools","--pattern",released.name,"-O",released)
            assert sha(released.read_bytes())==wanted
            with tarfile.open(released) as a:
                for m in a:
                    if m.isfile() and m.name.startswith(OPEN):
                        assert ".." not in Path(m.name).parts
                        target=historical/m.name;target.parent.mkdir(parents=True,exist_ok=True)
                        target.write_bytes(a.extractfile(m).read());target.chmod(m.mode&0o777)
            phase(n,allcases,historical,["/bin/bash",LEGACY],["/bin/bash",LEGACY,"--codex"])
        phase("selected",allcases,host,positional,codex)
        for key in allcases:
            for item in ("exit","file","stdout","bytes"):
                assert records["selected"][key][item]==records["226"][key][item]==records["229"][key][item],(key,item)
        old,marker,_=current.rpartition(b"\n# Source ")
        assert marker
        assert set(tomllib.loads(old.decode())["tools"])=={BASE}
        p.write_bytes(old)
        try:
            before=env["MISE_DATA_DIR"]
            env["MISE_DATA_DIR"]=str(tmp/"withdrawn-mise")
            phase("withdrawn-positional",["quick"],host,positional,codex)
            codfile.write_bytes(b"before withdrawal\n")
            rejected=subprocess.run([*codex,"A","1","quick","2611-2612"],cwd=host,env=env,capture_output=True,timeout=180)
            assert rejected.returncode!=0 and codfile.read_bytes()==b"before withdrawal\n"
            (output/"withdrawn.stderr").write_bytes(rejected.stderr)
        finally:
            p.write_bytes(current)
            env["MISE_DATA_DIR"]=before
        phase("restored",["codex-deep","codex-quick"],host,positional,codex)
        for key in records["restored"]:
            for item in ("file","stdout","exit"):assert records["selected"][key][item]==records["restored"][key][item]
    return dict(revision=head,dev=actual_dev,system=platform.system(),arch=platform.machine(),
                inputs={k:sha((host/k).read_bytes()) for k in (GUIDE,PROFILE,SKILL)},records=records,
                tools_absent=not(host/"tools").exists(),withdrawn_exit=rejected.returncode,
                withdrawn_stderr=sha(rejected.stderr),historical=PINS,
                queries={q.name:sha(q.read_bytes()) for q in snapshots.iterdir()})

def verify_evidence(payload,dest):
    phases=payload["records"]
    assert set(phases)=={"226","229","selected","withdrawn-positional","restored"}
    assert payload["tools_absent"] and payload["withdrawn_exit"]!=0
    assert sha((dest/"withdrawn.stderr").read_bytes())==payload["withdrawn_stderr"]
    assert set(payload["queries"])=={"Preregister.json","preregistration.json"}
    for name,expected in payload["queries"].items():
        raw=(dest/"queries"/name).read_bytes()
        assert sha(raw)==expected and len(json.loads(raw))==500
    assert {k:tuple(v) for k,v in payload["historical"].items()}==PINS
    statuses={"deep":0,"quick":0,"codex-deep":0,"codex-quick":0,"missing":11,"invalid":13,"failed-query":16,"restored":0}
    for phase,rows in phases.items():
        keys={"quick"} if phase=="withdrawn-positional" else {"codex-quick","codex-deep"} if phase=="restored" else set(statuses)
        assert set(rows)==keys
        for case,row in rows.items():
            assert row["exit"]==statuses[case]
            for key,suffix in (("file","md"),("stdout","stdout"),("stderr","stderr")):
                b=(dest/phase/(case+"."+suffix)).read_bytes()
                assert sha(b)==row[key]
                if key=="file":
                    assert len(b)==row["bytes"] and (b==b"already written\n" if statuses[case] else len(b)>1000)
            for key in ("exit","file","stdout","bytes"):
                assert row[key]==phases["selected"][case][key]
