"""Exercise the research commands in a clean checkout and with each component withdrawn."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import shlex
import subprocess

fx=Path(__file__).resolve().parent
spec=json.loads((fx/"registration.json").read_bytes())
data=spec["native"]
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations/native"
out.mkdir()
assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()==spec["selected_tree"]
names={"curling":"curling-numbers","erdos-woods":"erdos-woods"}
guides={"curling":"Library/Words/chaffin2013curling.md","erdos-woods":"docs/reports/README.md"}
contents={k:Path("Meta",n,"mise.toml").read_bytes() for k,n in names.items()}
commands={}
for name,guide in guides.items():
    prefix,=re.findall(r"`(mise -C Meta/[^\n`]+)`",Path(guide).read_text())
    argv=shlex.split(prefix)
    assert argv[:2]==["mise","-C"] and argv[2]=="Meta/"+names[name] and argv[3:7]==["exec","http:trureturing-"+names[name],"--","trureturing-"+names[name]]
    commands[name]=argv
assert commands["curling"][7:]==["12"] and commands["erdos-woods"][7:]==["--steps","2","--limit","2000"]
commands["three"]=commands["erdos-woods"][:7]+["--steps","3","--limit","200000"]
expected={"curling":(fx/"expected-curling.txt").read_bytes(),"erdos-woods":b"2 8\n6 48\n14 224\n30 960\n75 1215\n","three":b""}
summary={}
with TemporaryDirectory() as temp:
    for stage,drop in (("selected",None),("withdraw-curling","curling"),("restore-curling",None),("withdraw-erdos","erdos-woods"),("restored",None)):
        stage_dir=out/stage
        stage_dir.mkdir()
        for k,n in names.items():
            pin=Path("Meta",n,"mise.toml")
            if k==drop:pin.unlink()
            else:pin.write_bytes(contents[k])
        readings={}
        for key,args in commands.items():
            component="erdos-woods" if key=="three" else key
            failed=component==drop
            env=os.environ|{f"MISE_{k}_DIR":str(Path(temp)/stage/k.lower()) for k in ("DATA","CACHE","STATE","CONFIG")}
            env.update(MISE_TRUSTED_CONFIG_PATHS=str(Path.cwd()),MISE_QUIET="1",MISE_ACTIVATE_AGGRESSIVE="1",MISE_YES="1")
            if failed:env["MISE_OFFLINE"]="1"
            result=subprocess.run(args,capture_output=True,env=env,timeout=500)
            (stage_dir/(key+".stdout")).write_bytes(result.stdout)
            (stage_dir/(key+".stderr")).write_bytes(result.stderr)
            assert (result.returncode!=0)==failed,(stage,key,result.stderr[-1000:])
            row=dict(code=result.returncode,stdout=sha256(result.stdout).hexdigest())
            if failed:
                assert not result.stdout and result.stderr
            else:
                assert result.stdout==expected[key]
                if component=="erdos-woods":
                    assert re.search(rb"pairs="+(b"0" if key=="three" else b"5")+rb" peak_rss_kb=[1-9]\d*\n$",result.stderr)
                path=subprocess.check_output(args[:3]+["which","--tool",args[4],args[6]],env=env,text=True).strip()
                row["binary"]=sha256(Path(path).read_bytes()).hexdigest()
                assert row["binary"] in data[component]["release"]["binaries"].values()
            readings[key]=row
        summary[stage]=readings
assert summary["selected"]==summary["restore-curling"]==summary["restored"]
assert not subprocess.check_output(["git","status","--porcelain"])
(out/"accepted.json").write_text(json.dumps(summary,indent=2)+"\n")
