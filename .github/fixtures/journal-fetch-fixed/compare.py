"""Read each public index once, then compare the native and historical operators on the same bytes."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import shutil
import subprocess
import sys

exe, predecessor = [Path(x).resolve() for x in sys.argv[1:]]
assert sha256(predecessor.read_bytes()).hexdigest() == "b8bd718f642ad48e38530f25e0747d96007a4ca79c05cc21c5ccc5e20eefc932"
volumes = json.loads(Path(__file__).with_name("round73.json").read_bytes())

def check(args, env, cwd):
    return subprocess.run(args, env=env, cwd=cwd, capture_output=True, timeout=180)

def fetch(url, target):
    subprocess.run(["curl","--fail","-sSL","--max-time","90","--retry","3",url,"-o",target],check=True)

def cases(cache, folder, shim, receipts):
    def read_index(key, spec):
        temp=cache/(key+".html")
        if not temp.exists():fetch(spec["index"],temp)
        encoded=temp.read_bytes()
        number=key.removeprefix("jis").removeprefix("integers")
        if key.startswith("jis"):
            selected=sorted(set(re.findall(rb"VOL"+number.encode()+rb"/[A-Za-z0-9]+/[A-Za-z0-9]+\.html",encoded)))
            links=[p.decode()[:-5]+".pdf" for p in selected]
        else:
            links=sorted(set(v.decode() for v in re.findall(rb"https://math\.colgate\.edu/~integers/[a-z]+[0-9]+/[a-z]+[0-9]+\.pdf",encoded)))
        assert set(spec["paths"])<=set(links)
        return temp,links
    for key,spec in volumes.items():
        index,links=read_index(key,spec)
        jis=key.startswith("jis")
        group="jis" if jis else "integers"
        number=key.removeprefix(group);tag=key.upper()
        routes={spec["index"]:str(index)}
        for path in spec["paths"]:
            url="https://cs.uwaterloo.ca/journals/JIS/"+path if jis else path
            target=cache/(key+"-"+path.split("/")[-1])
            if not target.exists():fetch(url,target)
            assert target.read_bytes().startswith(b"%PDF-")
            routes[url]=str(target)
        def name(link):
            stem=link.replace("/","_") if jis else link.rsplit("/",1)[-1]
            return tag+"_"+stem.removesuffix(".pdf")+".txt"
        work=folder/("volume with spaces "+number)
        for phase,program in [("original",["bash",predecessor]),("native",[exe])]:
            if work.exists():shutil.rmtree(work)
            work.mkdir()
            for p in set(links)-set(spec["paths"]):(work/name(p)).write_text("retained\n")
            log=folder/"requests";log.write_text("")
            route=folder/"route.json";route.write_text(json.dumps(routes))
            env=os.environ|dict(PATH=str(shim)+os.pathsep+os.environ["PATH"],JOURNAL_ROUTES=str(route),JOURNAL_REQUESTS=str(log),LC_ALL="C")
            args=program+[group,number,work]
            result=check(args,env,folder)
            assert result.returncode==0 and not result.stderr,(result.returncode,result.stderr)
            expected_count=f"extracted={len(links)} directory=".encode()
            assert result.stdout.startswith(expected_count),(phase,key,result.stdout,len(links))
            reported=Path(os.fsdecode(result.stdout[len(expected_count):].rstrip(b"\n")))
            assert reported.samefile(work),(phase,key,reported,work)
            if phase=="original":before_stdout=result.stdout
            else:assert result.stdout==before_stdout,(key,before_stdout,result.stdout)
            assert (work/(tag+".paths")).read_text().splitlines()==links
            files={p.name:sha256(p.read_bytes()).hexdigest() for p in work.iterdir()}
            assert all((work/name(p)).stat().st_size>2000 for p in spec["paths"])
            assert not list(work.glob("*.pdf"))
            first=log.read_text().splitlines()
            assert len(first)==1+len(spec["paths"]) and set(first)==set(routes)
            replay=check(args,env,folder)
            assert replay.stdout==result.stdout and replay.returncode==0 and not replay.stderr
            assert log.read_text().splitlines()==first+[spec["index"]]
            assert files=={p.name:sha256(p.read_bytes()).hexdigest() for p in work.iterdir()}
            if phase=="original":baseline=files
            else:assert files==baseline
        receipts[key]={"indices":len(links),"papers":{p:baseline[name(p)] for p in spec["paths"]}}

with TemporaryDirectory(prefix="journal-volume-operator ") as tmp:
    root=Path(tmp);cache=root/"cache";cache.mkdir();shim=root/"transport";shim.mkdir()
    tool=shim/"curl"
    tool.write_text("#!"+sys.executable+"\n"+"""import json,os,shutil,sys
from pathlib import Path
args=sys.argv[1:]
url=args[args.index('-o')-1]
target=Path(args[args.index('-o')+1])
with open(os.environ['JOURNAL_REQUESTS'],'a') as log:log.write(url+'\\n')
source=json.loads(Path(os.environ['JOURNAL_ROUTES']).read_bytes()).get(url)
if not source:raise SystemExit(22)
shutil.copyfile(source,target)
""")
    tool.chmod(0o755)
    outcomes={}
    cases(cache,root,shim,outcomes)
    index="https://math.colgate.edu/~integers/vol24.html"
    first="https://math.colgate.edu/~integers/y104/y104.pdf"
    second="https://math.colgate.edu/~integers/y81/y81.pdf"
    for mode in ("bad-index","empty","bad-pdf","missing-one"):
        route=root/"fault.json";log=root/"fault.log";page=root/"fault.html";bad=root/"invalid.pdf"
        bad.write_text("invalid pdf")
        page.write_text("" if mode=="empty" else first+" "+second)
        mapping={} if mode=="bad-index" else {index:str(page),first:str(bad if mode=="bad-pdf" else cache/"integers24-y104.pdf")}
        route.write_text(json.dumps(mapping))
        env=os.environ|dict(PATH=str(shim)+os.pathsep+os.environ["PATH"],JOURNAL_ROUTES=str(route),JOURNAL_REQUESTS=str(log))
        directory=root/"incomplete";before=None
        for command in (["bash",predecessor],[exe]):
            directory.mkdir();result=check(command+["integers","24",directory],env,root)
            files=sorted(p.name for p in directory.iterdir())
            if mode=="bad-index":assert result.returncode==2 and b"cannot fetch" in result.stderr
            elif mode=="empty":assert result.returncode==1
            else:assert result.returncode==0
            reading=(result.returncode,result.stdout,result.stderr,files)
            if before is not None:assert before==reading,(mode,before,reading)
            before=reading;shutil.rmtree(directory)
    alias=root/"operator alias"
    alias.symlink_to(root,target_is_directory=True)
    index_file=root/"links.html"
    index_file.write_text(first)
    routes=root/"alias-route.json";routes.write_text(json.dumps({index:str(index_file),first:str(cache/"integers24-y104.pdf")}))
    settings=os.environ|dict(PATH=str(shim)+os.pathsep+os.environ["PATH"],JOURNAL_ROUTES=str(routes),JOURNAL_REQUESTS=str(root/"alias-requests"))
    expect=None
    for command in (["bash",predecessor],[exe]):
        out=alias/"pdf excerpts"
        result=check(command+["integers","24",out],settings,root)
        assert result.returncode==0 and str(out).encode() in result.stdout,result
        if expect is not None:assert result.stdout==expect
        expect=result.stdout
        shutil.rmtree(out)
    for args in [[],["jis",""],["jis","../2"],["other","24"]]:
        original=check(["bash",predecessor,*args],os.environ,root)
        got=check([exe,*args],os.environ,root)
        assert original.returncode==got.returncode==2 and original.stderr==got.stderr
    print(json.dumps(outcomes,sort_keys=True))
    print("PASS six publisher indexes, seven extracted papers, resume and four partial-volume cases")
