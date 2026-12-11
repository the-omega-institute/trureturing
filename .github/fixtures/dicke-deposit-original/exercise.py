"""Reproduce the removed accepted-record failure and surviving kernel data at PR 12761."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

host, number, destination = sys.argv[1:]
host = Path(host).resolve()
out = Path(destination).resolve()
out.mkdir(parents=True)
spec = json.loads(Path(__file__).with_name("historical.json").read_bytes())[number]
env = os.environ | {"WORK":str(out/"work"),"PYTHONDONTWRITEBYTECODE":"1"}


def run(label, args, code=0):
    with (out/(label+".stdout")).open("wb") as stdout, (out/(label+".stderr")).open("wb") as stderr:
        result = subprocess.run(args,cwd=host,env=env,stdout=stdout,stderr=stderr)
    assert result.returncode==code, (label,result.returncode,(out/(label+".stderr")).read_bytes()[-1700:])
    return (out/(label+".stdout")).read_bytes()


assert run("revision",["git","rev-parse","HEAD"]).decode().strip()==spec["head"]
run("upstream",["git","update-ref","refs/remotes/origin/dev",spec["base"]])
delta=run("delta",["git","diff","--name-status","origin/dev...HEAD"])
assert ("D\t"+spec["missing"]).encode() in delta and not (host/spec["missing"]).exists()
run("toolchain",["lake","env","lean","--version"])
needed=set()
available=set()
def visit(module):
    if module in available:return
    available.add(module)
    src=host/(module.replace(".","/")+".lean")
    if not src.exists():
        if module.startswith("Mathlib"):needed.add(module)
        return
    for line in src.read_text().splitlines():
        tokens=line.split("--",1)[0].split()
        if "import" in tokens[:2]:
            for dependency in tokens[tokens.index("import")+1:]:
                if dependency.startswith(("Mathlib","D5.")):visit(dependency)
for module in spec["modules"]:visit(module)
assert needed
run("mathlib",["lake","exe","cache","get",*sorted(needed)])
run("build",["lake","build",*spec["modules"]])
direct={}
tables={}
for module in spec["modules"]:
    suffix=module.rsplit(".",1)[1]
    result=out/(suffix+".json")
    script="tools/scripts/agent/deposit-evidence/"
    proof=run(suffix+"-extract",["bash",script+"proof-edges.sh",str(host),module,str(result)])
    assert b"EDGES_OK" in proof
    evidence=json.loads(result.read_bytes())
    assert evidence["module"]==module and evidence["kinds"] and "axioms" in evidence
    direct[module]=evidence
    table=run(suffix+"-table",["bash",script+"shapes.sh",str(host),module],1)
    message=(out/(suffix+"-table.stderr")).read_text()
    assert "EDGES_OK" in message and "FileNotFoundError" in message and spec["missing"] in message
    generated=Path(env["WORK"])/("edges-"+module.replace(".","_")+".json")
    assert generated.read_bytes()==result.read_bytes()
    tables[module]=table.decode()
(out/"proof.json").write_text(json.dumps(direct,sort_keys=True)+"\n")
(out/"table.stdout").write_text(json.dumps(tables,sort_keys=True)+"\n")
accepted=dict(pr=int(number),revision=spec["head"],modules={m:len(v["kinds"]) for m,v in direct.items()},
              missing=spec["missing"],edges=sha256((out/"proof.json").read_bytes()).hexdigest(),
              table=sha256((out/"table.stdout").read_bytes()).hexdigest())
(out/"accepted.json").write_text(json.dumps(accepted,indent=2)+"\n")
