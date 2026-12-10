"""Recheck the actual generated mirror brief in the aggregate-free selected checkout."""
import hashlib
import json
import os
import platform
import shlex
import subprocess
import tempfile
from pathlib import Path

binding=json.loads((fixture/"direct-slot-inputs.json").read_bytes())
system="macos-26" if platform.system()=="Darwin" else "ubuntu-24.04-arm"
brief=(fixture/("direct-slot-brief-"+system+".md")).read_text()
command=binding["new"]
assert "`"+command+"`" in brief and "`Meta/direct-lean-slot/mise.toml` exists" in brief
assert not (host/"Meta/tools-release.json").exists() and not (host/"tools").exists()
module=binding["subject"]["module"]
assert sha256((host/(module.replace(".","/")+".lean")).read_bytes()).hexdigest()==binding["subject"]["source"]
stage=out/"direct-command"
stage.mkdir()
with tempfile.TemporaryDirectory(prefix="direct slots census ") as temporary:
    scratch=Path(temporary)
    settings=env|{"MISE_"+field+"_DIR":str(scratch/field) for field in ("DATA","CACHE","CONFIG","STATE")}
    argv=[str(host) if token=="$PWD" else token for token in shlex.split(command)]
    def run(name,args,expected=0):
        with (stage/(name+".stdout")).open("wb") as so,(stage/(name+".stderr")).open("wb") as se:
            rc=subprocess.run(args,cwd=host,env=settings,stdout=so,stderr=se).returncode
        assert rc==expected,(name,rc,(stage/(name+".stderr")).read_bytes()[-1600:])
        return (stage/(name+".stdout")).read_bytes()
    run("mathlib",["lake","exe","cache","get",*binding["subject"]["imports"]])
    run("build",["lake","build",module])
    proof=scratch/"proof.lean"
    proof.write_text(f"import {module}\n#check {module}.result\n#print axioms {module}.result\n")
    positive=run("proof",[*argv,"lake","env","lean",proof])
    assert positive==(fixture/("direct-slot-proof-"+system+".stdout")).read_bytes()
    negative=scratch/"bad-term.lean"
    negative.write_text(f"import {module}\nexample : False := True.intro\n")
    got=run("bad-term",[*argv,"lake","env","lean",negative],1)
    wanted=(fixture/("direct-slot-bad-term-"+system+".stdout")).read_bytes()
    marker=b"bad-term.lean:"
    assert got.count(marker)==wanted.count(marker)==1 and got.split(marker,1)[1]==wanted.split(marker,1)[1]
    binary=Path(run("which",["mise","-C",str(host/"Meta/direct-lean-slot"),"which","--tool",
        "http:trureturing-lean-direct","trureturing-lean-direct"]).decode().strip())
    signature=sha256(binary.read_bytes()).hexdigest()
    assert signature==binding["release"]["files"]["trureturing-lean-direct-"+("macos-aarch64" if system=="macos-26" else "linux-aarch64")]
    proof=dict(binary=signature,probe=sha256(positive).hexdigest(),reject=sha256(got.split(marker,1)[1]).hexdigest(),
               brief=sha256(brief.encode()).hexdigest(),source=binding["subject"]["source"])
    (stage/"receipt.json").write_text(json.dumps(proof,indent=2)+"\n")
assert not (host/"Meta/tools-release.json").exists() and not (host/"tools").exists()
