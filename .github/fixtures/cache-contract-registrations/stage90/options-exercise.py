"""Replay the rule maintainer's command, then remove and restore only its profile."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,shlex,subprocess,sys
RULE="tools/scripts/agent/gen-judge-surface-git-options.py"
TABLE="tools/StrataLint.Engine/Rules/Trust/JudgeSurfaceGitOptionTables.cs"
PROGRAM="trureturing-git-option-tables"
def exercise(host,out,binding,inputs):
    host=Path(host).resolve();out=Path(out).resolve();out.mkdir(exist_ok=True,parents=True)
    profile=host/"Meta/git-option-tables/mise.toml"
    guide=(host/"docs/CONTRIBUTING.md").read_text()
    issue=binding["release"];command=binding["command"];pin=profile.read_bytes()
    def digest(data):return sha256(data).hexdigest()
    assert digest(pin)==binding["profile"]
    def git(*args,cwd):return subprocess.check_output(["git",*args],cwd=cwd,text=True).strip()
    phases=("initial","generate","clean","corrupt","restore","restored")
    result={}
    with TemporaryDirectory() as tmp:
        local=Path(tmp).resolve()
        env=os.environ|dict(LC_ALL="C",MANPAGER="cat",PAGER="cat",MISE_CEILING_PATHS=str(host.parent),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_YES="1",MISE_QUIET="1")
        for key in ("DATA","STATE","CONFIG","CACHE"):env["MISE_"+key+"_DIR"]=str(local/key)
        for label,(script,table) in inputs.items():
            assert digest(script)==binding["operator"] and digest(table)==binding["committed"]
            old=local/label/"original";new=local/label/"issued"
            for tree in (old,new):
                target=tree/TABLE;target.parent.mkdir(parents=True);target.write_bytes(table)
                git("init","-q",cwd=tree)
            origin=old/RULE;origin.parent.mkdir(parents=True);origin.write_bytes(script)
            states={}
            for phase in phases:
                check=phase not in ("generate","restore")
                if phase=="corrupt":
                    for tree in (old,new):
                        f=tree/TABLE;before=f.read_bytes();after=before.replace(b"OptionArity.Required",b"OptionArity.Invalid",1);assert before!=after;f.write_bytes(after)
                documented=command+(" --check" if check else "")
                assert "`"+documented+"`" in guide
                args=[str(host) if tok=="$PWD" else str(new) if tok=="TREE" else tok for tok in shlex.split(documented)]
                reference=subprocess.run([sys.executable,"-B",origin]+(["--check"] if check else []),cwd=old,env=env,capture_output=True)
                issued=subprocess.run(args,cwd=host,env=env,capture_output=True)
                assert (reference.returncode,reference.stdout,reference.stderr)==(issued.returncode,issued.stdout,issued.stderr),(phase,issued.stderr[:600],reference.stderr[:600])
                assert (old/TABLE).read_bytes()==(new/TABLE).read_bytes()
                assert issued.returncode in ((0,1) if phase=="initial" else (1,) if phase=="corrupt" else (0,))
                d=out/label/phase;d.mkdir(parents=True)
                for stream in ("stdout","stderr"):(d/stream).write_bytes(getattr(issued,stream))
                (d/"table.cs").write_bytes((new/TABLE).read_bytes())
                states[phase]=dict(exit=issued.returncode,stdout=digest(issued.stdout),stderr=digest(issued.stderr),table=digest((new/TABLE).read_bytes()))
            result[label]=states
        active=["mise","--quiet","-C",profile.parent,"which","--tool","http:"+PROGRAM,PROGRAM]
        binary=Path(subprocess.check_output(active,env=env,cwd=host,text=True).strip())
        bhash=digest(binary.read_bytes());assert bhash in issue["binaries"].values()
        profile.unlink()
        try:
            cold=env|{"MISE_"+k+"_DIR":str(local/("withdraw-"+k)) for k in ("DATA","STATE","CONFIG","CACHE")}
            missing=subprocess.run(active,env=cold,cwd=host,capture_output=True)
            assert missing.returncode!=0,(missing.stdout,missing.stderr)
            rollback=subprocess.run([sys.executable,"-B",origin,"--check"],env=cold,cwd=old,capture_output=True)
            assert rollback.returncode==0 and rollback.stdout==reference.stdout and rollback.stderr==reference.stderr
        finally:profile.write_bytes(pin)
        restored=subprocess.run(args,env=env,cwd=host,capture_output=True)
        assert restored.returncode==reference.returncode and restored.stdout==reference.stdout and restored.stderr==reference.stderr
    report=dict(cases=result,binary=bhash,profile=digest(pin),rollback=True,git=git("--version",cwd=host))
    (out/"verified.json").write_text(json.dumps(report,indent=2))
    return report
