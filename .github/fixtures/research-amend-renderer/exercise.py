"""Exercise the Chebyshev amendment on the actual admitted host using its released Make entry."""
from hashlib import sha256
from pathlib import Path
import json,os,re,subprocess
def exercise(fixture,out,host,reference,check_rollback):
    fixture=Path(fixture).resolve();host=Path(host).resolve();out=Path(out).resolve();out.mkdir(exist_ok=True)
    release=reference["release"];expected=reference["expected"]
    exe=["make","--no-print-directory","research-amend"]
    profile=host/"Meta/research-amend/mise.toml";renderer=host/"Meta/research-renderer-corpus/mise.toml"
    active=profile.read_bytes();renderer_pin=renderer.read_bytes()
    def git(*args):
        return subprocess.check_output(["git","-C",host,*args],text=True).strip()
    git("config","user.name","Research qualification");git("config","user.email","research-qualification@localhost")
    base=git("rev-parse","HEAD")
    scope=Path("Blueprint/D5/S3/Analytic/Chebyshev/PositivityThreshold.scribe.cs")
    md=Path("Blueprint/D5/S3/Analytic/Chebyshev/PositivityThreshold.md")
    lean=Path("D5/S3/Analytic/Chebyshev/PositivityThreshold.lean")
    originals={p:(host/p).read_bytes() for p in (scope,md,lean)}
    env=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":str(host),"MISE_CEILING_PATHS":str(host.parent),"MISE_YES":"1","MISE_QUIET":"1","PYTHONDONTWRITEBYTECODE":"1",
        "DOTNET_CLI_UI_LANGUAGE":"en-US","VSLANG":"1033","BASE":base,"PATHS":str(out/"scope.paths")}
    (out/"scope.paths").write_bytes(str(scope).encode()+b'\0')
    assert sha256(originals[scope]).hexdigest()==expected["selected-lean-refused"]["source"]
    assert sha256(originals[md]).hexdigest()==expected["selected-lean-refused"]["markdown"]
    previous=b"The question treated here is for which s";corrected=b"The question addressed here is for which s"
    for p in (scope,md):assert originals[p].count(previous)==1
    def filehash(path):return sha256((host/path).read_bytes()).hexdigest()
    def call(name,dirty,goal):
        start=git("rev-parse","HEAD");path=lean if dirty else scope
        (host/path).write_bytes(originals[path]+b"\n-- guard input\n" if dirty else originals[path].replace(previous,corrected))
        p=subprocess.run(exe,cwd=host,env=env,capture_output=True)
        for stream in ("stdout","stderr"):(out/(name+"."+stream)).write_bytes(getattr(p,stream))
        stages={k.decode():int(v) for k,v in re.findall(rb'^(EMIT1_EXIT|EMIT2_EXIT|SCRIBE_TEST_EXIT|AMEND_EXIT)=(\d+)',p.stdout,flags=re.M)}
        intended=expected[goal];assert (p.returncode,stages)==(2 if dirty else 0,intended["stages"]),(name,p.returncode,p.stdout,p.stderr)
        if dirty:
            assert b"AMEND_REFUSED_LEAN_CHANGED" in p.stdout and git("rev-parse","HEAD")==start
        else:
            assert set(git("diff","--name-only",start,"HEAD").splitlines())=={str(scope),str(md)}
            assert all((host/path).read_bytes()==originals[path].replace(previous,corrected) for path in (scope,md))
        result=dict(make_exit=p.returncode,exit=6 if dirty else p.returncode,stages=stages,source=filehash(scope),markdown=filehash(md))
        assert {k:result[k] for k in intended}==intended
        git("reset","--hard",start)
        return result
    git("commit","--allow-empty","-qm","Controlled prose-only amendment")
    records={}
    records["selected-lean-refused"]=call("selected-lean-refused",True,"selected-lean-refused")
    records["selected"]=call("selected",False,"selected")
    renderer.write_bytes((fixture/"rollback.toml").read_bytes())
    git("add","--",renderer);git("commit","-qm","Select previous Scribe renderer")
    records["rollback"]=call("rollback",False,"rollback")
    renderer.write_bytes(renderer_pin);git("add","--",renderer);git("commit","-qm","Restore the Scribe renderer")
    if check_rollback:
        profile.unlink();git("add","--",profile);git("commit","-qm","Withdraw only the independent amendment command")
        failure=subprocess.run(exe,cwd=host,env=env,capture_output=True)
        assert failure.returncode==2 and b'op-land-amend.sh' in failure.stderr,(failure.stdout,failure.stderr)
        profile.write_bytes(active);git("add","--",profile);git("commit","-qm","Restore only the independent amendment command")
    records["restored"]=call("restored",False,"restored")
    binary=Path(subprocess.check_output(["mise","--quiet","-C",profile.parent,"which","--tool","http:trureturing-research-amend","trureturing-research-amend"],cwd=host,env=env,text=True).strip())
    signature=filehash(binary)
    assert signature in release["binaries"].values()
    return dict(revision=base,records=records,command=signature,profile=sha256(active).hexdigest(),command_rollback=check_rollback)
