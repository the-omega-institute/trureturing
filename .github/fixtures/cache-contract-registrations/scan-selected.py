import tempfile
with tempfile.TemporaryDirectory(prefix="retired scan ") as tmp:
    scratch=Path(tmp)
    profile=host/"Meta/scan-template"
    assert not (host/"Meta/tools-release.json").exists() and not (host/"tools").exists()
    settings=env|{"MISE_"+part+"_DIR":str(scratch/part) for part in ("DATA","CACHE","CONFIG","STATE")}
    settings.update(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_YES="1",MISE_QUIET="1")
    tool="http:trureturing-scan-template"
    def call(args,expected):
        outcome=subprocess.run(args,env=settings,cwd=host,capture_output=True)
        assert outcome.returncode==expected,(args,outcome.returncode,outcome.stderr[-1800:])
        return outcome.stdout
    call(["mise","-C",str(profile),"install",tool],0)
    exe=Path(call(["mise","-C",str(profile),"which","--tool",tool,"trureturing-scan-template"],0).decode().strip())
    from hashlib import sha256
    assert sha256(exe.read_bytes()).hexdigest() in scan["probe"]["release"]["binaries"].values()
    target=out/"selected-scan";target.mkdir()
    for name,arg in [("projected-8420",fixture/"scan-probe/wave-83.json"),("documented-control",fixture/"scan-probe/repeated.json"),("selftest","--selftest")]:
        row=scan["probe"]["readings"][name]
        data=call([exe,arg],row["exit"])
        assert sha256(data).hexdigest()==row["stdout"]
        (target/(name+".stdout")).write_bytes(data)
    theory=scratch/"theory"
    spec=scan["probe"]["theory"]
    git("init","--quiet",str(theory))
    git("-C",str(theory),"fetch","--quiet","--depth=1","--filter=blob:none","--no-tags",
        "https://github.com/the-omega-institute/trureturing-source-theories.git",spec["head"])
    assert git("-C",str(theory),"rev-parse","FETCH_HEAD")==spec["head"]
    git("-C",str(theory),"checkout","FETCH_HEAD","--","Makefile","Meta/scan-template")
    assert (theory/"Meta/scan-template/mise.toml").read_bytes()==(profile/"mise.toml").read_bytes()
    settings["MISE_TRUSTED_CONFIG_PATHS"]=str(theory)
    checks={}
    for name,source,code in [("accept","wave-83.json",0),("reject","repeated.json",2)]:
        destination=theory/"scan input with spaces.json"
        shutil.copyfile(fixture/"scan-probe"/source,destination)
        proc=subprocess.run(["make","--no-print-directory","scan-template-check","SCAN_RESULT="+destination.name],
                            cwd=theory,env=settings,capture_output=True)
        assert proc.returncode==code and proc.stdout==(target/({"accept":"projected-8420","reject":"documented-control"}[name]+".stdout")).read_bytes()
        (target/("theory-"+name+".stdout")).write_bytes(proc.stdout)
        (target/("theory-"+name+".stderr")).write_bytes(proc.stderr)
        checks[name]=dict(exit=code,stdout=sha256(proc.stdout).hexdigest())
    (target/"theory-operator.json").write_text(json.dumps(dict(head=spec["head"],checks=checks)))
    assert not (host/"tools").exists()
