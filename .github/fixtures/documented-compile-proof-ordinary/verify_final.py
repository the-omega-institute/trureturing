"""Measure and compare the exact compiler diagnostics, renderer and revisions on each ARM host."""
from pathlib import Path
import hashlib,json,os,platform,re,shutil,subprocess,tempfile,tomllib

PROFILE="Meta/admission-compile-proof/mise.toml"
PREVIOUS="Meta/current-admission/mise.toml"
SPEC="docs/develop/spec/golden-ledger-repo-spec.md"
LOCK="Meta/tools-release.json"
CASES={"capability-proof":("CS7036","tools/tests/CompileFailProof/MissingCapability.cs"),
       "banned-api-proof":("RS0030","tools/tests/BannedApiCompileFailProof/BannedApiViolations.cs")}
TOOL="http:trureturing-admission"
def sha(b):return hashlib.sha256(b).hexdigest()

def extract(text,choice):
    code,path=CASES[choice]
    rows=[]
    for line in text.decode().splitlines():
        if ": error " not in line:continue
        hit=re.search(re.escape(Path(path).name)+r"\((\d+),(\d+)\): error "+code+r":",line)
        if not hit:rows.append(["other",line])
        else:
            assert code!="CS7036" or "metaClear" in line
            rows.append([code,int(hit[1]),int(hit[2])])
    return sorted({tuple(r) for r in rows},key=str)

def qualify_host(host,output):
    host=Path(host).resolve();output=Path(output);output.mkdir(parents=True,exist_ok=True)
    system,arch=platform.system(),platform.machine()
    env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_YES="1",MAKEFLAGS="--no-print-directory",DOTNET_NOLOGO="1",DOTNET_CLI_TELEMETRY_OPTOUT="1",MSBUILDDISABLENODEREUSE="1")
    def call(*args):return subprocess.check_output(args,cwd=host,env=env,text=True).strip()
    archived=host/"build/tools-releases";tools=host/"tools"
    pin=json.loads((host/LOCK).read_bytes())
    profile=(host/PROFILE).read_bytes()
    records={}
    def run(phase,choice):
        name=phase+"-"+choice;args=["make"]+(["-C","tools"] if phase.startswith("old") else [])+["compile-proof","PROOF="+choice]
        proc=subprocess.run(args,cwd=host,env=env,capture_output=True,timeout=600)
        for stream in ("stdout","stderr"):(output/(name+"."+stream)).write_bytes(getattr(proc,stream))
        records[name]=dict(argv=args,exit=proc.returncode,stdout=sha(proc.stdout),stderr=sha(proc.stderr))
    assert all(("`make compile-proof PROOF="+choice+"`") in (host/SPEC).read_text() for choice in CASES)
    call("python3",".github/scripts/install-tools.py","--archive-only")
    assert sha((archived/(pin["sha256"]+".tar.gz")).read_bytes())==pin["sha256"]
    call("mise","--quiet","-C","Meta/admission-compile-proof","install",TOOL)
    previous=(host/PREVIOUS).read_bytes()
    originals={}
    for choice,(_,rel) in CASES.items():
        run("old",choice);run("installed",choice)
        path=host/rel;raw=path.read_bytes()
        before,after=(b"            changes);",b"            changes, null!);") if choice=="capability-proof" else (b"// banned-api-proof",b"// unmarked")
        modified=raw.replace(before,after,1);assert modified!=raw
        originals[choice]=modified
        try:path.write_bytes(modified);run("old-mutation",choice)
        finally:path.write_bytes(raw)
    with tempfile.TemporaryDirectory(dir=output.parent) as stash:
        parked=Path(stash);tools.rename(parked/"tools");archived.rename(parked/"cache");(host/LOCK).rename(parked/"lock")
        for choice,(_,rel) in CASES.items():
            run("cold",choice)
            path=host/rel;path.parent.mkdir(parents=True)
            try:path.write_bytes(originals[choice]);run("cold-mutation",choice)
            finally:shutil.rmtree(tools)
        try:
            (host/PROFILE).write_bytes(previous)
            call("mise","--quiet","-C","Meta/admission-compile-proof","install",TOOL)
            for choice in CASES:run("rollback",choice)
        finally:(host/PROFILE).write_bytes(profile)
        for choice in CASES:run("restored",choice)
        assert not any(p.exists() for p in (tools,archived,host/LOCK))
    payload=dict(revision=call("git","rev-parse","HEAD"),system=system,arch=arch,records=records,archive=pin["sha256"],
        inputs={PROFILE:sha(profile),SPEC:sha((host/SPEC).read_bytes())},historical_source=pin["source_sha"])
    verify_evidence(payload,output)
    return payload

def verify_evidence(payload,dest):
    records=payload["records"]
    assert set(records)=={p+"-"+c for p in ("old","installed","old-mutation","cold","cold-mutation","rollback","restored") for c in CASES}
    for choice,(code,_) in CASES.items():
        old=None
        for phase in ("old","installed","old-mutation","cold","cold-mutation","rollback","restored"):
            name=phase+"-"+choice;item=records[name]
            out,err=((dest/(name+"."+s)).read_bytes() for s in ("stdout","stderr"))
            assert item["stdout"]==sha(out) and item["stderr"]==sha(err)
            assert item["argv"]==["make"]+(["-C","tools"] if phase.startswith("old") else [])+["compile-proof","PROOF="+choice]
            markers=[json.loads(s.removeprefix("EXPECTED_DIAGNOSTIC ")) for s in out.decode().splitlines() if s.startswith("EXPECTED_DIAGNOSTIC ")]
            if phase=="rollback":
                assert item["exit"]==2 and not markers and b"USAGE" in err
            elif phase.endswith("mutation"):
                assert item["exit"]==2 and not markers and ("COMPILATION_PROOF_FAILED "+choice).encode() in err
            else:
                assert item["exit"]==0 and not err and markers==[dict(proof=choice,diagnostic=code,status="matched",raw_exit=1)],(name,err,markers)
                diagnosed=extract(out,choice)
                assert diagnosed and all(e[0]==code for e in diagnosed)
                if phase=="old":old=diagnosed
                else:assert diagnosed==old
