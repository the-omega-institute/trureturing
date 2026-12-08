"""Run both documented compiler proofs at the actual aggregate-free revision."""
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile

PROFILE = "Meta/admission-compile-proof/mise.toml"
PREVIOUS = "Meta/current-admission/mise.toml"
SPEC = "docs/develop/spec/golden-ledger-repo-spec.md"
CASES = {"capability-proof":("CS7036","tools/tests/CompileFailProof/MissingCapability.cs"),
         "banned-api-proof":("RS0030","tools/tests/BannedApiCompileFailProof/BannedApiViolations.cs")}
RUNNERS = {("Linux","aarch64"):"ubuntu-24.04-arm",("Darwin","arm64"):"macos-26"}
TOOL = "http:trureturing-admission"
ABSENT = ("tools", "build/tools-releases", "Meta/tools-release.json")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def diagnostics(out, choice):
    code, source = CASES[choice]
    lines = [line for line in out.decode().splitlines() if ": error " in line]
    coordinates = set()
    for line in lines:
        match = re.search(re.escape(Path(source).name)+r"\((\d+),(\d+)\): error "+code+r":",line)
        assert match and (code!="CS7036" or "metaClear" in line),line
        coordinates.add(tuple(map(int,match.groups())))
    return [list(pair) for pair in sorted(coordinates)]


@contextmanager
def changed(path, data):
    before = path.read_bytes()
    assert before != data
    try:
        path.write_bytes(data)
        yield
    finally:
        path.write_bytes(before)


def qualify_checkout(root, output, reference):
    root, output=Path(root).resolve(),Path(output).resolve()
    output.mkdir(parents=True,exist_ok=True)
    system,arch=platform.system(),platform.machine()
    runner=RUNNERS[(system,arch)]
    revision=subprocess.check_output(["git","-C",root,"rev-parse","HEAD"],text=True).strip()
    actual={name:digest((root/name).read_bytes()) for name in reference["inputs"]}
    assert (revision,actual)==(reference["retired"],reference["inputs"])
    assert not subprocess.check_output(["git","-C",root,"ls-tree","HEAD","--","tools","Meta/tools-release.json"])
    def absent():
        assert not any(os.path.lexists(root/name) for name in ABSENT)
    absent()
    records={}
    env=os.environ|{"MAKEFLAGS":"--no-print-directory","MISE_YES":"1","MISE_TRUSTED_CONFIG_PATHS":str(root),
                    "DOTNET_NOLOGO":"1","DOTNET_CLI_TELEMETRY_OPTOUT":"1"}
    def mise(*args):
        return subprocess.check_output(["mise","--quiet","-C","Meta/admission-compile-proof",*args],cwd=root,env=env,text=True).strip()
    def run(state, choice):
        absent()
        name=state+"-"+choice
        command=["make","compile-proof","PROOF="+choice]
        result=subprocess.run(command,cwd=root,capture_output=True,env=env,timeout=600)
        for stream in ("stdout","stderr"):
            (output/(name+"."+stream)).write_bytes(getattr(result,stream))
        records[name]=dict(argv=command,exit=result.returncode,stdout=digest(result.stdout),stderr=digest(result.stderr))
    with tempfile.TemporaryDirectory(prefix="compile-proof-") as scratch:
        work=Path(scratch)
        for setting in ("MISE_DATA_DIR","MISE_CACHE_DIR","MISE_STATE_DIR"):
            env[setting]=str(work/setting.lower())
        mise("install",TOOL)
        installation=Path(mise("where",TOOL))
        binary=digest((installation/"trureturing-admission").read_bytes())
        assert binary==reference["platforms"][runner]["binary"]
        materials=installation/"compile-proof"
        for choice,(_,relative) in CASES.items():
            run("selected",choice)
            path=materials/relative
            original=path.read_bytes()
            assert digest(original)==reference["platforms"][runner]["sources"][choice]
            with changed(path,original+b"\n#error unrelated compiler rejection\n"):
                run("wrong-error",choice)
            before,after=(b"            changes);",b"            changes, null!);") if choice=="capability-proof" else (b"// banned-api-proof",b"// unmarked")
            assert before in original
            with changed(path,original.replace(before,after,1)):run("changed-fixture",choice)
        parked=work/"withdrawn-fixtures"
        materials.rename(parked)
        try:
            for choice in CASES:run("withdrawn",choice)
        finally:parked.rename(materials)
        with changed(root/PROFILE,(root/PREVIOUS).read_bytes()):
            mise("install",TOOL)
            for choice in CASES:run("rollback",choice)
        for choice in CASES:run("restored",choice)
    absent()
    assert {key:digest((root/key).read_bytes()) for key in actual}==actual
    payload=dict(revision=revision,system=system,arch=arch,inputs=actual,records=records,binary=binary,
                 historical=reference["platforms"][runner]["artifact_digest"],withdrawn=list(ABSENT))
    (output/"compile-proof-verified.json").write_text(json.dumps(payload,indent=2)+"\n")
    verify_evidence(payload,output,reference)
    return payload


def verify_evidence(payload,dest,reference):
    dest=Path(dest)
    assert json.loads((dest/"compile-proof-verified.json").read_bytes())==payload
    runner=RUNNERS[(payload["system"],payload["arch"])]
    expected=reference["platforms"][runner]
    assert payload["revision"]==reference["retired"] and payload["inputs"]==reference["inputs"]
    assert payload["binary"]==expected["binary"] and payload["historical"]==expected["artifact_digest"]
    assert payload["withdrawn"]==list(ABSENT)
    records=payload["records"]
    states=("selected","wrong-error","changed-fixture","withdrawn","rollback","restored")
    assert set(records)=={state+"-"+choice for choice in CASES for state in states}
    for choice,(code,_) in CASES.items():
        for state in states:
            name=state+"-"+choice;row=records[name]
            out,err=((dest/(name+"."+stream)).read_bytes() for stream in ("stdout","stderr"))
            assert row["argv"]==["make","compile-proof","PROOF="+choice]
            assert row["stdout"]==digest(out) and row["stderr"]==digest(err)
            markers=[json.loads(line.split(" ",1)[1]) for line in out.decode().splitlines() if line.startswith("EXPECTED_DIAGNOSTIC ")]
            if state in ("selected","restored"):
                assert row["exit"]==0 and not err
                assert markers==[dict(proof=choice,diagnostic=code,status="matched",raw_exit=1)]
                assert diagnostics(out,choice)==expected["coordinates"][choice]
            else:
                assert row["exit"]==2 and not markers
                reason=({"rollback":"USAGE", "withdrawn":"INFRASTRUCTURE_FAILURE compile-proof"}.get(state)
                        or "COMPILATION_PROOF_FAILED "+choice)
                assert reason.encode() in err,(state,choice,err)
