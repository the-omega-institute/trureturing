"""Run the selected structural checks against a checkout after aggregate retirement."""
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile
import xml.etree.ElementTree as ET

PROFILE = "Meta/admission-check-fast/mise.toml"
PREVIOUS = "Meta/current-admission/mise.toml"
SPEC = "docs/develop/spec/golden-ledger-repo-spec.md"
DOCS = {"CLAUDE.md":2, "agents/CONTEXT.md":1, "docs/CONTRIBUTING.md":1, SPEC:2}
TOOL = "http:trureturing-admission"
ABSENT = ("tools","build/tools-releases","Meta/tools-release.json")
RUNNERS = {("Linux","aarch64"):"ubuntu-24.04-arm",("Darwin","arm64"):"macos-26"}
MATERIAL = "check-fast/tools/TestSupport/StrataLint.TestSupport/TemporaryFileSystem.cs"
CASE = "StrataLint.ArchitectureTests.RepositoryIoAccessPolicyTests.TemporaryFileSystemEveryPathBearingApiRoutesThroughEnsureTemporaryPath"
STATES = ("selected","missing-guard","partial-filter","withdrawn","rollback","restored")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def results(folder):
    cases = []
    for path in sorted(folder.rglob("*.trx")):
        doc=ET.parse(path)
        identities={x.get("id"):x.find("{*}TestMethod").attrib["codeBase"] for x in doc.findall(".//{*}UnitTest")}
        for test in doc.findall(".//{*}UnitTestResult"):
            cases.append([Path(identities[test.attrib["testId"]]).stem,test.attrib["testName"],test.attrib["outcome"]])
    return sorted(cases)


@contextmanager
def changed(path, new):
    old=path.read_bytes()
    assert old!=new
    try:
        path.write_bytes(new)
        yield
    finally:
        path.write_bytes(old)


def qualify_checkout(root, output, reference):
    root,output=Path(root).resolve(),Path(output).resolve()
    output.mkdir(parents=True,exist_ok=True)
    system,arch=platform.system(),platform.machine()
    expected=reference["platforms"][RUNNERS[(system,arch)]]
    inputs={name:digest((root/name).read_bytes()) for name in reference["inputs"]}
    revision=subprocess.check_output(["git","-C",root,"rev-parse","HEAD"],text=True).strip()
    assert (revision,inputs)==(reference["retired"],reference["inputs"])
    assert not subprocess.check_output(["git","-C",root,"ls-tree","HEAD","--","tools","Meta/tools-release.json"])
    def absent():
        assert not any(os.path.lexists(root/p) for p in ABSENT)
    absent()
    env=os.environ|dict(MAKEFLAGS="--no-print-directory",MISE_YES="1",MISE_TRUSTED_CONFIG_PATHS=str(root),
                        DOTNET_NOLOGO="1",DOTNET_CLI_TELEMETRY_OPTOUT="1")
    records={}
    def mise(*args):
        return subprocess.check_output(["mise","--quiet","-C",str(Path(PROFILE).parent),*args],cwd=root,env=env,text=True).strip()
    def run(state):
        absent()
        argv=["make","check-fast"]
        directory=output/(state+"-trx")
        result=subprocess.run(argv,cwd=root,env=env|{"TEST_RESULTS_DIRECTORY":str(directory)},capture_output=True,timeout=420)
        for stream in ("stdout","stderr"):
            (output/(state+"."+stream)).write_bytes(getattr(result,stream))
        records[state]=dict(argv=argv,exit=result.returncode,stdout=digest(result.stdout),stderr=digest(result.stderr),cases=results(directory))
    with tempfile.TemporaryDirectory(prefix="check-fast-") as temp:
        work=Path(temp)
        for setting in ("MISE_DATA_DIR","MISE_CACHE_DIR","MISE_STATE_DIR"):
            env[setting]=str(work/setting.lower())
        mise("install",TOOL)
        installed=Path(mise("where",TOOL))
        binary=digest((installed/"trureturing-admission").read_bytes())
        assert binary==expected["binary"]
        material=installed/MATERIAL
        old=material.read_bytes()
        assert digest(old)==expected["material"]
        run("selected")
        with changed(material,old.replace(b"System.IO.File.Exists(EnsureTemporaryPath(path))",b"System.IO.File.Exists(path)",1)):
            run("missing-guard")
        makefile=root/"Makefile"
        with changed(makefile,makefile.read_bytes().replace(b"FullyQualifiedName~StrataLint.ArchitectureTests.BannedApiCoverageTests|",b"",1)):
            run("partial-filter")
        directory=installed/"check-fast"
        directory.rename(work/"withdrawn")
        try:run("withdrawn")
        finally:(work/"withdrawn").rename(directory)
        with changed(root/PROFILE,(root/PREVIOUS).read_bytes()):
            mise("install",TOOL)
            run("rollback")
        run("restored")
    absent()
    assert {k:digest((root/k).read_bytes()) for k in inputs}==inputs
    payload=dict(revision=revision,system=system,arch=arch,inputs=inputs,records=records,binary=binary,
                 historical=expected["artifact_digest"],withdrawn=list(ABSENT))
    (output/"check-fast-verified.json").write_text(json.dumps(payload,indent=2)+"\n")
    verify_evidence(payload,output,reference)
    return payload


def verify_evidence(payload,dest,reference):
    dest=Path(dest)
    assert json.loads((dest/"check-fast-verified.json").read_bytes())==payload
    expected=reference["platforms"][RUNNERS[(payload["system"],payload["arch"])]]
    assert (payload["revision"],payload["inputs"])==(reference["retired"],reference["inputs"])
    assert (payload["binary"],payload["historical"])==(expected["binary"],expected["artifact_digest"])
    assert payload["withdrawn"]==list(ABSENT) and set(payload["records"])==set(STATES)
    for state in STATES:
        row=payload["records"][state]
        out,err=((dest/(state+"."+stream)).read_bytes() for stream in ("stdout","stderr"))
        assert row["argv"]==["make","check-fast"] and (row["stdout"],row["stderr"])==(digest(out),digest(err))
        cases=results(dest/(state+"-trx"))
        assert cases==row["cases"]
        if state in ("selected","restored"):
            assert row["exit"]==0 and cases==expected["cases"] and b"TEST_EVIDENCE_ACCEPTED evidence=trx executed=26" in out
        elif state=="missing-guard":
            assert row["exit"]==2 and b"TEST_EVIDENCE_ACCEPTED " not in out
            assert cases==[[a,n,"Failed" if n==CASE else outcome] for a,n,outcome in expected["cases"]]
        else:
            reason={"partial-filter":b"CHECK_FAST_FILTER","rollback":b"USAGE","withdrawn":b"INFRASTRUCTURE_FAILURE check-fast"}[state]
            assert row["exit"]==2 and not cases and b"TEST_EVIDENCE_ACCEPTED " not in out and reason in err,(state,err)
