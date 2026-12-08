"""Run the two documented project selections on a candidate without the aggregate."""
from contextlib import contextmanager
from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import platform
import subprocess
import tempfile
import xml.etree.ElementTree as ET

PROFILE = "Meta/admission-test-project/mise.toml"
PREVIOUS = "Meta/admission-check-fast/mise.toml"
DOCS = ("CLAUDE.md", "docs/CONTRIBUTING.md", "docs/develop/spec/golden-ledger-repo-spec.md")
INPUTS = (PROFILE, PREVIOUS, "Makefile", "global.json", *DOCS)
ABSENT = ("tools", "build/tools-releases", "Meta/tools-release.json")
RUNNERS = {("Linux","aarch64"):"ubuntu-24.04-arm", ("Darwin","arm64"):"macos-26"}
TOOL = "http:trureturing-admission"
EVIDENCE = "StrataLint.TestEvidence.Tests"
ENGINEERING = "StrataLint.Engineering.Tests"
FILTER = "FullyQualifiedName~RequiredIdentityCannotBeReplacedByTrxSelfReporting"
NO_MATCH = "FullyQualifiedName=Documented.Missing.Scenario"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def project(owner):
    return f"tools/tests/{owner}/{owner}.csproj"


def make(owner, selector=None):
    argv = ["make","--no-print-directory","test-project","TEST_PROJECT="+project(owner)]
    if selector is not None:
        argv.append("TEST_FILTER="+selector)
    return argv


def commands():
    cases = {"filtered":make(EVIDENCE,FILTER), "no-match":make(EVIDENCE,NO_MATCH),
             "unknown":make("UnknownProject"), "profile-missing":make(EVIDENCE), "withdrawn":make(EVIDENCE)}
    for state in ("selected","rollback","restored"):
        for owner in (EVIDENCE,ENGINEERING):
            cases[state+"-"+owner] = make(owner)
    return cases


def read_trx(folder):
    paths = sorted(folder.rglob("*.trx"))
    assert len(paths) <= 1
    if not paths:
        return None, []
    data = paths[0].read_bytes()
    document = ET.fromstring(data)
    definitions = {test.get("id"):test.find("{*}TestMethod") for test in document.findall(".//{*}UnitTest")}
    cases = []
    for test in document.findall(".//{*}UnitTestResult"):
        method = definitions[test.attrib["testId"]]
        owner = PurePosixPath(method.attrib["codeBase"].replace("\\","/")).name
        cases.append([owner,method.attrib["className"],method.attrib["name"],test.attrib["testName"],test.attrib["outcome"]])
    return digest(data), sorted(cases)


@contextmanager
def replace(path, data):
    previous = path.read_bytes()
    try:
        if data is None:
            path.unlink()
        else:
            path.write_bytes(data)
        yield
    finally:
        path.write_bytes(previous)


def qualify_checkout(root, output, reference):
    root,output = Path(root).resolve(), Path(output).resolve()
    output.mkdir(parents=True,exist_ok=True)
    system,arch = platform.system(), platform.machine()
    selected = reference["platforms"][RUNNERS[(system,arch)]]
    def absent():
        assert not any(os.path.lexists(root/name) for name in ABSENT)
    absent()
    assert not subprocess.check_output(["git","-C",root,"ls-tree","HEAD","--",*ABSENT])
    revision = subprocess.check_output(["git","-C",root,"rev-parse","HEAD"],text=True).strip()
    def inputs():
        return {name:digest((root/name).read_bytes()) for name in INPUTS}
    assert (reference["retired"],reference["inputs"]) == (revision,inputs())
    env = os.environ | dict(MISE_YES="1",MISE_TRUSTED_CONFIG_PATHS=str(root),DOTNET_NOLOGO="1",DOTNET_CLI_TELEMETRY_OPTOUT="1")
    for key in ("MAKEFLAGS","MFLAGS","MAKEOVERRIDES","TEST_PROJECT","TEST_FILTER"):
        env.pop(key,None)
    def install():
        args = ["mise","--quiet","-C",str(Path(PROFILE).parent)]
        subprocess.run([*args,"install",TOOL],check=True,cwd=root,env=env,timeout=240)
        binary = subprocess.check_output([*args,"which","trureturing-admission","--tool",TOOL],cwd=root,env=env,text=True).strip()
        executable = Path(binary).resolve(strict=True)
        assert executable.is_relative_to(Path(env["MISE_DATA_DIR"]).resolve())
        return executable
    cases = commands()
    records,installs = {},{}
    def run(name,argv=None):
        absent()
        argv = argv if argv is not None else cases[name]
        dest = output/name
        dest.mkdir()
        result = subprocess.run(argv,cwd=root,env=env|{"TEST_RESULTS_DIRECTORY":str(dest/"trx")},
                                capture_output=True,timeout=420)
        for stream in ("stdout","stderr"):
            (dest/stream).write_bytes(getattr(result,stream))
        trx, tests = read_trx(dest/"trx")
        records[name] = dict(argv=argv,exit=result.returncode,stdout=digest(result.stdout),stderr=digest(result.stderr),trx=trx,cases=tests)

    with tempfile.TemporaryDirectory(prefix="retired-project-test-") as temp:
        for field in ("DATA","STATE","CACHE","CONFIG"):
            env["MISE_"+field+"_DIR"] = str(Path(temp)/field.lower())
        executable = install()
        installs["selected"] = digest(executable.read_bytes())
        assert installs["selected"] == selected["binary"]
        for owner in (EVIDENCE,ENGINEERING):
            run("selected-"+owner)
        for name in ("filtered","no-match","unknown"):
            run(name)
        verifier = executable.parent/"managed/StrataLint.TestEvidence.dll"
        assert digest(verifier.read_bytes()) == selected["verifier"]
        # Reuse the real Engineering TRX as input to the other owner's verifier.
        evidence_trx, = (output/("selected-"+ENGINEERING)/"trx").rglob("canonical.trx")
        verify_argv = ["dotnet",str(verifier),"verify-trx","--results-directory",
                       str(evidence_trx.parent),"--required-assembly",EVIDENCE]
        run("wrong-owner",verify_argv)
        with replace(root/PROFILE,None):
            run("profile-missing")
        assembly = executable.parent/"project-tests/assemblies"/(EVIDENCE+".dll")
        assert digest(assembly.read_bytes()) == selected["assemblies"][EVIDENCE]
        with replace(assembly,None):
            run("withdrawn")
        with replace(root/PROFILE,(root/PREVIOUS).read_bytes()):
            installs["rollback"] = digest(install().read_bytes())
            for owner in (EVIDENCE,ENGINEERING):
                run("rollback-"+owner)
        installs["restored"] = digest(install().read_bytes())
        for owner in (EVIDENCE,ENGINEERING):
            run("restored-"+owner)
    absent()
    assert inputs() == reference["inputs"]
    payload = dict(system=system,arch=arch,revision=revision,inputs=inputs(),installs=installs,
                   records=records,aggregate_withdrawn=list(ABSENT),historical=selected["artifact_digest"])
    (output/"test-project-verified.json").write_text(json.dumps(payload,indent=2)+"\n")
    verify_evidence(payload,output,reference)
    return payload


def verify_evidence(payload, dest, reference):
    dest = Path(dest)
    assert json.loads((dest/"test-project-verified.json").read_bytes()) == payload
    expected = reference["platforms"][RUNNERS[(payload["system"],payload["arch"])]]
    assert (payload["revision"],payload["inputs"]) == (reference["retired"],reference["inputs"])
    assert payload["aggregate_withdrawn"] == list(ABSENT)
    assert payload["historical"] == expected["artifact_digest"]
    assert payload["installs"] == {"selected":expected["binary"],"restored":expected["binary"],"rollback":expected["previous_binary"]}
    assert expected["previous_binary"] != expected["binary"]
    args = commands()
    assert set(payload["records"]) == set(args)|{"wrong-owner"}
    reasons = {"unknown":b"USAGE: trureturing-admission project-test","no-match":b"TEST_EVIDENCE_FAILED dotnet test executed zero tests",
               "profile-missing":b"config file not found","withdrawn":b"missing installed project-test file",
               "wrong-owner":b"TRX has no executed identity from required assembly StrataLint.TestEvidence.Tests"}
    for name,row in payload["records"].items():
        case = dest/name
        stdout,stderr = (case/"stdout").read_bytes(),(case/"stderr").read_bytes()
        assert (digest(stdout),digest(stderr)) == (row["stdout"],row["stderr"])
        trx,tests = read_trx(case/"trx")
        assert (trx,tests) == (row["trx"],row["cases"])
        if name == "wrong-owner":
            cmd = row["argv"]
            assert cmd[0]=="dotnet" and cmd[1].endswith("/managed/StrataLint.TestEvidence.dll")
            source_trx, = (dest/("selected-"+ENGINEERING)/"trx").rglob("canonical.trx")
            assert cmd[2:4] == ["verify-trx","--results-directory"] and cmd[4].endswith("/"+source_trx.parent.relative_to(dest).as_posix())
            assert cmd[5:] == ["--required-assembly",EVIDENCE]
        else:
            assert row["argv"] == args[name]
        if name.startswith(("selected-","restored-")) or name=="filtered":
            owner = EVIDENCE if name=="filtered" else name.split("-",1)[1]
            historical = expected["original"]["filtered" if name=="filtered" else owner]
            assert row["exit"]==0 and tests==historical["cases"] and tests
            assert historical["evidence"].encode() in stdout
        else:
            reason = b"USAGE" if name.startswith("rollback-") else reasons[name]
            assert row["exit"]==2 and not tests and reason in stdout+stderr,(name,row["exit"],stdout,stderr)
            assert bool(trx) == (name=="no-match") and b"TEST_ASSEMBLY_EVIDENCE_ACCEPTED" not in stdout+stderr
