"""Bind the old and installed Make target to the selected xUnit identities on this host."""
from pathlib import Path
from collections import Counter
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tempfile
import xml.etree.ElementTree as ET

PROFILE = "Meta/admission-check-fast/mise.toml"
PREVIOUS = "Meta/current-admission/mise.toml"
SPEC = "docs/develop/spec/golden-ledger-repo-spec.md"
DOCS = {"CLAUDE.md":2, "agents/CONTEXT.md":1, "docs/CONTRIBUTING.md":1, SPEC:2}
LOCK = "Meta/tools-release.json"
TOOL = "http:trureturing-admission"
POLICY = "tools/TestSupport/StrataLint.TestSupport/TemporaryFileSystem.cs"
GUARD = b"System.IO.File.Exists(EnsureTemporaryPath(path))"
BAD = b"System.IO.File.Exists(path)"
CASE = "StrataLint.ArchitectureTests.RepositoryIoAccessPolicyTests.TemporaryFileSystemEveryPathBearingApiRoutesThroughEnsureTemporaryPath"
PHASES = ("old", "installed", "old-mutation", "cold", "cold-mutation", "bad-filter", "rollback", "restored")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def results(directory):
    cases = []
    for path in sorted(directory.rglob("*.trx")):
        doc = ET.parse(path)
        definitions = {test.get("id"): test.find("{*}TestMethod") for test in doc.findall(".//{*}UnitTest")}
        for test in doc.findall(".//{*}UnitTestResult"):
            owner = Path(definitions[test.attrib["testId"]].attrib["codeBase"]).stem
            cases.append((owner, test.attrib["testName"], test.attrib["outcome"]))
    return sorted(cases)


def verify_evidence(payload, dest):
    records = payload["records"]
    assert set(records) == set(PHASES)
    original = None
    for phase in PHASES:
        row = records[phase]
        assert row["argv"] == ["make"] + (["-C", "tools"] if phase.startswith("old") else []) + ["check-fast"]
        out, err = [(dest/(phase+"."+s)).read_bytes() for s in ("stdout", "stderr")]
        assert row["stdout"] == sha(out) and row["stderr"] == sha(err)
        raw = results(dest/(phase+"-trx"))
        assert row["cases"] == [list(r) for r in raw]
        if phase in ("rollback", "bad-filter"):
            assert row["exit"] == 2 and not raw and b"TEST_EVIDENCE_ACCEPTED " not in out
            assert (b"USAGE" if phase=="rollback" else b"CHECK_FAST_FILTER") in err, (phase,err)
        elif phase.endswith("-mutation"):
            assert row["exit"] == 2 and b"TEST_EVIDENCE_ACCEPTED " not in out
            assert [name for _, name, verdict in raw if verdict=="Failed"] == [CASE], (phase,raw)
        else:
            assert row["exit"] == 0 and b"TEST_EVIDENCE_ACCEPTED evidence=trx executed=26" in out, (phase,err)
            assert Counter(owner for owner, _, _ in raw) == {"StrataLint.Tests":21, "StrataLint.ArchitectureTests":4, "StrataLint.WorkflowScript.Tests":1}
            assert all(outcome=="Passed" for _, _, outcome in raw)
            if original is None: original=raw
            else: assert original==raw


def qualify_host(host, output):
    host = Path(host).resolve()
    output = Path(output).resolve()
    output.mkdir(exist_ok=True, parents=True)
    env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_YES="1", MAKEFLAGS="--no-print-directory",
                            DOTNET_NOLOGO="1", DOTNET_CLI_TELEMETRY_OPTOUT="1", MSBUILDDISABLENODEREUSE="1")
    records = {}
    def call(*args):
        return subprocess.check_output(args,cwd=host,env=env,text=True).strip()
    def run(phase):
        argv = ["make"] + (["-C","tools"] if phase.startswith("old") else []) + ["check-fast"]
        directory=output/(phase+"-trx")
        proc=subprocess.run(argv,cwd=host,env=env|{"TEST_RESULTS_DIRECTORY":str(directory)},capture_output=True,timeout=1200)
        for stream in ("stdout","stderr"):
            (output/(phase+"."+stream)).write_bytes(getattr(proc,stream))
        records[phase]=dict(argv=argv,exit=proc.returncode,stdout=sha(proc.stdout),stderr=sha(proc.stderr),
                            cases=[list(r) for r in results(directory)])
    profile=(host/PROFILE).read_bytes()
    previous=(host/PREVIOUS).read_bytes()
    makefile=(host/"Makefile").read_bytes()
    pin=json.loads((host/LOCK).read_bytes())
    archived, tools = host/"build/tools-releases", host/"tools"
    for name,count in DOCS.items():
        assert (host/name).read_text().count("`make check-fast`")==count
    call("python3",".github/scripts/install-tools.py","--archive-only")
    assert sha((archived/(pin["sha256"]+".tar.gz")).read_bytes())==pin["sha256"]
    call("mise","--quiet","-C",str(Path(PROFILE).parent),"install",TOOL)
    run("old")
    run("installed")
    path=host/POLICY
    raw=path.read_bytes()
    assert GUARD in raw
    changed=raw.replace(GUARD,BAD,1)
    try:
        path.write_bytes(changed)
        run("old-mutation")
    finally:
        path.write_bytes(raw)
    with tempfile.TemporaryDirectory(dir=output.parent) as stash:
        holder=Path(stash)
        tools.rename(holder/"tools")
        archived.rename(holder/"cache")
        (host/LOCK).rename(holder/"lock")
        run("cold")
        path.parent.mkdir(parents=True)
        try:
            path.write_bytes(changed)
            run("cold-mutation")
        finally:
            shutil.rmtree(tools)
        try:
            old=b"FullyQualifiedName~StrataLint.ArchitectureTests.BannedApiCoverageTests|"
            assert makefile.count(old)==1
            (host/"Makefile").write_bytes(makefile.replace(old,b""))
            run("bad-filter")
        finally:
            (host/"Makefile").write_bytes(makefile)
        try:
            (host/PROFILE).write_bytes(previous)
            call("mise","--quiet","-C",str(Path(PROFILE).parent),"install",TOOL)
            run("rollback")
        finally:
            (host/PROFILE).write_bytes(profile)
        run("restored")
        assert not any(p.exists() for p in (tools,archived,host/LOCK))
    payload=dict(revision=call("git","rev-parse","HEAD"),system=platform.system(),arch=platform.machine(),
                 records=records,archive=pin["sha256"],historical_source=pin["source_sha"],
                 inputs={PROFILE:sha(profile),"Makefile":sha(makefile),**{n:sha((host/n).read_bytes()) for n in DOCS}})
    verify_evidence(payload,output)
    return payload
