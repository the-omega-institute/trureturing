"""Compare the installed Cache caller with the historical suite and the previous Admission release."""
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tarfile
from xml.etree import ElementTree

runner = Path(os.environ["RUNNER_TEMP"])
subject_name = sys.argv[2] if len(sys.argv) > 2 else "CliIntegration"
assert subject_name == "CliIntegration"
expected = 83
match = "CliRuntimeConfigurationConservesGarbageCollectedMemory"
out = runner / (subject_name.lower() + "-installed")
root = Path.cwd()
out.mkdir()
profile = root / "Meta/admission-test-project/mise.toml"
lock = root / "Meta/tools-release.json"
owner = f"StrataLint.{subject_name}.Tests"
project = f"tools/tests/{owner}/{owner}.csproj"
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(root), "MISE_YES": "1",
                    "CI_DOTNET_PREPARED": "", "CI_DOTNET_EVIDENCE_PREPARED": ""}
for key in ("MAKEFLAGS", "MFLAGS", "MAKEOVERRIDES", "TEST_PROJECT", "TEST_FILTER", "CI_DOTNET_PREPARED", "CI_DOTNET_EVIDENCE_PREPARED"):
    env.pop(key, None)
for key in ("DATA", "CONFIG", "STATE", "CACHE"):
    env["MISE_" + key + "_DIR"] = str(runner / ("project-mise-" + key.lower()))


def call(*args):
    return subprocess.check_output(args, env=env).decode().strip()


def install():
    args = ["mise", "--quiet", "-C", str(profile.parent)]
    call(*args, "install", "http:trureturing-admission")
    driver = Path(call(*args, "which", "trureturing-admission", "--tool", "http:trureturing-admission")).resolve(strict=True)
    assert driver.is_relative_to(Path(env["MISE_DATA_DIR"]).resolve())
    return driver


def measure(phase, args, dll=None, assembly=owner):
    folder = out / phase
    folder.mkdir()
    trxdir = folder / "trx"
    with (folder / "stdout").open("wb") as stdout, (folder / "stderr").open("wb") as stderr:
        proc = subprocess.run(args, env=env | {"TEST_RESULTS_DIRECTORY": str(trxdir)}, stdout=stdout, stderr=stderr, timeout=1200)
    tests = {}
    for trx in trxdir.rglob("*.trx"):
        doc = ElementTree.parse(trx)
        identities = {}
        for entry in doc.findall(".//{*}UnitTest"):
            method = entry.find("{*}TestMethod")
            actual = Path(method.attrib["codeBase"])
            assert actual.name.casefold() == (assembly+".dll").casefold()
            if dll is not None:
                assert actual == dll
            identities[entry.attrib["id"]] = actual.name
        for row in doc.findall(".//{*}UnitTestResult"):
            key = row.attrib["testId"]
            assert key in identities and key not in tests
            tests[key] = [row.attrib["testName"], row.attrib["outcome"]]
    result = {"exit": proc.returncode, "tests": tests}
    (folder / "measured.json").write_text(json.dumps(result, indent=2)+"\n")
    print(phase, proc.returncode, len(tests), flush=True)
    return result


revision = call("git", "rev-parse", "HEAD")
assert revision == sys.argv[1]
guide = (root / "docs/CONTRIBUTING.md").read_text().split(f"### Test the {subject_name} project\n",1)[1].split("\n### ",1)[0]
command, = re.findall(r"(?ms)^```sh\n(.*?)\n```$", guide)
args = shlex.split(command)
assert args == ["make", "test-project", "TEST_PROJECT="+project]
old = subprocess.check_output(["git", "show", revision+"^:Meta/admission-test-project/mise.toml"])
selected = profile.read_bytes()
assert selected != old
call("python3", ".github/scripts/install-tools.py", "--archive-only")
pin = json.loads(lock.read_bytes())
archive = root/"build/tools-releases"/(pin["sha256"]+".tar.gz")
with archive.open("rb") as stream:
    assert hashlib.file_digest(stream,"sha256").hexdigest() == pin["sha256"]
prefix = str(Path(project).parent) + "/"
with tarfile.open(archive) as package:
    members = {member.name:hashlib.sha256(package.extractfile(member).read()).hexdigest() for member in package
               if member.isfile() and member.name.startswith(prefix)}
assert project in members and all(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest for name,digest in members.items())
(out/"archive-members.json").write_text(json.dumps({"pin":pin,"members":members},indent=2)+"\n")
original = measure("original", ["make","--no-print-directory","-C","tools","test","TEST_PROJECT="+project])
assert original["exit"] == 0
additions = {'3a0261e4-78c9-533d-362e-cc8478ac5f4e': ['StrataLint.CliIntegration.Tests.SourcePrerequisiteCliTests.RetirementKeepsLogicalChangeDetectionAndRequiresInventoriedOriginals(lockState: "regular", bodyRead: False, inventoried: True)', 'Passed'], '9a413189-6ec2-7623-9690-6b7be4dc2772': ['StrataLint.CliIntegration.Tests.CurrentDeltaCliContractTests.ScopedInspectorSupplementUsesGitSourceChanges(scenario: "archive")', 'Passed'], '5a838fdb-28e5-75db-0ceb-e00c12f86f7b': ['StrataLint.CliIntegration.Tests.CurrentDeltaCliContractTests.ScopedInspectorSupplementUsesGitSourceChanges(scenario: "projected")', 'Passed'], '0a355f09-0b7e-7812-597f-cdabcbac9785': ['StrataLint.CliIntegration.Tests.InstalledScribeProjectionTests.ARefusalOrMalformedAnswerCannotBecomeAnUnaffectedProjection(code: 0, stdout: "false\\ntrue\\n", stderr: "", expected: "Invalid Scribe projection response.")', 'Passed'], '34a35f5e-7aa5-df32-fd98-6731018dd277': ['StrataLint.CliIntegration.Tests.InstalledScribeProjectionTests.CannotSubstituteAnEmptyRegistrationForAnUnreadSnapshotEntry', 'Passed'], '2cb2e74e-7c86-fa39-5c08-618b3bf53d9d': ['StrataLint.CliIntegration.Tests.InstalledScribeProjectionTests.SendsTheActualRegistrationAndChangedPaths(answer: "true\\n", expected: True)', 'Passed'], '11c84c0f-3d2a-6cf9-f827-f4a373107bbb': ['StrataLint.CliIntegration.Tests.SourcePrerequisiteCliTests.RetirementKeepsLogicalChangeDetectionAndRequiresInventoriedOriginals(lockState: null, bodyRead: True, inventoried: False)', 'Passed'], '3f1566c8-4ae2-1fcd-7daa-633f654f2a39': ['StrataLint.CliIntegration.Tests.CurrentDeltaCliContractTests.ScopedInspectorSupplementUsesGitSourceChanges(scenario: "working-tree source deletion")', 'Passed'], 'c15f4993-4ea4-4e7e-ca09-7ab144ae09a4': ['StrataLint.CliIntegration.Tests.InstalledScribeProjectionTests.ARefusalOrMalformedAnswerCannotBecomeAnUnaffectedProjection(code: 2, stdout: "", stderr: "invalid producer registration\\n", expected: "invalid producer registration")', 'Passed'], 'd9ac3287-ed7e-323f-37ab-47e6c1b4c2ed': ['StrataLint.CliIntegration.Tests.SourcePrerequisiteCliTests.RetirementRejectsUnreadProfileAndIncompatibleSelector', 'Passed'], '72949395-637c-5cc0-5254-47badf73d67d': ['StrataLint.CliIntegration.Tests.CurrentDeltaCliContractTests.ScopedInspectorSupplementUsesGitSourceChanges(scenario: "mixed pin deletion")', 'Passed'], 'b8da6b69-546d-eea1-9d74-e29b90d83f8f': ['StrataLint.CliIntegration.Tests.CurrentDeltaCliContractTests.ScopedInspectorSupplementUsesGitSourceChanges(scenario: "committed source deletion")', 'Passed'], '0f262606-aeb2-172f-4ec6-dff7a3205095': ['StrataLint.CliIntegration.Tests.InstalledScribeProjectionTests.ARefusalOrMalformedAnswerCannotBecomeAnUnaffectedProjection(code: 7, stdout: "", stderr: "", expected: "Scribe projection exited 7.")', 'Passed'], 'be876b4a-187e-6fb4-99d6-40ea772fc863': ['StrataLint.CliIntegration.Tests.SourcePrerequisiteCliTests.RetirementKeepsLogicalChangeDetectionAndRequiresInventoriedOriginals(lockState: "missing", bodyRead: False, inventoried: True)', 'Passed'], 'fdc3e679-bd1b-74f7-c636-f3a3a2eafd38': ['StrataLint.CliIntegration.Tests.InstalledScribeProjectionTests.SendsTheActualRegistrationAndChangedPaths(answer: "false\\r\\n", expected: False)', 'Passed'], 'c9d08a33-0157-208f-f9b1-294e6a02c8f0': ['StrataLint.CliIntegration.Tests.CurrentDeltaCliContractTests.ScopedInspectorSupplementUsesGitSourceChanges(scenario: "staged source absent")', 'Passed'], '589de09f-82ff-1be0-8f8c-e89cef7b4ea5': ['StrataLint.CliIntegration.Tests.SourcePrerequisiteCliTests.RetirementKeepsLogicalChangeDetectionAndRequiresInventoriedOriginals(lockState: "regular", bodyRead: True, inventoried: True)', 'Passed']}
for key in additions.keys() & original["tests"].keys():
    assert original["tests"][key] == additions[key]
candidate_cases = {"exit": 0, "tests": original["tests"] | additions}
assert len(candidate_cases["tests"]) == expected
driver = install()
dll = driver.parent / "project-tests/assemblies" / (owner + ".dll")
assert measure("selected-with-archive", args, dll) == candidate_cases
for path in (root/"tools", root/"build/tools-releases", lock):
    path.rename(runner / ("withdrawn-" + path.name))
driver = install()
dll = driver.parent / "project-tests/assemblies" / (owner + ".dll")
assert measure("selected", args, dll) == candidate_cases
analyzer = driver.parent / "managed/Scripting/BannedSymbols.Guid.txt"
held = analyzer.with_suffix(".withheld")
method = owner + ".ScribeSdkAdmissionVerifierTests.MaterializedCandidateReportsSdkDiagnosticBeforeExecutingDefinitions"
case_id, = [k for k, value in candidate_cases["tests"].items() if value[0] == method]
analyzer.rename(held)
try:
    damaged = measure("missing-analyzer", [*args, "TEST_FILTER=FullyQualifiedName=" + method], dll)
    assert damaged == {"exit": 2, "tests": {case_id: [method, "Failed"]}}
finally:
    held.rename(analyzer)
assert measure("restored-analyzer", [*args, "TEST_FILTER=FullyQualifiedName=" + method], dll) == {
    "exit": 0, "tests": {case_id: [method, "Passed"]}}
hit = measure("filtered", [*args, "TEST_FILTER=FullyQualifiedName~"+match], dll)
assert hit["exit"] == 0 and len(hit["tests"]) == 1 and hit["tests"].items() <= original["tests"].items()
empty = measure("no-match", [*args, "TEST_FILTER=FullyQualifiedName=Documented.Missing.Scenario"], dll)
assert empty == {"exit": 2, "tests": {}}
wrong = measure("missing-project", ["make", "test-project", "TEST_PROJECT=tools/tests/UnknownProject/UnknownProject.csproj"])
assert wrong == {"exit": 2, "tests": {}}
assert b"select a published canonical project" in (out / "missing-project/stderr").read_bytes()
profile.write_bytes(old)
previous = install()
assert previous != driver
assert measure("rollback", args) == {"exit":2,"tests":{}}
assert b"select a published canonical project" in (out / "rollback/stderr").read_bytes()
control = "StrataLint.TestEvidence.Tests"
previous_known = measure("rollback-supported", ["make", "test-project", f"TEST_PROJECT=tools/tests/{control}/{control}.csproj",
    "TEST_FILTER=FullyQualifiedName~RequiredIdentityCannotBeReplacedByTrxSelfReporting"], previous.parent / "project-tests/assemblies" / (control+".dll"), control)
assert previous_known["exit"] == 0 and len(previous_known["tests"]) == 1
profile.write_bytes(selected)
assert install() == driver and measure("restored",args,dll) == candidate_cases
assert not any(p.exists() for p in (root/"tools",root/"build/tools-releases",lock))
(out/"verified.json").write_text(json.dumps({"subject":revision,"old_profile":hashlib.sha256(old).hexdigest(),
    "new_profile":hashlib.sha256(selected).hexdigest(),"counts":{"full":expected,"filtered":1,"empty":0,"restored":expected}},indent=2)+"\n")
