"""Compare the installed ArchitectureTests caller with the historical suite and the previous Admission release."""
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
subject_name = sys.argv[2] if len(sys.argv) > 2 else "ArchitectureTests"
assert subject_name == "ArchitectureTests"
expected = 53
out = runner / (subject_name.lower() + "-installed")
root = Path.cwd()
out.mkdir()
profile = root / "Meta/admission-test-project/mise.toml"
lock = root / "Meta/tools-release.json"
owner = "StrataLint.ArchitectureTests"
project = f"tools/tests/{owner}/{owner}.csproj"
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(root), "MISE_YES": "1",
                    "CI_DOTNET_PREPARED": "", "CI_DOTNET_EVIDENCE_PREPARED": ""}
for key in ("MAKEFLAGS", "MFLAGS", "MAKEOVERRIDES", "TEST_PROJECT", "TEST_FILTER", "CI_DOTNET_PREPARED", "CI_DOTNET_EVIDENCE_PREPARED"):
    env.pop(key, None)
for key in ("DATA", "CONFIG", "STATE", "CACHE"):
    env["MISE_" + key + "_DIR"] = str(runner / ("project-mise-" + key.lower()))


def call(*args):
    return subprocess.check_output(args, env=env).decode().strip()


def install(tool_profile):
    args = ["mise", "--quiet", "-C", str(tool_profile.parent)]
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
architecture = root / "Meta/architecture-test-project/mise.toml"
repair = architecture.read_bytes()
assert b'alpha.64.pr.354' in selected and b'alpha.71.pr.377' in repair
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
assert original["exit"] == (2 if any(v[1] == "Failed" for v in original["tests"].values()) else 0)
driver = install(architecture)
dll = driver.parent / "project-tests/assemblies" / (owner + ".dll")
candidate_cases = original
assert candidate_cases["exit"] == 0 and len(candidate_cases["tests"]) == expected
assert measure("selected-with-archive", args, dll) == candidate_cases
architecture.write_bytes(selected)
try:
    archived_driver = install(architecture)
    assert archived_driver != driver
    previous_archived = measure("archive-regression", args,
                                archived_driver.parent / "project-tests/assemblies" / (owner + ".dll"))
    failures = {row[0] for row in previous_archived["tests"].values() if row[1] == "Failed"}
    assert previous_archived["exit"] == 2 and failures == {
        owner+".EngineeringProjectRegistrationTests.RepositoryRegistrationKeepsScriptCiExclusionAndBothProofProjects",
        owner+".TestProjectTopologyPolicyTests.CurrentRepositoryTopologyContainsKnownDebtAndOwnedPairs"}
    assert previous_archived["tests"].keys() == candidate_cases["tests"].keys()
    document, = (out / "archive-regression/trx").rglob("*.trx")
    messages = [row.findtext(".//{*}Message", "") for row in ElementTree.parse(document).findall(".//{*}UnitTestResult")
                if row.get("outcome") == "Failed"]
    assert len(messages) == 2 and all("same key" in msg and "tools/StrataLint.Cli/Admission/AdmissionCheckTiming.cs" in msg for msg in messages)
finally:
    architecture.write_bytes(repair)
assert install(architecture) == driver and measure("archive-recovered", args, dll) == candidate_cases
for path in (root/"tools", root/"build/tools-releases", lock):
    path.rename(runner / ("withdrawn-" + path.name))
driver = install(architecture)
dll = driver.parent / "project-tests/assemblies" / (owner + ".dll")
source_pin = json.loads((root / "Meta/admission-selftest/source.json").read_bytes())
catalog = driver.parent / "selftest-sources" / source_pin["source"]
assert hashlib.sha256((catalog / "inventory.json").read_bytes()).hexdigest() == source_pin["inventory_sha256"]
assert measure("selected", args, dll) == candidate_cases
case_id = "ffab3fc8-c00f-df72-953e-dcc68031a305"
case = candidate_cases["tests"][case_id]
args_filtered = [*args, "TEST_FILTER=FullyQualifiedName=" + case[0]]
hit = measure("filtered", args_filtered, dll)
assert hit == {"exit": 0, "tests": {case_id: case}}
solution = root / "tools/StrataLint.sln"
digest = json.loads((catalog / "architecture.json").read_bytes())["tools/StrataLint.sln"]
issued = (driver.parent / "architecture-sources" / digest).read_bytes()
assert hashlib.sha256(issued).hexdigest() == digest
solution.parent.mkdir()
solution.write_text("invalid candidate solution\n")
call("git", "add", "-f", "--", "tools/StrataLint.sln")
failed = {"exit": 2, "tests": {case_id: [case[0], "Failed"]}}
assert measure("candidate-solution", args_filtered, dll) == failed
solution.unlink()
assert measure("missing-solution", args_filtered, dll) == failed
solution.write_bytes(issued)
assert measure("restored-solution", args_filtered, dll) == hit
call("git", "reset", "--quiet", "--", "tools/StrataLint.sln")
solution.unlink()
solution.parent.rmdir()
empty = measure("no-match", [*args, "TEST_FILTER=FullyQualifiedName=Documented.Missing.Scenario"], dll)
assert empty == {"exit": 2, "tests": {}}
wrong = measure("missing-project", ["make", "test-project", "TEST_PROJECT=tools/tests/UnknownProject/UnknownProject.csproj"])
assert wrong == {"exit": 2, "tests": {}}
assert b"select a published canonical project" in (out / "missing-project/stderr").read_bytes()
architecture.write_bytes(old)
previous = install(architecture)
assert previous != driver
assert measure("rollback", args) == {"exit":2,"tests":{}}
assert b"select a published canonical project" in (out / "rollback/stderr").read_bytes()
ordinary_driver = install(profile)
assert ordinary_driver == archived_driver
control = "StrataLint.TestEvidence.Tests"
control_args = ["make", "test-project", f"TEST_PROJECT=tools/tests/{control}/{control}.csproj",
    "TEST_FILTER=FullyQualifiedName~RequiredIdentityCannotBeReplacedByTrxSelfReporting"]
separate = measure("independent-supported", control_args, ordinary_driver.parent / "project-tests/assemblies" / (control+".dll"), control)
assert separate["exit"] == 0 and len(separate["tests"]) == 1
profile.write_bytes(old)
try:
    assert install(profile) == previous
    previous_known = measure("rollback-supported", control_args, previous.parent / "project-tests/assemblies" / (control+".dll"), control)
    assert previous_known == separate
finally:
    profile.write_bytes(selected)
architecture.write_bytes(repair)
assert install(architecture) == driver and measure("restored",args,dll) == candidate_cases
assert not any(p.exists() for p in (root/"tools",root/"build/tools-releases",lock))
(out/"verified.json").write_text(json.dumps({"subject":revision,"old_profile":hashlib.sha256(old).hexdigest(),
    "new_profile":hashlib.sha256(selected).hexdigest(),"architecture_profile":hashlib.sha256(repair).hexdigest(),"counts":{"full":expected,"filtered":1,"empty":0,"restored":expected}},indent=2)+"\n")
