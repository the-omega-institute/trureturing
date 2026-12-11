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
subject_name = sys.argv[2] if len(sys.argv) > 2 else "DeclaredTemplate"
assert subject_name == "DeclaredTemplate"
expected = 278
match = "reg_only_change_dispatches_declared_observation"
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
        proc = subprocess.run(args, env=env | {"TEST_RESULTS_DIRECTORY": str(trxdir)}, stdout=stdout, stderr=stderr, timeout=4 * 3600)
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
env["FOURIER_BRIDGE_SOURCE_ARTIFACTS"] = str(runner / "absent-compiler-reports")
original = measure("original", ["make","--no-print-directory","-C","tools","test","TEST_PROJECT="+project])
assert original["exit"] == (2 if any(v[1] == "Failed" for v in original["tests"].values()) else 0)
driver = install()
dll = driver.parent / "project-tests/assemblies" / (owner + ".dll")
assert measure("selected-with-archive", args, dll) == original
native = {key:row for key,row in original["tests"].items() if "FourierBridgeSourceEvidenceTests." in row[0]}
assert len(native) == 2 and all(row[1] == "Failed" for row in native.values())
assert sum(row[1] == "NotExecuted" for row in original["tests"].values()) == 27
candidate_cases = {"exit":0,"tests":original["tests"] | {key:[row[0],"Passed"] for key,row in native.items()}}
assert len(candidate_cases["tests"]) == expected
for path in (root/"tools", root/"build/tools-releases", lock):
    path.rename(runner / ("withdrawn-" + path.name))
env.pop("FOURIER_BRIDGE_SOURCE_ARTIFACTS")
# The released runtime checks the consuming Git revision when preparing its workspace.
call("git", "-c", "user.name=Verification", "-c", "user.email=verify@localhost", "commit", "-qm", "Withdraw the aggregate pin from the consumer", "--", str(lock))
env.update(STRATALINT_ACCEPT_COLD_BUILD="1", STRATALINT_CACHE_WRITES="false", LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true")
driver = install()
dll = driver.parent / "project-tests/assemblies" / (owner + ".dll")
assert measure("selected", args, dll) == candidate_cases
modules = root/".lake/build/lean-inspector/modules"
env["FOURIER_BRIDGE_SOURCE_ARTIFACTS"] = str(modules)
stems = ("D5.S3.Fourier.IntegerCharacterCoercivity","D5.S3.TotalVariation.PrimitiveBridgeCancellation")
archives = {n:hashlib.sha256((modules/(n+".zip")).read_bytes()).hexdigest() for stem in stems for n in (stem,"Reg."+stem)}
saved_archives = out / "production-archives"
saved_archives.mkdir()
for name, digest in archives.items():
    target = saved_archives / (name+".zip")
    target.write_bytes((modules / target.name).read_bytes())
    assert hashlib.sha256(target.read_bytes()).hexdigest() == digest
(out/"production-archives.json").write_text(json.dumps(archives,indent=2)+"\n")
method, = {row[0].split("(")[0] for row in native.values()}
protected = modules / ("Reg." + stems[0] + ".zip")
held = runner / protected.name
protected.rename(held)
try:
    damaged = measure("missing-reg-report", [*args,"TEST_FILTER=FullyQualifiedName="+method], dll)
    damaged_expected = {key:[row[0],"Failed" if "integer-character" in row[0] else "Passed"] for key,row in native.items()}
    assert damaged == {"exit":2,"tests":damaged_expected}
finally:
    held.rename(protected)
assert hashlib.sha256(protected.read_bytes()).hexdigest() == archives["Reg." + stems[0]]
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
assert not lock.exists() and not (root/project).exists()
assert not list((root/"build/tools-releases").glob("*.tar.gz"))
assert not (root/"tools/StrataLint.Cli/StrataLint.Cli.csproj").exists()
(out/"verified.json").write_text(json.dumps({"subject":revision,"old_profile":hashlib.sha256(old).hexdigest(),
    "new_profile":hashlib.sha256(selected).hexdigest(),"counts":{"full":expected,"filtered":1,"empty":0,"restored":expected}},indent=2)+"\n")
