"""Compare the installed Truth caller with the historical suite and the previous Admission release."""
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
subject_name = sys.argv[2] if len(sys.argv) > 2 else "Truth"
assert subject_name == "Truth"
expected = 140
match = "HashHexMatchesKnownSha256Vectors"
out = runner / (subject_name.lower() + "-installed")
root = Path.cwd()
out.mkdir()
profile = root / "Meta/admission-test-project/mise.toml"
lock = root / "Meta/tools-release.json"
owner = "Trureturing.Truth.Tests"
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
if selected == old:
    changes = call("git", "diff", "--name-only", revision+"^", revision).splitlines()
    assert changes == ["Meta/FILEMAP.toml"]
    parent = call("git", "rev-parse", revision+"^")
    header = call("git", "cat-file", "-p", parent).split("\n\n",1)[0].splitlines()
    historical, = [line.removeprefix("parent ") for line in header if line.startswith("parent ")]
    assert re.fullmatch(r"[0-9a-f]{40}",historical)
    call("git","fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","origin",historical)
    assert call("git","rev-parse","FETCH_HEAD")==historical
    old = subprocess.check_output(["git","show",historical+":Meta/admission-test-project/mise.toml"])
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
driver = install()
truth_profile = root / "Meta/truth-test-project/mise.toml"
truth_tool = "http:trureturing-truth-tests"
call("mise", "--quiet", "-C", truth_profile.parent, "install", truth_tool)
dll = Path(call("mise", "--quiet", "-C", truth_profile.parent, "where", truth_tool)).resolve(strict=True) / (owner + ".dll")
assert dll.is_file() and dll.is_relative_to(Path(env["MISE_DATA_DIR"]).resolve())
assert measure("selected-with-archive", args, dll) == original
candidate_cases = original
assert len(candidate_cases["tests"]) == expected
for path in (root/"tools", root/"build/tools-releases", lock):
    path.rename(runner / ("withdrawn-" + path.name))
driver = install()
assert dll.is_file()
assert measure("selected", args, dll) == candidate_cases
args_filtered = [*args, "TEST_FILTER=FullyQualifiedName~"+match]
hit = measure("filtered", args_filtered, dll)
case_id = "88203b68-264f-0380-c283-7edc1684feae"
assert hit == {"exit": 0, "tests": {case_id: original["tests"][case_id]}}
assert hit["tests"][case_id][1] == "Passed"
# With the Admission pin held fixed, withdraw only Scribe and compare the exact filter after recovery.
truth_pin = truth_profile.read_bytes()
truth_profile.unlink()
try:
    missing = measure("scribe-withdrawn", args_filtered)
    assert missing["exit"] != 0 and not missing["tests"]
    assert b"truth-test-project" in (out/"scribe-withdrawn/stderr").read_bytes()
finally:
    truth_profile.write_bytes(truth_pin)
assert measure("scribe-restored", args_filtered, dll) == hit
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
