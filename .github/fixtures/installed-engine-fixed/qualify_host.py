"""Compare the installed Engine caller with the historical suite, producer additions and rollback."""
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
subject_name = sys.argv[2] if len(sys.argv) > 2 else "Runtime"
assert subject_name == "Engine"
expected = 225
match = "CapacityExcludesOnlyCanonicalProblemPoolPaths"
producer_additions = {
  "56ecdfd4-0b9c-6d34-a258-5b097e39d48a": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.ResolvesSelectedOriginalBytesWithoutAddingSnapshotFiles(id: \"SL-003\")",
    "Passed"
  ],
  "e6cfa113-918b-f855-1912-b640c1f865e8": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.InvalidBindingsReportSchemaFailure(bindings: \"{\\\"tools/../TOWER.yaml\\\":\\\"HASH\\\"}\", diagnostic: \"unknown published_materials path: tools/../TOWER.y\"\u00b7\u00b7\u00b7)",
    "Passed"
  ],
  "a36f06e6-fc43-7d9d-9aae-e6a58f059ab5": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.MissingUnrelatedLiteralsStillFailInRegistrationOrder(missing: \"tools/TOWER.yaml\", cli: True, engine: True)",
    "Passed"
  ],
  "0cb6505c-7b68-1429-45a5-282cc4c7d575": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidDeclarationFailsWhenSelected(fault: \"schema\")",
    "Passed"
  ],
  "e6b7401d-5174-66b5-6f2c-8f87c218bb21": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.InvalidBindingsReportSchemaFailure(bindings: \"[]\", diagnostic: \"published_materials must be an object\")",
    "Passed"
  ],
  "f1066f08-f167-37cf-1bff-0f1b059646eb": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.FailedVerificationNamesTheSelectedMember(fault: \"missing\", diagnostic: \"missing, empty or non-regular published member\")",
    "Passed"
  ],
  "75a79a54-490c-169c-106b-6b1af3873014": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.InvalidBindingsReportSchemaFailure(bindings: \"{\\\"CLI\\\":\\\"UPPER\\\"}\", diagnostic: \"invalid or duplicate published_materials digest: C\"\u00b7\u00b7\u00b7)",
    "Passed"
  ],
  "a2178c80-4d0c-8a0e-7854-f7b3a4478784": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.ResolvesSelectedOriginalBytesWithoutAddingSnapshotFiles(id: \"SL-015\")",
    "Passed"
  ],
  "e41012d0-8495-4df0-3907-91f8acc105b3": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.WildcardsAndUnrelatedLiteralsDoNotSelectPackage",
    "Passed"
  ],
  "bd93e53c-18ca-cd9e-d63d-e7ce204303a6": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.OnlyExactHostRuleLiteralsSelectMembers",
    "Passed"
  ],
  "912b80fb-925e-0c27-e1ea-0b99697847f9": [
    "StrataLint.Engine.Tests.EngineeringProjectRegistrationTests.ReplacingLocalOwnershipPreservesTheProtectedBasePair(baseHasManifest: False)",
    "Passed"
  ],
  "da3d53eb-b561-c8de-cab1-b0e78ef22a0d": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.LedgerKeepsPublishedTowerOutsideTrackedAndHistoricalScopes",
    "Passed"
  ],
  "23cc7665-d0ed-ccec-8e0b-ed4e4db96b42": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidPublishedMemberHasNamedFailure(fault: \"empty\")",
    "Passed"
  ],
  "cf558fc7-c2c3-db59-6dd7-650d341dbdbe": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidDeclarationFailsWhenSelected(fault: \"duplicate\")",
    "Passed"
  ],
  "5a38636b-ba97-4369-d9f0-42d373a4507b": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.CapacityUsesPublishedTextAndRealDirectoryInventory",
    "Passed"
  ],
  "4fc47b6c-4fd7-841f-698a-48ceaca16106": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.HistoricalAndAggregateSnapshotsKeepMissingLiteralFailure(aggregate: False)",
    "Passed"
  ],
  "6096ace1-9014-b935-0b2f-825e9476cf1c": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidDeclarationFailsWhenSelected(fault: \"incomplete\")",
    "Passed"
  ],
  "2216f3b8-0032-2f60-1a09-98e5dea32a30": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.PartialTrackedInputsKeepOriginalRouteAndTrackedBytes",
    "Passed"
  ],
  "6f040446-7bf6-615c-f472-45e2374418ad": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.LedgerChecksAuthenticatedTowerWithTheSameDiagnosticsAsTrackedTower(text: \"missing_required: []\\n\", diagnostic: \"invalid TOWER schema: tower root keys are not cano\"\u00b7\u00b7\u00b7)",
    "Passed"
  ],
  "401ffac1-b062-2957-d182-c5223734e23e": [
    "StrataLint.Engine.Tests.EngineeringProjectRegistrationTests.ReplacingLocalOwnershipPreservesTheProtectedBasePair(baseHasManifest: True)",
    "Passed"
  ],
  "4606e6bd-617a-40ef-c005-988e2dc9d30c": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.InvalidBindingsReportSchemaFailure(bindings: \"{\\\"\\\\uD800\\\":\\\"HASH\\\"}\", diagnostic: \"invalid published_materials string\")",
    "Passed"
  ],
  "e7bfe94d-5ca1-d00f-ae7e-b403e0ae240f": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.InvalidBindingsReportSchemaFailure(bindings: \"{\\\"CLI\\\":\\\"NONHEX\\\"}\", diagnostic: \"invalid or duplicate published_materials digest: C\"\u00b7\u00b7\u00b7)",
    "Passed"
  ],
  "73c8faa1-bd00-d11f-45db-6990e7917e5a": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.ScribeSdkReadsOnlyRegisteredMissingRulesAndPreservesChanges",
    "Passed"
  ],
  "aacc951c-8c0f-cb64-5542-547b25c28c9a": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.AnalyzerAndLockBindingsCanSupplyTheSameRegistration",
    "Passed"
  ],
  "803b92b5-848f-fab1-51c9-bb6f7505e5e7": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.MissingUnrelatedLiteralsStillFailInRegistrationOrder(missing: \"tools/StrataLint.Engine/packages.lock.json\", cli: True, engine: False)",
    "Passed"
  ],
  "a28f6c38-b473-aea0-69c5-0c4c78e2dd3c": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.MissingUnrelatedLiteralsStillFailInRegistrationOrder(missing: \"tools/StrataLint.Cli/packages.lock.json\", cli: False, engine: False)",
    "Passed"
  ],
  "66056101-10b4-dafb-e406-bf7aaa6da9c3": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.InvalidBindingsReportSchemaFailure(bindings: \"{\\\"CLI\\\":\\\"HASH\\\",\\\"CLI\\\":\\\"HASH\\\"}\", diagnostic: \"invalid or duplicate published_materials digest: C\"\u00b7\u00b7\u00b7)",
    "Passed"
  ],
  "2e6dbd86-537e-603d-49d2-574719700ec5": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidPublishedMemberHasNamedFailure(fault: \"digest\")",
    "Passed"
  ],
  "2ef7bfaa-89bb-1210-49f8-648b16a7df0e": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidPublishedMemberHasNamedFailure(fault: \"missing\")",
    "Passed"
  ],
  "ca20b37d-0d40-b437-2a86-4ad3419695fa": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.IndexedButAbsentAnalyzerKeepsMissingLiteralFailure",
    "Passed"
  ],
  "16f2dc78-6a4e-1a94-274b-9d7a87d02678": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.RequiredLiteralsFailInRegistrationOrder",
    "Passed"
  ],
  "4f50af9d-ef18-99f3-2c9b-1c19f8016c4a": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.InvalidBindingsReportSchemaFailure(bindings: \"{\\\"other.json\\\":\\\"HASH\\\"}\", diagnostic: \"unknown published_materials path: other.json\")",
    "Passed"
  ],
  "6dbb58f6-0417-6af3-b6bc-4c82cea17f22": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.FailedVerificationNamesTheSelectedMember(fault: \"digest\", diagnostic: \"published member SHA-256 mismatch\")",
    "Passed"
  ],
  "0f834f86-12f0-c6aa-3ddd-f06e1cfbeea5": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.FiveLocksSatisfyCapacityAndFormulaAuthenticatesTheRequiredTower",
    "Passed"
  ],
  "4daadab2-b060-9d1d-b387-c97fcd07d882": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.FormulaTraversesPackagedJsonWhenAllowedByPathPolicy(text: \"{\", diagnostic: \"invalid JSON:\")",
    "Passed"
  ],
  "09882e14-3f2f-b35c-c866-4647495d8e17": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidPublishedMemberHasNamedFailure(fault: \"directory\")",
    "Passed"
  ],
  "832669d1-38e4-c7fd-dfaf-82e952da46ab": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidDeclarationFailsWhenSelected(fault: \"uppercase\")",
    "Passed"
  ],
  "800ae2f9-e74d-f2c3-c8d6-d4f858b6c25f": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidDeclarationFailsWhenSelected(fault: \"extra\")",
    "Passed"
  ],
  "27400018-c03b-3504-9d79-4ca988bc37fd": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.InvalidBindingsReportSchemaFailure(bindings: \"null\", diagnostic: \"published_materials must be an object\")",
    "Passed"
  ],
  "ca50c779-7c61-ab8f-a09c-fdbd133da91b": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.SourceOwnershipWinsIndependentlyForEachMember",
    "Passed"
  ],
  "43733e54-d58c-fefc-4419-46c35a107708": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.HistoricalAndAggregateSnapshotsKeepMissingLiteralFailure(aggregate: True)",
    "Passed"
  ],
  "e03a49f7-8ba2-9f68-c24d-2b9806b53b28": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.FormulaTraversesPackagedJsonWhenAllowedByPathPolicy(text: \"{\\\"dependencies\\\":[{\\\"formula\\\":\\\"unbound\\\",\\\"refs\"\u00b7\u00b7\u00b7, diagnostic: \"unbound formula ref unbound\")",
    "Passed"
  ],
  "a18a1312-5f0f-3970-40b3-98476a559c6a": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.LedgerChecksAuthenticatedTowerWithTheSameDiagnosticsAsTrackedTower(text: \"missing_required: []\", diagnostic: \"structured artifact must end with exactly one LF\")",
    "Passed"
  ],
  "bded79b6-ecbb-4ab5-5174-757473e1740c": [
    "StrataLint.Engine.Tests.PublishedCheckMaterialsTests.InvalidBindingsReportSchemaFailure(bindings: \"{},\\\"published_materials\\\":{}\", diagnostic: \"duplicate published_materials declaration\")",
    "Passed"
  ],
  "1618708d-5460-cb33-528a-80a73d201210": [
    "StrataLint.Engine.Tests.RegisteredCheckMaterialsTests.InvalidPublishedMemberHasNamedFailure(fault: \"pin\")",
    "Passed"
  ]
}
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
if subject_name == "Engine":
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
for case_id, case in producer_additions.items():
    if case_id in original["tests"]:
        assert original["tests"][case_id] == case
candidate_cases = {"exit": 0, "tests": original["tests"] | producer_additions}
assert len(candidate_cases["tests"]) == expected
for path in (root/"tools", root/"build/tools-releases", lock):
    path.rename(runner / ("withdrawn-" + path.name))
driver = install()
dll = driver.parent / "project-tests/assemblies" / (owner + ".dll")
assert measure("selected", args, dll) == candidate_cases
hit = measure("filtered", [*args, "TEST_FILTER=FullyQualifiedName~"+match], dll)
assert hit["exit"] == 0 and len(hit["tests"]) == 1 and hit["tests"].items() <= original["tests"].items()
empty = measure("no-match", [*args, "TEST_FILTER=FullyQualifiedName=Documented.Missing.Scenario"], dll)
assert empty == {"exit": 2, "tests": {}}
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
