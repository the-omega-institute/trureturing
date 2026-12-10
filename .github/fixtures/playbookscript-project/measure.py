"""Compare the documented Configuration test invocation at identical Tools source and archive revisions."""
import hashlib
import json
import os
import subprocess
import tarfile
from pathlib import Path
from xml.etree import ElementTree

host = Path.cwd()
scratch = Path(os.environ["RUNNER_TEMP"])
out = scratch / "configuration-results"
source = scratch / "configuration-source"
assembly = os.environ.get("DOCUMENTED_TEST_ASSEMBLY", "StrataLint.Configuration.Tests")
if not all(part.isidentifier() for part in assembly.split(".")):
    raise ValueError("Invalid managed project name")
project = f"tools/tests/{assembly}/{assembly}.csproj"
matching = os.environ.get("DOCUMENTED_MATCH", "FullyQualifiedName~RouteSkeletonEmitsEditMe")
out.mkdir()
pin = json.loads((host / "Meta/tools-release.json").read_bytes())


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


def measure(location, phase):
    results = {}
    for name, selected, expression in (
        ("project", project, None),
        ("filtered", project, matching),
        ("no-match", project, "FullyQualifiedName=Documented.Missing.Scenario"),
        ("missing", "tools/tests/UnknownProject/UnknownProject.csproj", None),
    ):
        dest = out / phase / name
        dest.mkdir(parents=True)
        command = ["make", "--no-print-directory", "-C", "tools", "test", "TEST_PROJECT=" + selected]
        if expression:
            command.append("TEST_FILTER=" + expression)
        with (dest / "stdout").open("wb") as stdout, (dest / "stderr").open("wb") as stderr:
            proc = subprocess.run(command, cwd=location, stdout=stdout, stderr=stderr, timeout=900,
                                  env=os.environ | {"TEST_RESULTS_DIRECTORY": str(dest / "trx")})
        tests = {}
        for trx in (dest / "trx").rglob("*.trx"):
            for result in ElementTree.parse(trx).findall(".//{*}UnitTestResult"):
                key = result.attrib["testId"]
                assert key not in tests
                tests[key] = [result.attrib["testName"], result.attrib["outcome"]]
        results[name] = {"exit": proc.returncode, "tests": tests}
        (dest / "command.json").write_text(json.dumps({"argv": command, **results[name]}, indent=2))
    return results


revision = git(host, "rev-parse", "HEAD")
git(host, "clone", "--local", "--quiet", "--no-checkout", str(host), str(source))
git(source, "checkout", "--quiet", "--detach", revision)
assert not (source / "tools").exists()
(source / "Meta/tools-release.json").unlink()
git(source, "fetch", "--quiet", "--no-tags", "--depth=1",
    "https://github.com/the-omega-institute/trureturing-tools.git", "refs/tags/" + pin["version"])
assert git(source, "rev-parse", "FETCH_HEAD^{commit}") == pin["source_sha"]
git(source, "restore", "--source=" + pin["source_sha"], "--staged", "--worktree", "--", "tools")
subprocess.run(["python3", ".github/scripts/install-tools.py", "--archive-only"], check=True)
archive = host / "build" / "tools-releases" / (pin["sha256"] + ".tar.gz")
with archive.open("rb") as stream:
    assert hashlib.file_digest(stream, "sha256").hexdigest() == pin["sha256"]
with tarfile.open(archive) as tar:
    members = {m.name: hashlib.sha256(tar.extractfile(m).read()).hexdigest()
               for m in tar if m.isfile() and m.name.startswith(str(Path(project).parent) + "/")}
assert members and project in members
for path, digest in members.items():
    assert hashlib.sha256((host / path).read_bytes()).hexdigest() == digest
    assert hashlib.sha256((source / path).read_bytes()).hexdigest() == digest
if assembly == "StrataLint.Cache.Native.Tests":
    # The historical test builds a tiny Lean library and verifies Lake reuses it after the setup files are deleted.
    installer = host / "tools/scripts/workflow/install-lean-toolchain.sh"
    subprocess.run(["bash", installer, host / "lean-toolchain"], cwd=host, check=True)
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
old = measure(host, "archive")
new = measure(source, "source")
assert old == new, "The archive and source selected different cases or exit codes"
historical = {'1b63529d-7009-2a0a-ee1d-802d2485e5d5': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositForUnregisteredModuleWritesItsState', 'Passed'], '259441bd-9b60-2a76-64cd-32692640691a': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsAtomIdAndFreezesNothing(throughMake: False, atomId: "atom-1")', 'Passed'], '28166f68-68a1-bc3c-82de-50c910138154': ['StrataLint.PlaybookScript.Tests.TransactionFixtureEntryTests.ExplicitCliEntryExecutesProvidedApphostForFrozenQuery', 'Passed'], '2b5ef2b9-27ae-294a-59f7-112fa9871a0c': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositRejectsSevenLineWrappedDigestWithExistingFreezeBeforeEmission(command: "deposit")', 'Passed'], '2e9673dc-f727-81d1-c8ca-b82e8af6c45f': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredFreezesExactlyOnceWithoutCovering(throughMake: False)', 'Passed'], '3c9d0c54-b668-34ba-9d89-e7cfe97c92ba': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositRejectsFrozenQueryLauncherFailureBeforeWriting', 'Passed'], '44d9bbeb-5e80-2d67-8360-36d00ac0c7ba': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsAtomIdAndFreezesNothing(throughMake: True, atomId: "none")', 'Failed'], '47b3f8a3-618e-1438-8b12-2aded99caf47': ['StrataLint.PlaybookScript.Tests.ScopedFormalizationWorkflowTests.CrossClosureScribeEmissionPreservesTheFreezeReport(command: "deposit-uncovered")', 'Passed'], '488964fd-2d3d-cf6d-87e6-ca5572a14a8d': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsAtomIdAndFreezesNothing(throughMake: False, atomId: "none")', 'Passed'], '526568c3-3999-14e3-cec8-0c9f57294d8a': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositRejectsNewModuleWhenBlueprintMirrorIsMissing(command: "deposit")', 'Passed'], '55057f9a-878e-0a2f-a9c5-561344fecd73': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsAtomIdAndFreezesNothing(throughMake: True, atomId: "atom-1")', 'Failed'], '56f7819b-cf69-eb0b-2d67-71764fd72e4e': ['StrataLint.PlaybookScript.Tests.ScopedFormalizationWorkflowTests.LocalFormalizationBuildsOnlyTheRequestedModule(command: "deposit")', 'Passed'], '6734f262-24ae-f3c9-50d3-dc97f8d0ecca': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositRejectsSevenLineWrappedDigestBeforeFreezeAndWritesNothing(command: "deposit")', 'Passed'], '6e118ac4-4ee2-3329-8b86-5ac74e1dd34e': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositRejectsSevenLineWrappedDigestWithExistingFreezeBeforeEmission(command: "deposit-uncovered")', 'Passed'], '7073c299-601d-0fdd-dec8-6dfb8ccc1a1d': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositFailsClosedWhenLeanReportRemainsStale(command: "deposit-uncovered")', 'Passed'], '828966f9-0fcb-2391-7c54-80f6c7b3a361': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsInvalidModuleOrBaseBeforeFreeze(gid: "D5/S2/Missing.missing", baseRevision: "HEAD", diagnostic: "GID does not resolve")', 'Passed'], '87e01cfb-ef2c-318b-037c-f58b268b33f1': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositAcceptsNewModuleWhenBlueprintMirrorIsPresent(command: "deposit")', 'Passed'], '887698f3-09f1-370d-0af6-12e1e107679d': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsInvalidModuleOrBaseBeforeFreeze(gid: "", baseRevision: "HEAD", diagnostic: "GID does not resolve")', 'Passed'], '8a74dee6-4087-5619-abf0-1fe22b5ebd1b': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositFailsClosedWhenLeanReportRemainsStale(command: "deposit")', 'Passed'], '994f0baf-1cd5-6b23-5cfc-ef4cac38b5f6': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsInvalidModuleOrBaseBeforeFreeze(gid: "D5/S0/Carrier/Probe", baseRevision: "HEAD", diagnostic: "GID does not resolve")', 'Passed'], 'a495b802-5f83-623f-6f8a-fab79d9e6420': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsAtomIdAndFreezesNothing(throughMake: False, atomId: "")', 'Passed'], 'aed82b3b-aa7a-b019-fef2-e089506a5b97': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsAtomIdAndFreezesNothing(throughMake: True, atomId: "")', 'Failed'], 'b66e9d1e-7c92-c784-a4f9-e7443f4c2804': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositRejectsSevenLineWrappedDigestBeforeFreezeAndWritesNothing(command: "deposit-uncovered")', 'Passed'], 'b9a824db-3ddd-0fc3-1ba7-f22cde4fd540': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositAcceptsNewModuleWhenBlueprintMirrorIsPresent(command: "deposit-uncovered")', 'Passed'], 'bdcb08d7-0e78-c8f4-c8de-ca41720dda74': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsInvalidModuleOrBaseBeforeFreeze(gid: "D5/S0/Carrier/Probe.probe", baseRevision: "missing-base", diagnostic: "base does not resolve")', 'Passed'], 'd1c1393f-3508-49a8-ff0f-33ab2688e82c': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositPropagatesLedgerFrozenInfrastructureFailure', 'Passed'], 'd494cfaf-4149-126d-5bd9-dc7086f2764c': ['StrataLint.PlaybookScript.Tests.TransactionFixtureEntryTests.ExplicitCliEntryRejectsMissingApphostBeforeWorkflow', 'Passed'], 'dc89c46f-1947-f804-eafc-842b41996af2': ['StrataLint.PlaybookScript.Tests.ScopedFormalizationWorkflowTests.CrossClosureScribeEmissionPreservesTheFreezeReport(command: "deposit")', 'Passed'], 'efdc25c8-eddb-45e9-4653-17846154e2eb': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredFreezesExactlyOnceWithoutCovering(throughMake: True)', 'Failed'], 'fa4ae4dc-e89e-df4e-747a-2f5077b20fd1': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositRejectsNewModuleWhenBlueprintMirrorIsMissing(command: "deposit-uncovered")', 'Passed'], 'fcc45bf3-28de-fef6-e1d6-d9747d1faa5e': ['StrataLint.PlaybookScript.Tests.ScopedFormalizationWorkflowTests.LocalFormalizationBuildsOnlyTheRequestedModule(command: "deposit-uncovered")', 'Passed'], 'ffd9f19d-9e0f-b86b-23a5-e20776317fb8': ['StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositSkipsFreezeWhenTheModulePathIsAlreadyActive', 'Passed']}
actual = old["project"]["tests"]
assert {k:v[0] for k,v in actual.items()} == {k:v[0] for k,v in historical.items()}
assert old["project"]["exit"] == (2 if any(r[1]=="Failed" for r in actual.values()) else 0)
assert old["filtered"]["tests"] == {'d494cfaf-4149-126d-5bd9-dc7086f2764c':historical['d494cfaf-4149-126d-5bd9-dc7086f2764c']}
assert old["filtered"]["exit"] == 0 and len(old["filtered"]["tests"]) == 1
assert set(old["filtered"]["tests"]) <= set(old["project"]["tests"])
assert all(old[name]["exit"] != 0 and not old[name]["tests"] for name in ("no-match", "missing"))
assert not (source / "Meta/tools-release.json").exists()
assert not list((source / "build/tools-releases").glob("*.tar.gz"))
summary = {"revision": revision, "pin": pin, "members": members, "cases": old}
(out / "verified.json").write_text(json.dumps(summary, indent=2))
