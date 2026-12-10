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
historical = {'004a1b34-80ee-08f5-4fbf-21e7b73b744f': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CompatibleBuildPropsEditPreservesSemanticCompatibility', 'Passed'], '0d27c110-cba0-9884-b18d-445de835cf01': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CompileClosureFailureCannotProduceCollidingValidAddresses', 'Passed'], '30d67796-07a2-3b21-1a97-55616820abeb': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.AddressFromRepositoryMatchesIndependentReportFormatPreimage', 'Passed'], '323ab6ad-3513-5487-ecc5-39b5969e8232': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.ProducerPathsCommandExposesTheCanonicalDeclaredAndCompileClosure', 'Passed'], '34110777-60e9-e7d8-11a6-17a2ab45c4a9': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CompleteProducerClosureHasStableAddress', 'Passed'], '3a3a1344-f4c0-8a9d-2993-bd33558e9684': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.ModulesEnumerateAllManagedSources', 'Passed'], '4419ac86-677e-3973-6207-de28c938b490': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "lakefile", invalidates: True)', 'Passed'], '4622acbf-d9e6-d248-0abb-a190943e7af6': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CompatibleInspectorLibraryEditPreservesReportAddress(repositoryName: "repository[cache]", judgeSource: "tools/lean-inspector/LeanInformationAudit/Nested/P"···)', 'Passed'], '4a0efcba-759a-e776-3a42-4ee5ccf11d0b': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "inspector", invalidates: False)', 'Passed'], '516bc81a-445f-7250-9577-a6216d2102b3': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.AddressFailurePreservesProjectAndRawDiagnostic(failure: "malformed")', 'Passed'], '53c2aea5-f3a3-81a1-d72d-a20c95e4a2f2': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CompatibleInspectorLibraryEditPreservesReportAddress(repositoryName: "repository", judgeSource: "tools/lean-inspector-interface/LeanInformationAudi"···)', 'Passed'], '57f49722-5278-4d1f-5468-9bf5a3ad89c2': ['StrataLint.LeanReportScript.Tests.LeanReportPairScriptTests.CandidateInterfaceForwardsArgumentsAndProducerFailure', 'Passed'], '589a2896-46e3-31c2-f09a-0bd04ee60b8b': ['StrataLint.LeanReportScript.Tests.LeanReportPairScriptTests.IncompleteOrUnknownInterfacesFail(argument: "--base-root")', 'Passed'], '598552c1-859c-a015-fbc3-57c4f464b698': ['StrataLint.LeanReportScript.Tests.LeanInspectorScriptTests.JudgeProducerReuseRequiresARunnableBundleAndPreservesFallback', 'Passed'], '5ba28f82-0765-936a-70c9-a1d352873a61': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.ScribeProducerPathsDeriveCompileItemsAndReachableShellDependencies', 'Passed'], '5c364344-8bb8-0774-b829-50a9956b51e0': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.TestProjectSourceDoesNotChangeProducer', 'Passed'], '6331893c-11ae-4210-9180-e761051e1cb7': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "source", invalidates: True)', 'Passed'], '6627b733-a256-6e81-7a1b-c7be71cd8308': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "toolchain", invalidates: True)', 'Passed'], '66dfea09-ddbb-4de6-fd88-55671a7ba4bf': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CompatibleProductionSourceEditPreservesSemanticCompatibility', 'Passed'], '726f157a-26f0-9050-be93-c26d6ee45d91': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.ProducerPathsDeriveEveryReachableShellDependency', 'Passed'], '767dacde-39be-cb61-aabe-521d3ea53325': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CacheClosureHashesSeparateConfigurationFromSources', 'Passed'], '7cc445e6-fed0-deba-61d1-8d8a3ead42ec': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.BlueprintScribeSourceDoesNotChangeProducer', 'Passed'], '80091b25-537f-f5b8-70c4-3a6ea89e9109': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CompatibleInspectorLibraryEditPreservesReportAddress(repositoryName: "repository", judgeSource: "tools/lean-inspector/LeanInformationAudit/Nested/P"···)', 'Passed'], '83bec247-7575-4d80-3664-3359a44a0bd2': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.AbsentJudgeLibraryContributesNoSourcesAndAddressSucceeds', 'Passed'], '87738810-be8a-54df-2725-5d50039d0c8c': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "canonical-writer", invalidates: False)', 'Passed'], '96bca15a-d530-528f-5606-281b4521bd22': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.AddressFailurePreservesProjectAndRawDiagnostic(failure: "missing")', 'Passed'], 'a1ed5517-6e59-b667-6ac2-9f4493252059': ['StrataLint.LeanReportScript.Tests.LeanInspectorScriptTests.RecordsInvocationLocalBuildWork', 'Passed'], 'a646e8ff-7fe2-c0eb-adf6-d48e915bd1da': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CacheFetcherClosureIncludesTransitiveInputsAndRejectsMissingInputs(command: "producer-paths")', 'Passed'], 'a7ebc9a0-cde1-4110-58af-7748f48aa670': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CacheFetcherClosureIncludesTransitiveInputsAndRejectsMissingInputs(command: "scribe-producer-paths")', 'Passed'], 'c63bef0c-90e4-4619-2a3c-d3ecd1c2daa2': ['StrataLint.LeanReportScript.Tests.LeanReportPairScriptTests.IncompleteOrUnknownInterfacesFail(argument: "--producer")', 'Passed'], 'c9ee7d1b-aa5e-f2dd-6f87-6e4d446dec9d': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "cache-fetcher", invalidates: False)', 'Passed'], 'cc9ee76c-58de-f878-8370-c19ec96bfb8b': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "manifest", invalidates: True)', 'Passed'], 'da7d8af5-a98b-de1d-2a3c-40a8b443119e': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.AddingASecondSourceWithIdenticalContentsChangesTheSourcesHash', 'Passed'], 'e217b84a-8e7b-3a61-d38c-8d95d53ae197': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "inspector-script", invalidates: False)', 'Passed'], 'e97a9ac7-855d-dff9-7e5c-619250aab9ba': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.AddressIsIndependentOfCallerWorkingDirectorySdk', 'Passed'], 'ef3117d8-35d5-5a90-d7a1-3f9c25bf7d56': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "raw-report", invalidates: False)', 'Passed'], 'f663cb19-624c-1863-b48f-e3d8aa5e2650': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CompatibleInspectorLibraryEditPreservesReportAddress(repositoryName: "repository[cache]", judgeSource: "tools/lean-inspector-interface/LeanInformationAudi"···)', 'Passed'], 'f8c08461-6e15-6ef4-1204-713e83ab0b43': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.RepositoryInputDriftRespectsSemanticCompatibility(mutation: "input-helper", invalidates: False)', 'Passed'], 'fa5457f5-9202-913f-7775-5e7a61323e9a': ['StrataLint.LeanReportScript.Tests.LeanReportInputScriptTests.CompatibleCacheFetcherEditPreservesReportInputs', 'Passed']}
actual = old["project"]["tests"]
assert {k:v[0] for k,v in actual.items()} == {k:v[0] for k,v in historical.items()}
assert old["project"]["exit"] == (2 if any(r[1]=="Failed" for r in actual.values()) else 0)
assert old["filtered"]["tests"] == {'598552c1-859c-a015-fbc3-57c4f464b698':historical['598552c1-859c-a015-fbc3-57c4f464b698']}
assert old["filtered"]["exit"] == 0 and len(old["filtered"]["tests"]) == 1
assert set(old["filtered"]["tests"]) <= set(old["project"]["tests"])
assert all(old[name]["exit"] != 0 and not old[name]["tests"] for name in ("no-match", "missing"))
assert not (source / "Meta/tools-release.json").exists()
assert not list((source / "build/tools-releases").glob("*.tar.gz"))
summary = {"revision": revision, "pin": pin, "members": members, "cases": old}
(out / "verified.json").write_text(json.dumps(summary, indent=2))
