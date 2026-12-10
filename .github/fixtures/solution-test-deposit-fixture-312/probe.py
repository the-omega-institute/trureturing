"""Exercise the deposit fixtures with and without the change from Tools #312."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import xml.etree.ElementTree as ET

ROOT = Path.cwd()
REVISION = "6166216240436dbba780ebdacd952455dec27635"
FIXTURE = "tools/TestSupport/StrataLint.AdmissionTestSupport/TransactionFixture.cs"
HOSTS = {
    "fixed": ("e252fc7bc95a626b73156ea891d6be1cecb23e1f", "2135d2cca4cccfeaee8f9901f84974b74722714e"),
    "ordinary": ("989a44b3c6eb82c4ac6ee130f919d4ef9a4cfc92", "df78500cb7a36e40b40eae6c09ad25d1a66f8306"),
}
SELECTIONS = {
    "StrataLint.PlaybookScript.Tests": [
        "StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredRejectsAtomIdAndFreezesNothing",
        "StrataLint.PlaybookScript.Tests.DepositCoverWorkflowScriptTests.DepositUncoveredFreezesExactlyOnceWithoutCovering",
    ],
    "StrataLint.ScriptTests": ["StrataLint.Tests.UtilityDepositEntryTests.CanonicalMakeDepositUsesRealReportAndBaselineForUtilityPrecheck"],
    "StrataLint.Tests": [
        "StrataLint.Tests.DepositFreezeReplayWorkflowScriptTests.DepositForUnregisteredModuleRegistersInOneMakeInvocation",
        "StrataLint.Tests.DepositFreezeReplayWorkflowScriptTests.DepositWithUnchangedStatePinSkipsFreeze",
    ],
}


def blob(commit):
    return subprocess.check_output(["gh", "api", "-H", "Accept: application/vnd.github.raw+json",
                                    f"repos/the-omega-institute/trureturing-tools/contents/{FIXTURE}?ref={commit}"])


def main():
    lane = sys.argv[1]
    host, original = HOSTS[lane]
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == host
    assert json.loads(Path("Meta/tools-release.json").read_bytes())["source_sha"] == original
    subprocess.run([sys.executable, ".github/scripts/install-tools.py", "--archive-only"], check=True)
    fixture = Path(FIXTURE)
    before = fixture.read_bytes()
    after = blob(REVISION)
    assert before == blob(original) and before != after
    output = Path(os.environ["RUNNER_TEMP"]) / "deposit-fixture-output"
    output.mkdir()
    expected = set(json.loads(Path(__file__).with_name("case-ids.json").read_bytes()))
    observations = {}
    passed = True
    for phase, payload in (("selected", after), ("rollback", before), ("restored", after)):
        fixture.write_bytes(payload)
        rows = {}
        exits = {}
        for project, methods in SELECTIONS.items():
            folder = output / phase / project
            folder.mkdir(parents=True)
            project_file = ROOT / "tools/tests" / project / (project + ".csproj")
            filter_arg = "|".join("FullyQualifiedName=" + method for method in methods)
            command = ["make", "-C", "tools", "test", "TEST_PROJECT=" + str(project_file), "TEST_FILTER=" + filter_arg]
            with (folder / "stdout").open("wb") as stdout, (folder / "stderr").open("wb") as stderr:
                run = subprocess.run(command, stdout=stdout, stderr=stderr,
                                     env=os.environ | {"TEST_RESULTS_DIRECTORY": str(folder / "trx")})
            exits[project] = run.returncode
            for trx in folder.glob("trx/**/*.trx"):
                for row in ET.parse(trx).findall(".//{*}UnitTestResult"):
                    test_id = row.attrib["testId"]
                    assert test_id not in rows
                    rows[test_id] = {"name": row.attrib["testName"], "outcome": row.attrib["outcome"]}
        failed = {key for key, row in rows.items() if row["outcome"] != "Passed"}
        ok = len(rows) == 12 and expected <= rows.keys()
        ok &= failed == (expected if phase == "rollback" else set())
        ok &= all(bool(code) == (phase == "rollback") for code in exits.values())
        passed &= ok
        observations[phase] = {"sha256": hashlib.sha256(payload).hexdigest(), "cases": rows, "exit": exits, "qualified": ok}
        (output / "observations.json").write_text(json.dumps(
            {"host": host, "original": original, "changed_fixture": REVISION, "phases": observations}, indent=2))
        print(lane, phase, len(rows), len(failed), exits, flush=True)
    assert passed, "inspect original TRX and command output for this host"


if __name__ == "__main__":
    main()
