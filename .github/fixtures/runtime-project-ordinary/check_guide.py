"""Replay the staged contributor guide on a clean host and retain the real test outputs."""
from pathlib import Path
import json
import hashlib
import os
import re
import subprocess
import sys
import tarfile
from xml.etree import ElementTree

runner = Path(os.environ["RUNNER_TEMP"])
root = Path.cwd()
out = runner / "configuration-guide"
out.mkdir()
guide = (root / "docs/CONTRIBUTING.md").read_text()
project_name = sys.argv[2] if len(sys.argv) > 2 else "Configuration"
matching_case = sys.argv[3] if len(sys.argv) > 3 else "RouteSkeletonEmitsEditMe"
assert project_name.isidentifier() and matching_case.isidentifier()
assembly = f"StrataLint.{project_name}.Tests"


def block(heading):
    section = guide.split("### " + heading + "\n", 1)[1].split("\n### ", 1)[0]
    command, = re.findall(r"(?ms)^```sh\n(.*?)\n```$", section)
    return command


def run(phase, command):
    dest = out / phase
    dest.mkdir()
    scratch = runner / ("temporary-" + phase)
    scratch.mkdir()
    env = os.environ | {"TMPDIR": str(scratch), "TEST_RESULTS_DIRECTORY": str(dest / "trx"),
                        "MISE_TRUSTED_CONFIG_PATHS": str(scratch), "DOTNET_CLI_TELEMETRY_OPTOUT": "1"}
    for key in ("TEST_PROJECT", "CI_DOTNET_PREPARED", "CI_DOTNET_EVIDENCE_PREPARED", "MAKEFLAGS", "TEST_FILTER"):
        env.pop(key, None)
    (dest / "command.sh").write_text(command + "\n")
    with (dest / "stdout").open("wb") as stdout, (dest / "stderr").open("wb") as stderr:
        proc = subprocess.run(["bash", "-c", command], cwd=root, env=env, stdout=stdout, stderr=stderr, timeout=1400)
    tests = {}
    for trx in (dest / "trx").rglob("*.trx"):
        doc = ElementTree.parse(trx)
        owners = {e.get("id"): Path(e.attrib["storage"].replace("\\", "/")).name.lower() for e in doc.findall(".//{*}UnitTest")}
        for result in doc.findall(".//{*}UnitTestResult"):
            ident = result.attrib["testId"]
            assert ident not in tests and owners[ident] == assembly.lower() + ".dll"
            tests[ident] = [result.attrib["testName"], result.attrib["outcome"]]
    record = {"exit": proc.returncode, "tests": tests}
    if phase != "original":
        fixture, = scratch.glob("trureturing-solution.*")
        assert not (fixture / "Meta/tools-release.json").exists()
        assert not list((fixture / "build/tools-releases").glob("*.tar.gz"))
        revision = subprocess.check_output(["git", "-C", fixture, "rev-parse", "FETCH_HEAD^{commit}"], text=True).strip()
        record["source"] = revision
    (dest / "measured.json").write_text(json.dumps(record, indent=2))
    return record


revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
assert revision == sys.argv[1]
pinfile = root / "Meta/tools-release.json"
pin = json.loads(pinfile.read_bytes())
project = f"tools/tests/{assembly}/{assembly}.csproj"
source_command = block("Test the full managed solution")
assert source_command.strip().endswith('make -C "$solution_checkout/tools" test')
selected_command = block(f"Test the {project_name} project")
assert selected_command.endswith("test TEST_PROJECT=" + project)
setup, _, last = source_command.rpartition("\n")
assert setup and pin["source_sha"] in setup and pin["version"] in setup
original = "make --no-print-directory -C tools test TEST_PROJECT=" + project
subprocess.run(["python3", ".github/scripts/install-tools.py", "--archive-only"], check=True)
tarball = root / "build/tools-releases" / (pin["sha256"] + ".tar.gz")
with tarball.open("rb") as stream:
    assert hashlib.file_digest(stream, "sha256").hexdigest() == pin["sha256"]
historical = run("original", original)
assert historical["exit"] == 0 and historical["tests"]
# Archive and source are measured on separate checkouts, including separate package caches.
clean = runner / "configuration-retired"
subprocess.run(["git", "clone", "--local", "--quiet", "--no-checkout", root, clean], check=True)
subprocess.run(["git", "-C", clean, "checkout", "--quiet", "--detach", revision], check=True)
root = clean
(root / "Meta/tools-release.json").unlink()
assert not (root / "tools").exists()
active = run("selected", setup + "\n" + selected_command)
assert active["source"] == pin["source_sha"] and active["tests"] == historical["tests"] and active["exit"] == historical["exit"]
filtered = run("filtered", setup + "\n" + selected_command + " TEST_FILTER=FullyQualifiedName~" + matching_case)
assert len(filtered["tests"]) == 1 and set(filtered["tests"]) < set(active["tests"]) and filtered["exit"] == 0
no_match = run("no-match", setup + "\n" + selected_command + " TEST_FILTER=FullyQualifiedName=Documented.Missing.Scenario")
assert no_match["exit"] != 0 and not no_match["tests"]
# Only the Tools revision changes. All host-side component pins are read from this same checkout.
previous = json.loads((runner / "previous.json").read_bytes())
assert previous["source_sha"] != pin["source_sha"]
old_setup = setup.replace("tools_tag=" + pin["version"], "tools_tag=" + previous["version"]).replace(
    "tools_revision=" + pin["source_sha"], "tools_revision=" + previous["source_sha"])
assert old_setup != setup
back = run("rollback", old_setup + "\n" + selected_command)
assert back["source"] == previous["source_sha"] and back["exit"] == 0 and back["tests"] == historical["tests"]
restored = run("restored", setup + "\n" + selected_command)
assert restored == active and not (root / "tools").exists() and not (root / "Meta/tools-release.json").exists()
(out / "verified.json").write_text(json.dumps({"revision": revision, "pin": pin, "rollback": previous,
     "count": len(active["tests"]), "filter_count": len(filtered["tests"]), "no_match_exit": no_match["exit"]}, indent=2))
