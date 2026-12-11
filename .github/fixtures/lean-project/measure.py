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
if assembly == "StrataLint.Lean.Tests":
    # The historical test builds a tiny Lean library and verifies Lake reuses it after the setup files are deleted.
    installer = host / "tools/scripts/workflow/install-lean-toolchain.sh"
    subprocess.run(["bash", installer, host / "lean-toolchain"], cwd=host, check=True)
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
toolchain = (host / "lean-toolchain").read_text().strip()
assert (source / "lean-toolchain").read_text().strip() == toolchain
tools = {name: subprocess.check_output(["elan", "which", name], cwd=host, text=True).strip()
         for name in ("lean", "lake")}
for name, path in tools.items():
    assert Path(path).is_file() and os.access(path, os.X_OK)
    assert subprocess.check_output(["elan", "which", name], cwd=source, text=True).strip() == path
(out / "toolchain.json").write_text(json.dumps({"pin": toolchain, "tools": tools}, indent=2))
mise_version = subprocess.check_output(["mise", "--version"], cwd=host, text=True).strip()
assert mise_version.split()[0] == "2026.11.12", mise_version
(out / "mise-version.txt").write_text(mise_version + "\n")
old = measure(host, "archive")
new = measure(source, "source")
assert old == new, "The archive and source selected different cases or exit codes"
actual = old["project"]["tests"]
assert len(actual) == 111
assert old["project"]["exit"] == (2 if any(v[1] == "Failed" for v in actual.values()) else 0)
assert list(old["filtered"]["tests"]) == ['37ceea03-01af-6fa8-4ec9-99e01af3c052']
assert old["filtered"]["exit"] == 0 and len(old["filtered"]["tests"]) == 1
assert set(old["filtered"]["tests"]) <= set(old["project"]["tests"])
assert all(old[name]["exit"] != 0 and not old[name]["tests"] for name in ("no-match", "missing"))
assert not (source / "Meta/tools-release.json").exists()
assert not list((source / "build/tools-releases").glob("*.tar.gz"))
summary = {"revision": revision, "pin": pin, "members": members, "cases": old}
(out / "verified.json").write_text(json.dumps(summary, indent=2))
