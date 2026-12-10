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
if assembly in ("StrataLint.Cache.Native.Tests", "StrataLint.ScriptTests", "StrataLint.Tests"):
    # These historical suites invoke Lean and Lake through the checkout.
    installer = host / "tools/scripts/workflow/install-lean-toolchain.sh"
    subprocess.run(["bash", installer, host / "lean-toolchain"], cwd=host, check=True)
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]

from urllib.request import urlopen
from hashlib import sha256
writer_file = 'tools/TestSupport/StrataLint.TestSupport/TestScratchRoot.cs'
candidate = '4d1489f254c739be402aecdbcc215c9f90a606c1'
with urlopen("https://raw.githubusercontent.com/the-omega-institute/trureturing-tools/"+candidate+"/"+writer_file) as response:
    changed = response.read()
assert sha256(changed).hexdigest() == '7a9ff4bea6f2ba59618d09eb17735473e1fb1c4fc8e21e766a49b6ae82fc9991'
for consumer in (host,source):
    material = consumer/writer_file
    assert sha256(material.read_bytes()).hexdigest() == '7e81ca304eccb91be67d839c0db7db1ec23b23d3898cdf83f9d5a99cd8236d68'
    material.write_bytes(changed)
(out/"writer.json").write_text(json.dumps(dict(source=candidate, original='7e81ca304eccb91be67d839c0db7db1ec23b23d3898cdf83f9d5a99cd8236d68', candidate='7a9ff4bea6f2ba59618d09eb17735473e1fb1c4fc8e21e766a49b6ae82fc9991')))

old = measure(host, "archive")
new = measure(source, "source")
assert old == new, "The archive and source selected different cases or exit codes"
actual = old["project"]["tests"]
assert len(actual) == 93
assert old["project"]["exit"] == (2 if any(v[1] == "Failed" for v in actual.values()) else 0)
assert list(old["filtered"]["tests"]) == ['0c2c7710-c605-7c9b-dc0d-6ea26f5212df']
assert old["filtered"]["exit"] == 0 and len(old["filtered"]["tests"]) == 1
assert set(old["filtered"]["tests"]) <= set(old["project"]["tests"])
assert all(old[name]["exit"] != 0 and not old[name]["tests"] for name in ("no-match", "missing"))
assert not (source / "Meta/tools-release.json").exists()
assert not list((source / "build/tools-releases").glob("*.tar.gz"))
summary = {"revision": revision, "pin": pin, "members": members, "cases": old}
(out / "verified.json").write_text(json.dumps(summary, indent=2))
