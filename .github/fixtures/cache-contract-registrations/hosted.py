"""Run the historical xUnit selector with eight declared inputs and withdraw its loader."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from xml.etree import ElementTree

host = Path.cwd()
producer = host.parent/"tools-source"
settings = host.parent/"controls/.github/fixtures/cache-contract-registrations/lean-selection.json"
spec = json.loads(settings.read_bytes())
scratch = Path(os.environ["RUNNER_TEMP"])
out = scratch/"cache-contract-registrations"
out.mkdir()


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args], text=True).strip()


assert git(host, "rev-parse", "HEAD") == spec["host"]
assert git(producer, "rev-parse", "HEAD") == spec["source"]
owner = "StrataLint.Lean.Tests"
project = f"tools/tests/{owner}/{owner}.csproj"
binary = scratch/"lean-project-assemblies"
subprocess.run(["dotnet","build",project,"-c","Release","-p:RestoreLockedMode=true",
                "-p:SatelliteResourceLanguages=en",f"-p:OutDir={binary}/","-nr:false"],cwd=producer,check=True)
dll = binary/(owner+".dll")
assert dll.is_file()
assert not (host/"tools").exists()
(host/"Meta/tools-release.json").unlink()
view = scratch/"Lean selection inputs"
view.mkdir()
for name, props in spec["files"].items():
    source = producer/name
    assert source.is_file() and not source.is_symlink()
    dest = view/name
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(source,dest)
    assert hashlib.sha256(dest.read_bytes()).hexdigest()==props["sha256"]
    assert os.access(dest,os.X_OK)==props["executable"]


def run(label, checkout):
    folder = out/label
    folder.mkdir()
    command = ["dotnet","vstest",dll,"--TestCaseFilter:FullyQualifiedName~LeanReportSelectionTests.RegisteredSelectionContract",
               "--Logger:trx;LogFileName=result.trx",f"--ResultsDirectory:{folder}"]
    with (folder/"console").open("wb") as log:
        proc = subprocess.run(command,cwd=host,env=os.environ|{"TRURETURING_TEST_CHECKOUT":str(checkout),
            "PYTHONDONTWRITEBYTECODE":"1"},stdout=log,stderr=subprocess.STDOUT)
    doc = ElementTree.parse(folder/"result.trx")
    methods = {t.get("id"):Path(t.find("{*}TestMethod").attrib["codeBase"]) for t in doc.findall(".//{*}UnitTest")}
    rows = {}
    for t in doc.findall(".//{*}UnitTestResult"):
        key = t.attrib["testId"]
        assert methods[key]==dll and key not in rows
        rows[key] = [t.attrib["testName"],t.attrib["outcome"]]
    assert set(rows)==set(spec["cases"])
    (folder/"measured.json").write_text(json.dumps({"exit":proc.returncode,"tests":rows},indent=2))
    return proc.returncode,rows


expected = 0,spec["cases"]
assert run("producer",producer)==expected
assert run("registered",view)==expected
loader = view/spec["withdrawn"]
loader.unlink()
try:
    rc, failed = run("withdrawn",view)
    assert rc==1 and failed=={k:[v[0],"Failed"] for k,v in spec["cases"].items()}
    trx = (out/"withdrawn/result.trx").read_bytes()
    assert b"lean-report-selection.py" in trx and b"FileNotFoundError" in trx
finally:
    shutil.copy2(producer/spec["withdrawn"],loader)
assert run("restored",view)==expected
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
(out/"measured.json").write_text(json.dumps({"host":spec["host"],"source":spec["source"],"files":spec["files"],
    "cases":spec["cases"],"withdrawn":spec["withdrawn"],"assembly_sha256":hashlib.sha256(dll.read_bytes()).hexdigest(),
    "restored":True},indent=2))
