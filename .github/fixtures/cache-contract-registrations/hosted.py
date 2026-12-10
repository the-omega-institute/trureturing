"""Run Playbook's installed and prepared project selectors on the historical host."""
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import tarfile
from xml.etree import ElementTree

host = Path.cwd()
base = host.parent
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations"
out.mkdir()
source = base / "tools-source"
admission = base / "admission-source"
def head(path):
    return subprocess.check_output(["git","-C",path,"rev-parse","HEAD"],text=True).strip()
def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()
def download(repo,tag,asset,digest):
    subprocess.run(["gh","release","download",tag,"-R","the-omega-institute/"+repo,"--pattern",asset,"--dir",scratch],check=True)
    path = scratch / asset
    assert sha(path)==digest
    return path
scratch = Path(os.environ["RUNNER_TEMP"]) / "playbook-installation"
scratch.mkdir()
assert head(host)=="85857ce8e90e3141aac4f78b7af74303c9209a1c"
assert head(source)=="92a07f69236957f0be625955c103ea83f1855893"
assert head(admission)=="0ba82eb5088566bf1a20d7ef4b8581eee47e2136"
assert json.loads((admission/"ci-detect/admission-source.json").read_bytes())["source"]==head(source)
sources=json.loads((base/"controls/.github/fixtures/cache-contract-registrations/releases.json").read_bytes())
system={"Linux":"linux-aarch64","Darwin":"macos-aarch64"}[platform.system()]
assert platform.machine() in ("arm64","aarch64")
owner="StrataLint.PlaybookScript.Tests"
prepared=scratch/"prepared"
subprocess.run(["dotnet","build",source/f"tools/tests/{owner}/{owner}.csproj","-c","Release",
                "-p:RestoreLockedMode=true","-p:UseAppHost=false","-p:SatelliteResourceLanguages=en",
                f"-p:OutDir={prepared}/","-nr:false"],cwd=source,check=True)
target=scratch/"cargo-target"
subprocess.run(["cargo","build","--locked","--bin","trureturing-admission","--target-dir",target],cwd=admission/"ci-detect",check=True)
suite=runpy.run_path(str(admission/"ci-detect/tests/installed_project_test.py"))
pin=json.loads((host/"Meta/tools-release.json").read_bytes())
historical=download("trureturing-tools",pin["version"],"trureturing-tools.tar.gz",pin["sha256"])
with tarfile.open(historical) as archive:
    for member in ("tools/Makefile","tools/scripts/workflow/playbook-workflows.sh"):
        archive.extract(member,host,filter="data")
prior=sources["prior"]
asset=f"trureturing-admission-{system}.tar.gz"
archive=download("trureturing-harness-ci",prior["tag"],asset,prior["files"][asset])
install=scratch/"install"
with tarfile.open(archive) as tar:
    for member in tar:
        if member.name=="trureturing-admission" or member.name.startswith("managed/"):
            tar.extract(member,install,filter="data")
driver=install/"trureturing-admission"
args=[driver,"project-test",suite["project"](owner)]
rollback=subprocess.run(args,cwd=host,capture_output=True)
assert rollback.returncode==2 and b"select a published canonical project" in rollback.stderr
(out/"rollback.stderr").write_bytes(rollback.stderr)
shutil.copy2(target/"debug/trureturing-admission",driver)
shutil.copytree(prepared,install/"project-tests/assemblies")
issued=download("trureturing-harness-lean","deposit-v0.1.0-alpha.4.pr.195","trureturing-lean-deposit-"+system,sources["deposits"][system])
deposit=install/"project-tests/playbook/trureturing-lean-deposit"
deposit.parent.mkdir()
shutil.copy2(issued,deposit)
deposit.chmod(0o755)
cases=json.loads((admission/"ci-detect/tests/documented_project_tests.json").read_bytes())["cases"]
suite["verify_playbook_script"](driver,prepared,host,out,cases)
assert sha(deposit)==sha(issued)
results={}
for trial in ("archive","installed","prepared","filtered","empty","damaged","restored"):
    trx,=(out/("playbook-"+trial)).rglob("*.trx")
    records={}
    for row in ElementTree.parse(trx).findall(".//{*}UnitTestResult"):
        key=row.attrib["testId"]
        assert key not in records
        records[key]=[row.attrib["testName"],row.attrib["outcome"]]
    results[trial]=records
(out/"qualified.json").write_text(json.dumps(dict(results=results,host=head(host),managed=head(source),admission=head(admission),deposit=sha(issued),rollback=rollback.returncode,prior=prior["tag"]),indent=2)+"\n")
