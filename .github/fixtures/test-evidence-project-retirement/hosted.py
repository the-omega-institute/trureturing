"""Exercise the installed Engineering project and compare both production FILEMAP commands."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tarfile
import tomllib
import xml.etree.ElementTree as ET

cfg = json.loads(Path(__file__).with_name("selection.json").read_bytes())
root = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "test-evidence-evidence"
out.mkdir()
registry = Path("Meta/FILEMAP.toml")
mode = os.environ["SUBJECT"]
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS":str(root), "MISE_CEILING_PATHS":str(root.parent),
                    "MISE_ACTIVATE_AGGRESSIVE":"1", "SCRIBE_DOTNET":shutil.which("dotnet")}
states = {}
commands = {"direct":["make","filemap-conform"],"registered":["make","ci-unit","UNIT=filemap"]}


def git(*args):
    return subprocess.check_output(["git", *args])


def measure(phase):
    assert not git("status", "--porcelain")
    results = {}
    for key, cmd in commands.items():
        p = subprocess.run(cmd, env=env, capture_output=True, timeout=2400)
        for stream in ("stdout","stderr"):
            (out / (phase+"-"+key+"."+stream)).write_bytes(getattr(p,stream))
        lines = sorted(x.decode() for x in (p.stdout + b"\n" + p.stderr).splitlines() if x.startswith(b"FILEMAP-"))
        assert len(lines)==len(set(lines))
        assert (lines and p.returncode==2) or (not lines and p.returncode==0), (key,p.returncode,p.stderr[-1400:])
        results[key] = {"argv":cmd,"exit":p.returncode,"findings":lines}
    assert results["direct"]["findings"] == results["registered"]["findings"]
    assert not git("status", "--porcelain")
    if mode=="retired":
        assert not Path("Meta/tools-release.json").exists() and not Path("tools").exists()
        assert not list(Path("build/tools-releases").glob("*.tar.gz"))
    states[phase] = {"tree":git("rev-parse","HEAD^{tree}").decode().strip(),"results":results}
    return set(results["direct"]["findings"])


def checkout(rev):
    git("checkout","-q","--detach",rev)


def remove(patterns):
    raw=registry.read_bytes()
    for pat in patterns:
        line, = [l for l in raw.splitlines(keepends=True) if ('pattern = "'+pat+'"').encode() in l]
        raw=raw.replace(line,b"")
    registry.write_bytes(raw)
    git("add","--",str(registry))
    git("-c","user.name=Qualification","-c","user.email=qualification@invalid","commit","-qm","Withdraw the selected historical project registration")


def run_project():
    directory=out/"project-results"
    argv=["make","--no-print-directory","test-project","TEST_PROJECT="+cfg["project"]]
    p=subprocess.run(argv,env=env|{"TEST_RESULTS_DIRECTORY":str(directory)},capture_output=True,timeout=720)
    (out/"project.stdout").write_bytes(p.stdout)
    (out/"project.stderr").write_bytes(p.stderr)
    assert p.returncode==0,(p.returncode,p.stdout[-1000:],p.stderr[-1000:])
    files=list(directory.rglob("*.trx"))
    assert len(files)==1,files
    xml=ET.parse(files[0])
    rows={x.get("testId"):x.get("outcome") for x in xml.findall(".//{*}UnitTestResult")}
    assert rows==dict.fromkeys(cfg["identities"],"Passed"), rows
    return {"argv":argv,"exit":p.returncode,"tests":rows,"trx":str(files[0].relative_to(out))}


git("update-ref","refs/remotes/origin/dev",cfg["base"])
patterns=cfg["patterns"]
prefix=cfg["directory"]+"/"
if mode=="candidate":
    assert git("rev-parse","HEAD").decode().strip()==cfg["base"]
    subprocess.run(["make","install-tools"],env=env,check=True)
    pin=json.loads(Path("Meta/tools-release.json").read_bytes())
    assert pin==cfg["pin"]
    archive=Path("build/tools-releases")/(pin["sha256"]+".tar.gz")
    with archive.open("rb") as stream: assert hashlib.file_digest(stream,"sha256").hexdigest()==pin["sha256"]
    with tarfile.open(archive) as pkg:
        members={x.name.removeprefix("./"):hashlib.sha256(pkg.extractfile(x).read()).hexdigest()
                 for x in pkg if x.isfile() and x.name.removeprefix("./").startswith(prefix)}
    assert members==cfg["members"]
    assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest()==v for p,v in members.items())
    baseline=measure("historical")
    remove(patterns)
    mismatch=measure("withdrawn-declaration")
    added=mismatch-baseline
    assert not baseline-mismatch and added
    assert all(any(p in finding for p in members) for finding in added),sorted(added)
    assert all(any(p in finding for finding in added) for p in members),sorted(added)
    checkout(cfg["base"])
    assert measure("restored")==baseline
else:
    assert mode=="retired" and git("rev-parse","HEAD").decode().strip()==cfg["selected"]
    selected=measure("selected")
    checkout(cfg["retired"])
    rollback=measure("rollback")
    expected={"FILEMAP-PATTERN-EMPTY "+p+": non-run-local FILEMAP pattern matches no tracked repository path" for p in patterns}
    assert rollback-selected==expected and not selected-rollback,(rollback-selected,selected-rollback)
    checkout(cfg["selected"])
    remove(["LICENSE"])
    negative=measure("license-control")
    assert selected<negative and all("LICENSE" in line for line in negative-selected)
    checkout(cfg["selected"])
    assert measure("restored")==selected
def evidence_controls():
    results={}
    for phase, expression in (("filtered","FullyQualifiedName~RequiredIdentityCannotBeReplacedByTrxSelfReporting"),
                              ("no-match","FullyQualifiedName=Documented.Missing.Scenario")):
        directory=out/(phase+"-results")
        argv=["make","--no-print-directory","test-project","TEST_PROJECT="+cfg["project"],"TEST_FILTER="+expression]
        p=subprocess.run(argv,env=env|{"TEST_RESULTS_DIRECTORY":str(directory)},capture_output=True,timeout=720)
        (out/(phase+".stdout")).write_bytes(p.stdout)
        (out/(phase+".stderr")).write_bytes(p.stderr)
        files=list(directory.rglob("*.trx"))
        assert len(files)<=1
        tests={}
        if files:
            tests={x.get("testId"):x.get("outcome") for x in ET.parse(files[0]).findall(".//{*}UnitTestResult")}
        if phase=="filtered":
            assert p.returncode==0 and len(tests)==1 and set(tests).issubset(cfg["identities"])
            assert set(tests.values())=={"Passed"}
        else:
            assert p.returncode!=0 and not tests
            assert b"TEST_EVIDENCE_FAILED dotnet test executed zero tests" in p.stdout+p.stderr
        results[phase]=dict(argv=argv,exit=p.returncode,tests=tests)
    return results

project=run_project()
project['native_controls']=evidence_controls()
if mode=="retired": assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
(out/"verified.json").write_text(json.dumps({"config":cfg,"states":states,"project":project,"mode":mode,
    "system":platform.system(),"machine":platform.machine(),"controller":os.environ["GITHUB_SHA"]},indent=2)+"\n")
