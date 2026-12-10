import json,os,subprocess
from pathlib import Path
spec=json.loads((Path(__file__).resolve().parent/'registration.json').read_bytes())
from xml.etree import ElementTree
def check_project(host, out, local, project, selection, label, expect):
    suite = project
    location = out / label
    location.mkdir()
    target = "TEST_PROJECT=tools/tests/" + suite + "/" + suite + ".csproj"
    p = subprocess.run(["make", "test-project", target, "TEST_FILTER=" + selection],
                       cwd=host, env=local | {"TEST_RESULTS_DIRECTORY": str(location)}, capture_output=True)
    (location / "stdout").write_bytes(p.stdout)
    (location / "stderr").write_bytes(p.stderr)
    rows = {}
    for trx in location.glob("invocation.*/*.trx"):
        for case in ElementTree.parse(trx).findall(".//{*}UnitTestResult"):
            assert case.get("testId") not in rows
            rows[case.get("testId")] = [case.get("testName"), case.get("outcome")]
    if expect:
        assert p.returncode == 0 and len(rows) == expect, (label, p.returncode, rows, p.stderr[-1800:])
        assert all(row[1] == "Passed" for row in rows.values())
    return {"exit": p.returncode, "tests": rows}
"""Run the installed historical test suites and the current local and public Scribe resource entries."""
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import base64
import json
import re
import subprocess


@contextmanager
def replaced(path, data):
    saved=path.read_bytes()
    try:
        path.write_bytes(data)
        yield
    finally:
        path.write_bytes(saved)


def exercise_readers(host,out,spec,env):
    ref=spec["release_shell"]
    assert not (host/ref["shell"]).exists()
    runs={}
    with TemporaryDirectory(dir=out.parent) as tmp:
        private=Path(tmp).resolve()
        local=env|{"MISE_"+k+"_DIR":str(private/k.lower()) for k in ("CONFIG","DATA","CACHE","STATE")}
        mise=["mise","--quiet","-C",host/"Meta/admission-test-project"]
        subprocess.run([*mise,"install","http:trureturing-admission"],env=local,check=True)
        issued=Path(subprocess.check_output([*mise,"where","http:trureturing-admission"],env=local,text=True).strip())
        assert issued.resolve().is_relative_to(private/"data")
        shell=issued/"project-tests/workflow"/ref["shell"]
        assert sha256(shell.read_bytes()).hexdigest()==ref["digest"]
        for project,reference in ref["readers"].items():
            workflow=project=="WorkflowScript"
            selector=("FullyQualifiedName~ScribeReleaseScriptTests|FullyQualifiedName=StrataLint.WorkflowScript.Tests.MakeWorkflowTests.MakefileIsAThinCompleteDispatchTable"
                      if workflow else "FullyQualifiedName~ReleaseCommandsRemainVisibleToTheExtractor|FullyQualifiedName~EveryCliVerbTheRepositoryInvokesIsImplemented")
            def run(label):
                return check_project(host,out,local,"StrataLint."+project+".Tests",selector,project+"-"+label,0)
            baseline=run("present")
            assert baseline["tests"]==reference["tests"]
            target=shell if workflow else host/".config/mise/conf.d/scribe.toml"
            bad=b"#!/bin/bash\nexit 2\n" if workflow else target.read_bytes().replace(b"trureturing-harness-scribe/releases",b"unselected-owner/releases")
            assert bad != target.read_bytes()
            with replaced(target,bad):
                damaged=run("damaged")
            assert damaged["exit"]!=0
            assert damaged["tests"]=={k:[n,"Failed" if workflow or n.endswith("ReleaseCommandsRemainVisibleToTheExtractor") else orig]
                                      for k,(n,orig) in reference["tests"].items()}
            restored=run("restored")
            assert restored==baseline
            runs[project]=dict(present=baseline,damaged=damaged,restored=restored)
    subprocess.run(["rustup","toolchain","install","1.95.0","--profile","minimal"],env=env,check=True)
    log=out/"release.log"
    with log.open("wb") as stream:
        subprocess.run(["make","scribe-release"],cwd=host,env=env,stdout=stream,stderr=subprocess.STDOUT,check=True)
    rows=re.findall(r"^resources (release|verify-release): entries=(\d+) totalSha256=([a-f0-9]{64})$",log.read_text(),re.M)
    assert len(rows)==2 and [row[0] for row in rows]==["release","verify-release"] and rows[0][1:]==rows[1][1:]
    generated=host/"Generated/scribe-release"
    assert int(rows[0][1])>0 and (generated/"StrataLint.Scribe.ResourceBundle.dll").is_file()
    pack=generated/"scribe-resources.zip"
    with ZipFile(pack) as z: assert z.testzip() is None
    release=dict(entries=int(rows[0][1]),manifest=rows[0][2],size=pack.stat().st_size,archive=sha256(pack.read_bytes()).hexdigest())
    profile=host/"Meta/scribe-fetch/mise.toml"
    issued=profile.read_bytes()
    assert sha256(issued).hexdigest()==ref["fetch_pin"] and sha256((host/"Meta/scribe-publish/mise.toml").read_bytes()).hexdigest()==ref["publish_profile"]
    reference=ref["resource"]
    public=host/"Generated/scribe-resources"/reference["address"]/"scribe-resources.zip"
    fetched={}
    for phase, pin in (("selected",issued),("rollback",base64.b64decode(ref["rollback"])),("restored",issued)):
        with TemporaryDirectory(dir=out.parent) as tmp,replaced(profile,pin):
            local=env|{"MISE_"+k+"_DIR":str(Path(tmp)/k.lower()) for k in ("DATA","CACHE","STATE")}
            public.unlink(missing_ok=True)
            codes=[]
            for mode,digest in (("cold",reference["address"]),("warm",reference["address"]),("invalid","invalid")):
                proc=subprocess.run(["make","scribe-release-fetch","DIGEST="+digest],cwd=host,env=local,capture_output=True)
                text=proc.stdout+proc.stderr
                (out/(phase+"-"+mode+".log")).write_bytes(text)
                assert proc.returncode==(2 if mode=="invalid" else 0)
                assert (b"InvalidDigest" if mode=="invalid" else ("entries="+str(reference["entries"])+" totalSha256="+digest).encode()) in text
                assert public.stat().st_size==reference["zip_bytes"] and sha256(public.read_bytes()).hexdigest()==reference["zip_sha256"]
                codes.append(proc.returncode)
            fetched[phase]=codes
    assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    (out/"scribe-release-166.json").write_text(json.dumps(dict(tree=spec["selected_tree"],readers=runs,release=release,fetch=fetched),indent=2)+"\n")

exercise_readers(Path.cwd(),Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations',spec,os.environ | {'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(Path.cwd()),'MISE_CEILING_PATHS':str(Path.cwd().parent)})
