"""Prepare or exercise a genuine linked checkout of the numbered retirement candidate."""
from hashlib import file_digest,sha256
from pathlib import Path
import base64
import json
import os
import platform
import shutil
import subprocess
import sys

fx=Path(__file__).resolve().parent
workspace=Path(os.environ["GITHUB_WORKSPACE"])
subject=workspace/"subject"
host=workspace/"linked"
out=Path(os.environ["RUNNER_TEMP"])/"fork-public-check"
spec=json.loads((fx/"fork-states.json").read_bytes())
def git(*args,folder=host):
    return subprocess.check_output(["git",*args],cwd=folder,text=True).strip()
def state():
    return git("rev-parse","HEAD^{tree}")
def exercise(label,cmd,code,marker,env):
    log=out/(label+".log")
    with log.open("wb") as stream:
        p=subprocess.run(cmd,cwd=host,env=env,stdout=stream,stderr=subprocess.STDOUT)
    text=log.read_text(errors="replace")
    if p.returncode!=code or marker not in text:
        print(label,p.returncode,text[-3800:],flush=True)
        raise RuntimeError(label)
    return {"exit":p.returncode,"sha256":sha256(log.read_bytes()).hexdigest()}
def apply(name,expected):
    patch=out/(name+".patch")
    patch.write_bytes(base64.b64decode((fx/name).read_bytes(),validate=True))
    git("apply","--index","--",str(patch))
    assert git("write-tree")==expected
    git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Apply measured retirement configuration")
    patch.unlink()
def clean_host():
    assert not (host/"tools/.release-sha256").exists() and not (host/"Meta/tools-release.json").exists()
    assert not list((host/"build/tools-releases").glob("*.tar.gz"))
def prepare():
    out.mkdir()
    assert git("rev-parse","HEAD",folder=subject)==spec["original"]
    git("worktree","add","-q","--detach",str(host),spec["original"],folder=subject)
    git("update-ref","refs/remotes/origin/dev",spec["base"])
    apply("fork-previous.b64",spec["previous_tree"])
    clean_host()
    assert not (host/"tools").exists() and state()==spec["previous_tree"]
def check():
    module="D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena"
    env=os.environ|dict(SCRIBE_DOTNET=str(Path(shutil.which("dotnet")).resolve(strict=True)),
                       LAKE_CACHE_DIR=str(host/".lake/ci-artifact-cache"),PYTHONDONTWRITEBYTECODE="1")
    command=spec["fork"]["command"]
    pins=spec["fork"]["proof"]["pins"]
    expected_report=host/".lake/build/stratalint/scoped-lean-report.json"
    rows={}
    def public(label):
        clean_host()
        assert all(sha256((host/p).read_bytes()).hexdigest()==digest for p,digest in pins.items())
        head=git("rev-parse","HEAD")
        args=[*command,"--repository",str(host),"--base",head,"--module",module]
        row=exercise(label,args,0,"FORK_CHECK_OK",env)
        assert "FORK_AUDIT" in (out/(label+".log")).read_text(errors="replace")
        with expected_report.open("rb") as report: row["report"]=file_digest(report,"sha256").hexdigest()
        with expected_report.with_suffix(".json.materials.zip").open("rb") as archive: row["material"]=file_digest(archive,"sha256").hexdigest()
        row["tree"]=state()
        clean_host()
        tracked=git("diff","--name-only","HEAD").splitlines()
        allowed={"Blueprint/"+module.replace(".","/")+".md"}
        assert set(tracked)<=allowed,tracked
        if tracked:git("restore","--",*tracked)
        return row,args
    rows["parent"],_=public("parent")
    apply("fork-selected.b64",spec["selected_tree"])
    rows["selected"],args=public("selected")
    audit=host/"Meta/fork-audit/mise.toml"
    before=audit.read_bytes()
    try:
        audit.unlink()
        rows["without_audit"]=exercise("without-audit",args,1,"missing required fork audit pin",env)
    finally:
        audit.write_bytes(before)
    rows["restored"],_=public("restored")
    assert rows["parent"]["tree"]==spec["previous_tree"] and rows["selected"]["tree"]==rows["restored"]["tree"]==spec["selected_tree"]
    assert len({rows[k]["report"] for k in ("parent","selected","restored")})==1
    (out/"receipt.json").write_text(json.dumps(dict(arch=platform.machine(),module=module,rows=rows,pins=pins),indent=2)+"\n")
if __name__=="__main__":
    if sys.argv[1]=="prepare":prepare()
    else:check()
