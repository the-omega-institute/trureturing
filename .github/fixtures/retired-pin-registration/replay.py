"""Measure the lock and its FILEMAP entry through actual project and admission commands."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess

out = Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
out.mkdir(exist_ok=True)
refs = json.loads(os.environ["RETIREMENT_REFS"])
rows = {}
def save():
    (out/"results.json").write_text(json.dumps(dict(platform=platform.system(),refs=refs,rows=rows),indent=2)+"\n")
def git(*args):
    return subprocess.check_output(["git",*args],text=True).strip()
def tool(profile,name,exe=None):
    path = Path(subprocess.check_output(["mise","-q","-C",profile,"exec","http:"+name,"--","sh","-ec",
        'command -v "$1"',"sh",exe or name],text=True).strip())
    assert path.is_file()
    return path
def switch(name):
    git("switch","--quiet","--detach",refs[name])
    assert git("rev-parse","HEAD")==refs[name] and not git("status","--porcelain")
def measure(name,args):
    proc=subprocess.run(args,capture_output=True)
    for suffix,data in (("out",proc.stdout),("err",proc.stderr)):
        (out/(name+"."+suffix)).write_bytes(data)
    lines=[s for s in (proc.stdout+b"\n"+proc.stderr).splitlines() if s.startswith(b"FILEMAP-")]
    failures=[s.decode(errors="replace") for s in proc.stderr.splitlines() if s.startswith(b"INFRASTRUCTURE_FAILURE")]
    rows[name]=dict(sha=git("rev-parse","HEAD"),exit=proc.returncode,count=len(lines),
        findings=hashlib.sha256(b"\n".join(lines)).hexdigest(),failure=[s[:260] for s in failures],
        original_failure_sha256=[hashlib.sha256(s.encode()).hexdigest() for s in failures])
    save()
    return lines
switch("both")
exe=tool("Meta/current-admission","trureturing-admission")
os.environ["TRURETURING_DELTA_SCRIBE_PROJECTION"]=str(tool("Meta/local-gate","trureturing-scribe-lean-inputs","trureturing-scribe"))
os.environ["TRURETURING_SCRIBE_CONTENT"]=str(tool("Meta/scribe-content","trureturing-scribe-content","trureturing-scribe"))
os.environ["TRURETURING_ADMISSION_REPORT_WORKSPACE"]=str(tool("Meta/scoped-report-workspace","trureturing-compiled-judge-runtime"))
projects=tool(".","trureturing-compiled-judge-runtime").parent/"engineering-project-files.txt"
assert projects.is_file()
os.environ["TRURETURING_ENGINEERING_PROJECT_FILES"]=str(projects)
reports=out/"empty-reports.nul"
reports.write_bytes(b"")
findings={}
def admit(name,base):
    paths=out/(name+"-changed.nul")
    paths.write_bytes(subprocess.check_output(["git","diff","--name-only","-z",base,"HEAD"]))
    measure(name+"-source",[exe,"check-source","--current","--protected-base",base])
    measure(name+"-delta",[exe,"check-delta","--protected-base",base,"--changed-paths-from",paths,"--scoped-reports-from",reports])
for name in ("lock-only","both"):
    switch(name)
    assert not Path("tools").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
    findings[name]=measure(name,["make","filemap-conform"])
    assert findings[name] == measure(name+"-registered",["make","ci-unit","UNIT=filemap"])
    assert rows[name]["exit"] == rows[name+"-registered"]["exit"] == 2
    admit(name,refs["original"])
    assert not list(Path("build/tools-releases").glob("*.tar.gz"))
admit("row-after-retirement",refs["lock-only"])
removed=[line for line in findings["lock-only"] if b" Meta/tools-release.json:" in line]
assert len(removed)==3 and [line for line in findings["lock-only"] if line not in removed]==findings["both"]
switch("original")
pin=json.loads(Path("Meta/tools-release.json").read_bytes())["sha256"]
assert not measure("historical",["make","filemap-conform"]) and rows["historical"]["exit"]==0
archive=Path("build/tools-releases")/(pin+".tar.gz")
with archive.open("rb") as f:
    assert hashlib.file_digest(f,"sha256").hexdigest()==pin
assert Path("tools/.release-sha256").read_text().strip()==pin
Path("tools").rename(out.parent/"pin-historical-tools")
switch("decl-only")
findings["decl-only"]=measure("decl-only",["make","filemap-conform"])
assert rows["decl-only"]["exit"]==2 and any(b"Meta/tools-release.json" in line for line in findings["decl-only"])
Path("tools").rename(out.parent/"pin-historical-unregistered-tools")
switch("both")
admit("authenticated-both",refs["original"])
assert not Path("tools/.release-sha256").exists()
(out/"receipt.json").write_text(json.dumps(dict(platform=platform.system(),refs=refs,rows=rows,
    removed=[s.decode() for s in removed],archive_sha256=pin),indent=2)+"\n")
