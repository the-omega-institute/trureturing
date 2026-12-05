"""Compare a single FILEMAP declaration, including a rollback and invalid roles."""
from pathlib import Path
import hashlib
import json
import os
import subprocess

refs = json.loads(os.environ["ENGINEERING_ROLE_REFS"])
out = Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
out.mkdir(exist_ok=True)
rows = {}
diagnostics = {}
def git(*args):
    return subprocess.check_output(["git",*args],text=True).strip()
def switch(ref):
    git("switch","--quiet","--detach",ref)
    assert git("rev-parse","HEAD") == ref and not git("status","--porcelain")
def measure(label,*args):
    process = subprocess.run(["make",*args],capture_output=True)
    for suffix,data in (("out",process.stdout),("err",process.stderr)):
        (out/(label+"."+suffix)).write_bytes(data)
    raw = process.stdout+b"\n"+process.stderr
    lines = [x for x in raw.splitlines() if x.startswith(b"FILEMAP-")]
    diagnostics[label] = lines
    rows[label] = dict(revision=git("rev-parse","HEAD"),count=len(lines),exit=process.returncode,
                       sha256=hashlib.sha256(b"\n".join(lines)).hexdigest())
    (out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
    assert b"INFRASTRUCTURE_FAILURE" not in raw,raw[-2000:]
    return lines
scope = out/"project-scope.json"
scope.write_text(json.dumps(dict(paths=["Meta/engineering-projects.json"],actors=True,related_patterns=[]))+"\n")
for label,sha in refs["cold"].items():
    switch(sha)
    assert git("diff","--name-status","HEAD^","HEAD") == "D\tMeta/tools-release.json"
    assert not Path("tools").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
    direct=measure(label,"filemap-conform")
    assert rows[label]["exit"] == 2 and direct
    unit=label+"-registered"
    assert measure(unit,"ci-unit","UNIT=filemap") == direct and rows[unit] == rows[label]
    measure(label+"-scoped","filemap-conform","FILEMAP_SCOPE="+str(scope))
    assert not Path("tools").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
for suffix in ("","-registered","-scoped"):
    old,new,bad,rollback = [diagnostics[k+suffix] for k in ("original","candidate","invalid","rollback")]
    assert old == rollback
    removed = [line for line in old if b" Meta/engineering-projects.json: " in line and b" names RegisteredCheckMaterials," in line]
    assert len(removed) == 2 and sum(b"consumed_by" in s for s in removed) == 1 and sum(b"verified_by" in s for s in removed) == 1
    assert [line for line in old if line not in removed] == new
    decoys = [line for line in bad if b" Meta/engineering-projects.json: " in line and
              (b"consumed_by names SL-999," in line or b"verified_by names UnregisteredEngineeringVerifier," in line)]
    assert len(decoys) == 2 and [line for line in bad if line not in decoys] == new
for label in ("original","candidate"):
    switch(refs["full"][label])
    pin=json.loads(Path("Meta/tools-release.json").read_bytes())
    files=measure(label+"-historical","filemap-conform")
    assert not files and rows[label+"-historical"]["exit"] == 0
    assert measure(label+"-historical-registered","ci-unit","UNIT=filemap") == files
    assert rows[label+"-historical-registered"] == rows[label+"-historical"]
    assert Path("tools/.release-sha256").read_text().strip() == pin["sha256"]
    archive=Path("build/tools-releases")/(pin["sha256"]+".tar.gz")
    with archive.open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest() == pin["sha256"]
    for p in (Path("tools"),Path("build/tools-releases")):
        p.rename(out.parent/(label+"-historical-"+p.name))
(out/"comparison.json").write_text(json.dumps(rows,indent=2)+"\n")
