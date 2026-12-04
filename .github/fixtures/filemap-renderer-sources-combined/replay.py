"""Compare the public FILEMAP command, including its historical and single-binding controls."""
from pathlib import Path
import hashlib
import json
import os
import subprocess

out = Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
out.mkdir(exist_ok=True)
cfg = json.loads(os.environ["RENDERER_REFS"])
rows = {}
diagnostics = {}
def git(*args):
    return subprocess.check_output(["git",*args],text=True).strip()
def switch(sha):
    git("switch","--quiet","--detach",sha)
    assert git("rev-parse","HEAD")==sha and not git("status","--porcelain")
def run(name,args):
    p = subprocess.run(["make",*args],capture_output=True)
    for suffix,data in [("stdout",p.stdout),("stderr",p.stderr)]:
        (out/f"{name}.{suffix}").write_bytes(data)
    lines=(p.stdout+b"\n"+p.stderr).splitlines()
    findings=[v for v in lines if v.startswith(b"FILEMAP-")]
    diagnostics[name]=findings
    rows[name]=dict(revision=git("rev-parse","HEAD"),exit=p.returncode,count=len(findings),
                    sha256=hashlib.sha256(b"\n".join(findings)).hexdigest(),
                    infrastructure=[v.decode(errors="replace") for v in lines if b"INFRASTRUCTURE_FAILURE" in v])
    print(name,rows[name],flush=True)
    (out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
    return p
for name,rev in cfg["cold"].items():
    switch(rev)
    assert git("rev-parse","HEAD^")==cfg["full"][name]
    assert not Path("tools").exists() and not Path("build/tools-releases").exists()
    run(name,["filemap-conform"])
    assert not Path("tools").exists() and not Path("build/tools-releases").exists()
orig = diagnostics["original"]
good = diagnostics["candidate"]
assert orig==diagnostics["previous-binding"]==diagnostics["previous-checker"]
actor_names = {b"DescribeRepositoryValidator", b"StatementProjectionFixtureLoader", b"LibraryNoteCatalog",
               b"ProblemCandidateCatalog", b"StatementProjectionReconciliation"}
patterns = {b"tools/StrataLint.Scribe/**/*.cs"}
verifiers = {b"LibraryNoteCatalog", b"ProblemCandidateCatalog", b"StatementProjectionFixtureLoader"}
def supplied_verifier(detail):
    return any(b"verified_by names " + n + b"," in detail for n in verifiers)
def fields(line):
    code, _, rest = line.partition(b" ")
    path, _, detail = rest.partition(b": ")
    return code, path, detail
verifier_paths = {path for code,path,detail in map(fields,orig)
                  if code==b"FILEMAP-DATA-VERIFIER-DANGLING" and supplied_verifier(detail)}
assert verifier_paths
def addressed(line):
    code,path,detail = fields(line)
    if code==b"FILEMAP-PATTERN-EMPTY":
        return path in patterns
    if code==b"FILEMAP-ACTOR-DANGLING":
        return any(b" names "+n+b"," in detail for n in actor_names)
    if code==b"FILEMAP-DATA-VERIFIER-DANGLING":
        return supplied_verifier(detail)
    if code==b"FILEMAP-DATA-VERIFIER":
        return path in verifier_paths
    return False
removed=[line for line in orig if addressed(line)]
assert {p for c,p,v in map(fields,removed) if c==b"FILEMAP-PATTERN-EMPTY"} == patterns
assert {n for n in actor_names if any(b" names "+n+b"," in v for v in removed)} == actor_names
assert good==[line for line in orig if line not in removed] and len(good)>0
assert all(rows[n]["exit"]==2 and not rows[n]["infrastructure"] for n in ("original","candidate","previous-checker","previous-binding"))
assert rows["wrong-digest"]["exit"]!=0 and b"renderer sources differ from the registered Scribe package" in (out/"wrong-digest.stderr").read_bytes()+(out/"wrong-digest.stdout").read_bytes()
switch(cfg["cold"]["candidate"])
run("registered",["ci-unit","UNIT=filemap"])
assert diagnostics["registered"]==good
source=Path(cfg["source"])
source.parent.mkdir(parents=True,exist_ok=True)
source.write_text("public class LocalFilemapOverride {}\n")
git("add","-f",str(source));git("-c","user.name=fixture","-c","user.email=fixture@localhost","commit","-qm","Check an explicit Git removal of the renderer projection reader")
git("rm","-q",str(source))
run("staged-deletion",["filemap-conform"])
assert any(b"verified_by names StatementProjectionFixtureLoader," in s for s in diagnostics["staged-deletion"])
git("reset","--hard",cfg["cold"]["candidate"])
for name in ("original","candidate"):
    switch(cfg["full"][name])
    run(name+"-historical",["filemap-conform"])
    assert Path("tools/.release-sha256").is_file()
    for path in [Path("tools"),Path("build/tools-releases")]:
        if path.exists():path.rename(Path(os.environ["RUNNER_TEMP"])/(name+"-"+path.name))
assert diagnostics["original-historical"]==diagnostics["candidate-historical"]
assert rows["original-historical"]["exit"]==rows["candidate-historical"]["exit"]
assert not rows["candidate-historical"]["infrastructure"]
(out/"comparison.json").write_text(json.dumps(dict(removed=[s.decode() for s in removed]),indent=2)+"\n")
