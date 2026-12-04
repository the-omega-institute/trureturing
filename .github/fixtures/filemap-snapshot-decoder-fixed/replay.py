"""Compare the public FILEMAP command, including its historical and single-binding controls."""
from pathlib import Path
import hashlib
import json
import os
import subprocess

out = Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
out.mkdir(exist_ok=True)
cfg = json.loads(os.environ["SNAPSHOT_REFS"])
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
target_paths={line.split(b" ",1)[1].split(b": ",1)[0] for line in orig
              if line.startswith(b"FILEMAP-DATA-VERIFIER-DANGLING ") and b"verified_by names SnapshotDecoder," in line}
assert target_paths
removed=[line for line in orig if b"verified_by names SnapshotDecoder," in line or
         (line.startswith(b"FILEMAP-DATA-VERIFIER ") and line.split(b" ",1)[1].split(b": ",1)[0] in target_paths)]
assert good==[line for line in orig if line not in removed] and len(good)>0
assert all(rows[n]["exit"]==2 and not rows[n]["infrastructure"] for n in ("original","candidate","previous-checker","previous-binding"))
assert rows["wrong-digest"]["exit"]!=0 and cfg["source"].encode() in (out/"wrong-digest.stderr").read_bytes()+(out/"wrong-digest.stdout").read_bytes()
switch(cfg["cold"]["candidate"])
run("registered",["ci-unit","UNIT=filemap"])
assert diagnostics["registered"]==good
source=Path(cfg["source"])
source.parent.mkdir(parents=True,exist_ok=True)
source.write_text("public class LocalFilemapOverride {}\n")
git("add","-f",str(source));git("-c","user.name=fixture","-c","user.email=fixture@localhost","commit","-qm","Check an explicit Git removal of the verifier")
git("rm","-q",str(source))
run("staged-deletion",["filemap-conform"])
assert any(b"verified_by names SnapshotDecoder," in s for s in diagnostics["staged-deletion"])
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
