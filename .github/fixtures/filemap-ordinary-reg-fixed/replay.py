"""Replay the genuine FILEMAP commands against the selected and rolled-back packages."""
from pathlib import Path
import hashlib
import json
import os
import stat
import subprocess
import tomllib

out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
out.mkdir(exist_ok=True)
cfg = json.loads(os.environ["REG_INSPECTOR_REFS"])
rows = {}
findings = {}


def git(*args):
    return subprocess.check_output(["git", *map(str, args)], text=True).strip()


def switch(sha):
    git("switch", "--quiet", "--detach", sha)
    assert git("rev-parse", "HEAD") == sha and not git("status", "--porcelain")


def measure(name, command=("filemap-conform",)):
    p = subprocess.run(["make", *command], capture_output=True)
    for ext, data in [("out", p.stdout), ("err", p.stderr)]:
        (out / f"{name}.{ext}").write_bytes(data)
    log = p.stdout + b"\n" + p.stderr
    lines = [s for s in log.splitlines() if s.startswith(b"FILEMAP-")]
    findings[name] = lines
    rows[name] = dict(revision=git("rev-parse", "HEAD"), exit=p.returncode, count=len(lines),
                      sha256=hashlib.sha256(b"\n".join(lines)).hexdigest())
    (out / "results.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(name, rows[name], flush=True)
    return log


def retired():
    assert not Path("Meta/tools-release.json").exists()
    assert not Path("tools").exists()
    assert not list(Path("build/tools-releases").glob("*.tar.gz"))


patterns=("Reg/Catalogs/**/*.lean", "Reg/D5/**/*.lean", "Reg/Support/**/*.lean")
def reg_findings(label):
    return [line for line in findings[label] if line.startswith(b"FILEMAP-DATA-VERIFIER-DANGLING Reg/") and b"verified_by names lean-inspector," in line]

for name, rev in cfg["cold"].items():
    switch(rev)
    retired()
    measure(name)
    measure(name+"-registered",("ci-unit","UNIT=filemap"))
    assert findings[name]==findings[name+"-registered"] and rows[name]["exit"]==rows[name+"-registered"]["exit"]==2
    retired()
baseline=findings["original"];new=findings["candidate"];missing=reg_findings("original")
assert len(missing)==3 and {line.split()[1].decode().rstrip(":") for line in missing}==set(patterns)
assert new==[r for r in baseline if r not in missing] and findings["previous-checker"]==baseline
assert reg_findings("without-inspector")==missing
assert not reg_findings("earlier-ordinary-workspace")
for name in ("candidate","earlier-ordinary-workspace"):
    switch(cfg["cold"][name])
    os.environ["STRATALINT_SCOPED_REPORT_DRIVER"] = ""
    try:
        for key, args in [(name+"-configured", ("filemap-conform",)), (name+"-configured-registered", ("ci-unit","UNIT=filemap"))]:
            measure(key,args)
            assert reg_findings(key) == (missing if name=="candidate" else [])
    finally:
        del os.environ["STRATALINT_SCOPED_REPORT_DRIVER"]
switch(cfg["cold"]["candidate"])
root=Path(subprocess.check_output(["mise","where","http:trureturing-lean-report"],text=True).strip())
ws=Path(subprocess.check_output(["mise","-q","-C","Meta/scoped-report-workspace","where","http:trureturing-compiled-judge-runtime"],text=True).strip())
for label, package, file in [("launcher",root,"tools/lean-inspector/trureturing-lean-report"),("supervisor",ws,"tools/scripts/report/report-supervisor.sh")]:
    member=package/file;data=member.read_bytes();mode=stat.S_IMODE(member.stat().st_mode);assert mode==0o755
    for which in ("content","mode"):
        try:
            if which=="content":member.write_bytes(data+b"\n")
            else:member.chmod(0o644)
            log=measure(label+"-"+which)
            workspace_rejection = label=="supervisor" and b"trureturing-compiled-judge-runtime: registered workspace inputs differ from the released source" in log
            reason = b"SHA-256 differs" if which=="content" else b"published mode"
            assert workspace_rejection or reason in log and file.encode() in log, log[-1200:]
        finally: member.write_bytes(data); member.chmod(mode)
    measure(label+"-restored");assert findings[label+"-restored"]==new
source=Path("tools/lean-inspector/scoped.py");source.parent.mkdir(parents=True,exist_ok=True)
source.write_bytes(b"# local program\n");git("add","-f","--",source)
git("-c","user.name=fixture","-c","user.email=fixture@localhost","commit","-qm","Register a local scoped Inspector")
git("rm","-q","--",source);measure("staged-removal");assert reg_findings("staged-removal")==missing
git("reset","--hard",cfg["cold"]["candidate"])
for name in ("original", "candidate"):
    switch(cfg["full"][name])
    pin = json.loads(Path("Meta/tools-release.json").read_bytes())
    measure(name + "-historical")
    measure(name + "-historical-registered", ("ci-unit","UNIT=filemap"))
    assert findings[name+"-historical"]==findings[name+"-historical-registered"]
    assert Path("tools/.release-sha256").read_text().strip() == pin["sha256"]
    assert any(hashlib.file_digest(p.open("rb"), "sha256").hexdigest() == pin["sha256"]
               for p in Path("build/tools-releases").glob("*.tar.gz"))
    for path in (Path("tools"), Path("build/tools-releases")):
        path.rename(out.parent / (name + "-historical-" + path.name))
assert findings["original-historical"] == findings["candidate-historical"]
assert rows["original-historical"]["exit"] == rows["candidate-historical"]["exit"]
(out / "comparison.json").write_text(json.dumps({"resolved":[v.decode() for v in missing]}, indent=2) + "\n")
