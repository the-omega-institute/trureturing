"""Measure the Reg inputs actually read by the scoped report on both host revisions."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess

out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
out.mkdir(exist_ok=True)
route = os.environ["REG_ROUTE"]
ref = os.environ["REG_REVISION"]
base = Path.cwd()
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip() == ref
assert not subprocess.check_output(["git","status","--porcelain"])
assert not Path("tools").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
prefix = "D5.S0.Certificates.SelfInterestConventionDeviationGain"
catalog = "Reg.Catalogs." + prefix + ".RootCatalog"
modules = [catalog, "Reg." + prefix, "Reg.Support.IffRegistrations"]
report = out / "scoped-lean-report.json"
row = dict(route=route, revision=ref, platform=platform.system(), roots=[catalog], runs=[])
def record():
    (out/"measurement.json").write_text(json.dumps(row, indent=2)+"\n")
def run(name, *args):
    log = out / (name + ".log")
    with log.open("wb") as dest:
        p = subprocess.run(["make",*args],stdout=dest,stderr=subprocess.STDOUT,
                           env=os.environ|{"LEAN_REPORT":str(report),"STRATALINT_CACHE_WRITES":"false"})
    row["runs"].append(dict(name=name,exit=p.returncode,command=["make",*args]))
    record()
    if p.returncode:
        print(log.read_text(errors="replace")[-2500:],flush=True)
        raise SystemExit(p.returncode)
record()
if route == "historical":
    run("install","install-tools")
    expected = json.loads(Path("Meta/tools-release.json").read_bytes())["sha256"]
    assert Path("tools/.release-sha256").read_text().strip() == expected
else:
    assert route == "retired" and not Path("Meta/tools-release.json").exists()
for entry in ("lean-report-prepare","lean-report-scoped"):
    run(entry, entry, "LEAN_TARGETS="+catalog)
if route == "retired":
    assert not Path("tools/.release-sha256").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
received = json.loads(report.read_bytes())["modules"]
mapping = {mod["module"]:mod for mod in received}
row["report_sha256"]=hashlib.sha256(report.read_bytes()).hexdigest()
row["module_count"]=len(received)
row["sources"]={}
record()
for name in modules:
    mod = mapping[name]
    path = Path(*name.split(".")).with_suffix(".lean")
    sha = hashlib.sha256(path.read_bytes()).hexdigest()
    assert mod["source_path"] == str(path) and mod["source_sha256"].removeprefix("sha256:") == sha
    row["sources"][name] = dict(source=str(path), sha256=sha, declarations=len(mod["declarations"]),
                                errors=mod["information_registration_errors"])
record()
