"""Verify the public archived CLI and two Make entries on the selected host commit."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import sys

from scope import CALLER, ERROR, MODULE, PLANS, PROFILE, hydrate_interface

here = Path(__file__).resolve().parent
config = json.loads((here / "pair.json").read_bytes())
root = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "paired-cache-scope"
out.mkdir()
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(root), "MISE_CEILING_PATHS": str(root.parent),
                    "MISE_ACTIVATE_AGGRESSIVE": "1", "PYTHONDONTWRITEBYTECODE": "1"}

def git(*args):
    return subprocess.check_output(["git",*args],cwd=root)

def run(label, args):
    proc = subprocess.run(args,cwd=root,env=env,capture_output=True,timeout=2400)
    (out/(label+".stdout")).write_bytes(proc.stdout)
    (out/(label+".stderr")).write_bytes(proc.stderr)
    return proc

def gate(name, expected):
    results = {}
    for key, args in (("direct",["make","filemap-conform"]),("registered",["make","ci-unit","UNIT=filemap"])):
        p = run(name+"-"+key, args)
        rows = sorted(line.decode() for line in (p.stdout + b"\n" + p.stderr).splitlines() if line.startswith(b"FILEMAP-"))
        assert rows == expected and p.returncode == (2 if expected else 0), (name, key, rows, p.stderr[-750:])
        results[key] = rows
    return results

def install(label,pin,member_present,caller_digest):
    p = run(label, ["make","install-tools"])
    assert p.returncode == 0, p.stderr[-1500:]
    assert json.loads(Path("Meta/tools-release.json").read_bytes()) == pin
    assert Path(config["pattern"]).exists() == member_present
    assert hashlib.sha256(Path(CALLER).read_bytes()).hexdigest() == caller_digest
    with (Path("build/tools-releases") / (pin["sha256"] + ".tar.gz")).open("rb") as archive:
        assert hashlib.file_digest(archive, "sha256").hexdigest() == pin["sha256"]

def cli(label, case, expected):
    plan = out/(label+"-plan.json")
    plan.write_text(json.dumps(PLANS[case]))
    selection = out/(label+"-report.json")
    p = run(label, [sys.executable,"-B",CALLER,"unused","--read-plan",plan,"--cache-targets","--report-selection",selection])
    assert p.returncode == expected, (label,p.returncode,p.stderr[-750:])
    report = json.loads(selection.read_bytes()) if selection.is_file() else None
    if expected == 0:
        assert p.stdout.decode().split() == ([MODULE] if case == "program" else []) and report == {"roots":[],"members":[]}
    else:
        assert p.stdout == b"" and report is None
    return dict(status=p.returncode,stdout=p.stdout.decode(),selection=report)

def report_prepare(label, expect_collision):
    command = ["make", "lean-report-prepare", "LEAN_TARGETS=D5.UnknownReportRoot"]
    proc = run(label, command)
    output = proc.stdout + proc.stderr
    collision = b"runtime file collision at " + os.fsencode(root / "tools/scripts/worktree/lean_artifact_inventory.py")
    rejected_root = b"scoped roots must be registered report modules"
    assert proc.returncode == 2 and (collision in output) == expect_collision, (label, output[-1500:])
    assert (rejected_root in output) != expect_collision, (label, output[-1500:])
    return {"exit": proc.returncode, "inventory_collision": expect_collision, "root_rejected": not expect_collision}

base = config["base"]
candidate = git("rev-parse","HEAD").decode().strip()
assert git("rev-parse","HEAD^").decode().strip() == config.get("parent",base)
git("merge-base","--is-ancestor",base,candidate)
git("update-ref","refs/remotes/origin/dev",base)
git("checkout","-q","--detach",base)
install("install-historical",config["old"],True,config["old_caller"])
env = hydrate_interface(root,out,env)
results = {"legacy": cli("legacy","program",0), "legacy-invalid": cli("legacy-invalid","bad-suite",2)}
assert ERROR in (out/"legacy-invalid.stderr").read_bytes()
gates = {"historical": gate("historical",[])}
prepare_results = {}
if config.get("parent",base) != base:
    prepare_results["baseline"] = report_prepare("report-historical",False)
    git("checkout","-q","--detach",config["parent"])
    failed_pin = json.loads(Path("Meta/tools-release.json").read_bytes())
    install("install-original-failure",failed_pin,False,config["new_caller"])
    prepare_results["original"] = report_prepare("report-original-failure",True)
git("checkout","-q","--detach",candidate)
install("install-issued",config["new"],False,config["new_caller"])
if prepare_results:
    prepare_results["repaired"] = report_prepare("report-repaired",False)
results.update(selected=cli("selected","program",0),empty=cli("empty","empty",0),invalid=cli("invalid","bad-suite",2))
assert results["legacy"] == results["selected"] and results["legacy-invalid"] == results["invalid"]
assert ERROR in (out/"invalid.stderr").read_bytes()
gates["selected"] = gate("selected",[])
pin = Path(PROFILE).read_bytes()
Path(PROFILE).write_text(config["previous"])
try:
    results["withdrawn"] = cli("withdrawn","program",2)
    assert b"Usage: trureturing-compiled-judge-runtime" in (out/"withdrawn.stderr").read_bytes()
finally:
    Path(PROFILE).write_bytes(pin)
results["restored"] = cli("restored","program",0)
assert results["restored"] == results["selected"]
registry = "Meta/FILEMAP.toml"
git("checkout",base,"--",registry)
git("-c","user.name=Qualification","-c","user.email=qualification@invalid","commit","-qm","Restore the historical registration only")
empty = "FILEMAP-PATTERN-EMPTY " + config["pattern"] + ": non-run-local FILEMAP pattern matches no tracked repository path"
gates["withdrawn"] = gate("withdrawn",[empty])
git("checkout","-q","--detach",candidate)
gates["restored"] = gate("restored",[])
assert not git("status","--porcelain")
(out/"accepted.json").write_text(json.dumps(dict(base=base,candidate=candidate,old=config["old"],new=config["new"],
    runner=platform.system(),arch=platform.machine(),results=results,gates=gates,report_prepare=prepare_results))+"\n")
