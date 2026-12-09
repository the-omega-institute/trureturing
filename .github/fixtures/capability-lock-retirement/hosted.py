"""Exercise the installed capability proof and compare both production FILEMAP commands."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tarfile
import tomllib
from verify_final import CASES, extract

cfg = json.loads(Path(__file__).with_name("selection.json").read_bytes())
root = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "capability-evidence"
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


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prove(phase, choice, success):
    cmd = ["make", "compile-proof", "PROOF="+choice]
    proc = subprocess.run(cmd, env=env, capture_output=True, timeout=600)
    for stream in ("stdout","stderr"):
        (out/(phase+"-"+choice+"."+stream)).write_bytes(getattr(proc,stream))
    marker=[json.loads(line.removeprefix(b"EXPECTED_DIAGNOSTIC ")) for line in proc.stdout.splitlines()
            if line.startswith(b"EXPECTED_DIAGNOSTIC ")]
    coordinates = [list(x) for x in extract(proc.stdout,choice)]
    if success:
        assert proc.returncode==0 and marker==[dict(proof=choice,diagnostic=CASES[choice][0],status="matched",raw_exit=1)]
        assert coordinates==cfg["coordinates"][choice]
    else:
        assert proc.returncode==2 and not marker and not coordinates
    return dict(argv=cmd,exit=proc.returncode,coordinates=coordinates,marker=marker)


git("update-ref","refs/remotes/origin/dev",cfg["base"])
path=Path(cfg["path"])
pattern=cfg["pattern"]
if mode=="candidate":
    assert git("rev-parse","HEAD").decode().strip()==cfg["base"]
    subprocess.run(["make","install-tools"],env=env,check=True)
    pin=json.loads(Path("Meta/tools-release.json").read_bytes())
    archive=Path("build/tools-releases")/(pin["sha256"]+".tar.gz")
    assert pin==cfg["pin"] and sha(archive)==pin["sha256"] and sha(path)==cfg["historical"]
    with tarfile.open(archive) as package:
        assert package.extractfile(path.as_posix()).read()==path.read_bytes()
    baseline=measure("historical")
    assert not baseline
    remove([pattern])
    rejection=measure("withdrawn-declaration")
    assert len(rejection)==2 and all(str(path) in line for line in rejection)
    assert {line.split(" ",1)[0] for line in rejection}=={"FILEMAP-PATH-POLICY","FILEMAP-UNCLASSIFIED"}
    checkout(cfg["base"])
    assert measure("restored")==baseline
else:
    assert mode=="retired" and git("rev-parse","HEAD").decode().strip()==cfg["selected"]
    selected=measure("selected")
    checkout(cfg["retired"])
    previous=measure("rollback")
    empty=f"FILEMAP-PATTERN-EMPTY {pattern}: non-run-local FILEMAP pattern matches no tracked repository path"
    assert previous-selected=={empty} and not selected-previous
    checkout(cfg["selected"])
    remove(["LICENSE"])
    control=measure("license-control")
    assert selected<control and all("LICENSE" in line for line in control-selected)
    checkout(cfg["selected"])
    assert measure("restored")==selected

proofs={}
profile="Meta/admission-compile-proof"
assert sha(Path(profile,"mise.toml"))==cfg["profile"]
tool="http:trureturing-admission"
subprocess.run(["mise","--quiet","-C",profile,"install",tool],env=env,check=True)
installation=Path(subprocess.check_output(["mise","--quiet","-C",profile,"where",tool],env=env,text=True).strip())
issued=installation/"compile-proof"
source=issued/cfg["generated_from"]
assert sha(source)==cfg["issued"] and not (issued/path).exists()
for choice in CASES:
    proofs["selected-"+choice]=prove("selected",choice,True)
if mode=="retired":
    parked=source.with_name(source.name+".retirement-control")
    assert not parked.exists()
    source.rename(parked)
    try:
        for choice in CASES:
            proofs["missing-lock-"+choice]=prove("missing-lock",choice,False)
            raw=(out/("missing-lock-"+choice+".stderr")).read_bytes()
            assert b"No such file" in raw or b"not found" in raw.lower(),raw
    finally:
        parked.rename(source)
    for choice in CASES:
        proofs["restored-"+choice]=prove("restored",choice,True)
    assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
assert not git("status","--porcelain")
(out/"verified.json").write_text(json.dumps(dict(config=cfg,states=states,proofs=proofs,mode=mode,
    system=platform.system(),machine=platform.machine(),controller=os.environ["GITHUB_SHA"]),indent=2)+"\n")
