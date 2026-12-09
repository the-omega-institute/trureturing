"""Run the documented tool-source capacity survey and the two Make registrations on native ARM."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import tarfile

here = Path(__file__).resolve().parent
config = json.loads((here / "selection.json").read_bytes())
root = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "headroom-registration-evidence"
out.mkdir()
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(root), MISE_CEILING_PATHS=str(root.parent),
                        MISE_ACTIVATE_AGGRESSIVE="1", SCRIBE_DOTNET=shutil.which("dotnet"))
mode = os.environ["SUBJECT"]
registry = Path("Meta/FILEMAP.toml")
profile = Path(config["profile"])
pattern = config["pattern"]
tool = "http:trureturing-tool-headroom"
binary = "trureturing-tool-headroom"
states = {}
readers = {}

def git(*args):
    return subprocess.check_output(["git", *args])

def reset(ref):
    git("checkout", "-q", "--detach", ref)

def measure(state):
    assert not git("status", "--porcelain")
    values = {}
    for entry, argv in {"direct": ["make", "filemap-conform"], "registered": ["make", "ci-unit", "UNIT=filemap"]}.items():
        run = subprocess.run(argv, env=env, capture_output=True, timeout=2400)
        for name in ("stdout", "stderr"):
            (out / f"{state}-{entry}.{name}").write_bytes(getattr(run, name))
        lines = sorted(x.decode() for x in (run.stdout+b"\n"+run.stderr).splitlines() if x.startswith(b"FILEMAP-"))
        assert len(lines) == len(set(lines)) and run.returncode == (2 if lines else 0)
        values[entry] = dict(exit=run.returncode, findings=lines)
    assert values["direct"] == values["registered"] and not git("status", "--porcelain")
    if mode == "retired":
        assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
        assert not list(Path("build/tools-releases").glob("*.tar.gz"))
    states[state] = dict(tree=git("rev-parse", "HEAD^{tree}").decode().strip(), results=values)
    return set(values["direct"]["findings"])

from headroom_caller import command, COMMAND, SPEC

def exercise(state, historical=False, rollback=False):
    declared = json.loads(Path("Meta/headroom-input.json").read_bytes())
    assert declared == config["projection" if mode == "retired" else "base_projection"]
    assert hashlib.sha256(Path(declared["path"]).read_bytes()).hexdigest() == declared["sha256"]
    guide = command(Path(SPEC).read_text())
    assert guide == COMMAND
    actual_profile = profile.read_bytes()
    selected = "prior" if rollback else "current"
    if historical:
        argv = ["bash", pattern, "HEAD"]
        digest = hashlib.sha256(Path(pattern).read_bytes()).hexdigest()
        assert digest == config["script"]
        source = "bundle-213"
    else:
        assert actual_profile.decode() == config["prior_profile" if rollback else "selected_profile"]
        prefix = ["mise", "--quiet", "-C", str(profile.parent)]
        subprocess.run([*prefix, "install", tool], env=env, check=True)
        exe = Path(subprocess.check_output([*prefix, "which", binary, "--tool", tool],env=env,text=True).strip())
        arch = "macos-aarch64" if platform.system() == "Darwin" else "linux-aarch64"
        digest = hashlib.sha256(exe.read_bytes()).hexdigest()
        assert digest == config["binary"][selected][arch]
        argv=[str(root) if p == "$PWD" else p for p in shlex.split(guide)]
        source = "prior" if rollback else mode
    observed = {}
    for margin in config["margins"]:
        key = str(margin)
        result = subprocess.run(argv if margin == 50 else [*argv,key],env=env,capture_output=True,timeout=120)
        observed[key] = {"exit": result.returncode}
        for stream in ("stdout","stderr"):
            data=getattr(result,stream)
            (out / f"{state}-0-{key}.{stream}").write_bytes(data)
            observed[key][stream] = hashlib.sha256(data).hexdigest()
        assert observed[key] == config["results"][source][key], (state,key,observed[key],config["results"][source][key])
    readers[state] = dict(binary=digest, callers={SPEC:observed})

git("update-ref","refs/remotes/origin/dev",config["base"])
if mode == "candidate":
    assert git("rev-parse", "HEAD").decode().strip() == config["base"]
    subprocess.run(["make", "install-tools"],env=env,check=True)
    pin=json.loads(Path("Meta/tools-release.json").read_bytes())
    assert pin==config["pin"]
    archive=Path("build/tools-releases")/(pin["sha256"]+".tar.gz")
    with archive.open("rb") as raw: assert hashlib.file_digest(raw,"sha256").hexdigest()==pin["sha256"]
    with tarfile.open(archive) as artifact:
        member,=[m for m in artifact if m.isfile() and m.name.removeprefix("./")==pattern]
        assert artifact.extractfile(member).read()==Path(pattern).read_bytes()
    exercise("old-script", historical=True)
    exercise("documented")
    assert not measure("historical")
    before = registry.read_bytes()
    line, = [row for row in before.splitlines(keepends=True) if f'pattern = "{pattern}"'.encode() in row]
    registry.write_bytes(before.replace(line,b""))
    git("add", "--", str(registry))
    git("-c","user.name=Qualification","-c","user.email=qualification@invalid","commit","-qm","Withdraw the installed tool-source capacity survey registration")
    mismatch=measure("withdrawn")
    assert any(f.startswith("FILEMAP-UNCLASSIFIED "+pattern+":") for f in mismatch)
    reset(config["base"])
    assert not measure("restored")
else:
    assert mode=="retired" and git("rev-parse","HEAD").decode().strip()==config["selected"]
    selected = measure("selected")
    exercise("documented")
    reset(config["retired"])
    empty = "FILEMAP-PATTERN-EMPTY "+pattern+": non-run-local FILEMAP pattern matches no tracked repository path"
    assert empty not in selected and measure("rollback")==selected|{empty}
    reset(config["selected"])
    profile.write_text(config["prior_profile"])
    exercise("prior-reader",rollback=True)
    git("restore","--",str(profile))
    exercise("restored-reader")
    assert readers["documented"]==readers["restored-reader"] and readers["documented"]["binary"]!=readers["prior-reader"]["binary"]
    assert measure("restored")==selected
(out/"verified.json").write_text(json.dumps(dict(config=config,states=states,readers=readers,system=platform.system(),
    machine=platform.machine(),mode=mode,controller=os.environ["GITHUB_SHA"]),indent=2)+"\n")
