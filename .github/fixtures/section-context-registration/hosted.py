"""Run the two documented section readers and the two Make registrations on native ARM."""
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
out = Path(os.environ["RUNNER_TEMP"]) / "section-registration-evidence"
out.mkdir()
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(root), MISE_CEILING_PATHS=str(root.parent),
                        MISE_ACTIVATE_AGGRESSIVE="1", SCRIBE_DOTNET=shutil.which("dotnet"))
mode = os.environ["SUBJECT"]
registry = Path("Meta/FILEMAP.toml")
profile = Path(config["profile"])
pattern = config["pattern"]
tool = "http:trureturing-research-readouts"
binary = "trureturing-research-readouts"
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

def exercise(state, historical=False, rollback=False):
    if not historical:
        subprocess.run(["mise", "install", tool], env=env, check=True)
        exe = Path(subprocess.check_output(["mise", "--quiet", "exec", tool, "--", "which", binary],env=env,text=True).strip())
        digest = hashlib.sha256(exe.read_bytes()).hexdigest()
        if not rollback:
            key = "macos-aarch64" if platform.system() == "Darwin" else "linux-aarch64"
            assert digest == config["release"]["files"][key]["binary_sha256"]
    else:
        digest = hashlib.sha256(Path(pattern).read_bytes()).hexdigest()
        assert digest == config["script"]
    calls = {}
    for index, caller in enumerate(config["callers"]):
        snippet, = re.findall(r"`([^`\n]*section-context[^\n`]*)`", Path(caller).read_text())
        tokens = shlex.split(snippet)
        assert tokens[:-2] == ["mise", "--quiet", "exec", tool, "--", binary, "section-context"]
        argv = (["bash", pattern] if historical else tokens[:-2])
        cases = {}
        for name, expected in config["results"].items():
            result = subprocess.run([*argv, expected["path"], expected["theorem"]], env=env, capture_output=True)
            obs = {"exit": result.returncode}
            for stream in ("stdout","stderr"):
                data = getattr(result, stream)
                (out / f"{state}-{index}-{name}.{stream}").write_bytes(data)
                obs[stream] = hashlib.sha256(data).hexdigest()
            if rollback:
                assert result.returncode == 2 and not result.stdout and b"section-context" in result.stderr
            else:
                assert all(obs[k] == expected[k] for k in obs), (caller, name, obs, expected)
            cases[name] = obs
        calls[caller] = cases
    readers[state] = dict(binary=digest, callers=calls)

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
    git("-c","user.name=Qualification","-c","user.email=qualification@invalid","commit","-qm","Withdraw the installed theorem reader registration")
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
