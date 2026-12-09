"""Exercise the historical receipt and the clean checkout through both host Make targets."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tarfile
import tomllib

config = json.loads((Path(__file__).with_name("selection.json")).read_bytes())
registry = Path("Meta/FILEMAP.toml")
root = Path.cwd()
mode = os.environ["SUBJECT"]
out = Path(os.environ["RUNNER_TEMP"]) / "license-evidence"
out.mkdir()
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(root), MISE_CEILING_PATHS=str(root.parent),
                        MISE_ACTIVATE_AGGRESSIVE="1", SCRIBE_DOTNET=shutil.which("dotnet"))
commands = {"direct":["make", "filemap-conform"], "registered":["make", "ci-unit", "UNIT=filemap"]}
states = {}

def git(*args):
    return subprocess.check_output(["git", *args])

def remove_rule(pattern):
    before = registry.read_bytes()
    line, = [line for line in before.splitlines(keepends=True) if f'pattern = "{pattern}"'.encode() in line]
    parsed, = [r for r in tomllib.loads(before.decode())["files"] if r["pattern"] == pattern]
    assert parsed["consumed_by"] == ["reader"] and parsed["verified_by"] == ["repository-policy"]
    registry.write_bytes(before.replace(line,b""))
    git("add", "--", str(registry))
    git("-c", "user.name=Qualification", "-c", "user.email=qualification@invalid", "commit", "-qm", "Exercise a single FILEMAP registration")

def measure(phase):
    assert not git("status","--porcelain")
    results = {}
    for name, command in commands.items():
        run = subprocess.run(command,env=env,capture_output=True,timeout=2400)
        for stream in ("stdout","stderr"):
            (out / f"{phase}-{name}.{stream}").write_bytes(getattr(run,stream))
        findings = sorted(line.decode() for line in (run.stdout+b"\n"+run.stderr).splitlines() if line.startswith(b"FILEMAP-"))
        assert len(findings) == len(set(findings))
        assert (run.returncode == 2 and findings) or (run.returncode == 0 and not findings)
        results[name] = dict(exit=run.returncode,findings=findings)
    assert results["direct"] == results["registered"]
    assert not git("status","--porcelain")
    if mode == "retired":
        assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
        assert not list(Path("build/tools-releases").glob("*.tar.gz"))
    states[phase] = dict(tree=git("rev-parse","HEAD^{tree}").decode().strip(),results=results)
    return set(results["direct"]["findings"])

def reset(ref):
    git("checkout","-q","--detach",ref)

git("update-ref","refs/remotes/origin/dev",config["base"])
if mode == "candidate":
    assert git("rev-parse","HEAD").decode().strip() == config["base"]
    # Search the real checkout before installation introduces the historical files.
    uses = git("grep","-I","-l","-F","tools/LICENSE","HEAD","--").decode().splitlines()
    (out/"host-references.txt").write_text("\n".join(uses)+"\n")
    assert "HEAD:Meta/FILEMAP.toml" in uses
    subprocess.run(["make","install-tools"],env=env,check=True)
    pin = json.loads(Path("Meta/tools-release.json").read_bytes())
    assert pin == config["pin"]
    archive = Path("build/tools-releases") / (pin["sha256"]+".tar.gz")
    with archive.open("rb") as stream:
        assert hashlib.file_digest(stream,"sha256").hexdigest() == pin["sha256"]
    with tarfile.open(archive) as pkg:
        member, = [entry for entry in pkg if entry.name.removeprefix("./") == "tools/LICENSE"]
        assert member.isfile() and pkg.extractfile(member).read() == Path("tools/LICENSE").read_bytes()
    assert hashlib.sha256(Path("tools/LICENSE").read_bytes()).hexdigest() == config["license_sha256"]
    baseline = measure("historical")
    assert not baseline
    remove_rule("tools/LICENSE")
    mismatch = measure("withdrawn-declaration")
    assert mismatch and all("tools/LICENSE" in line for line in mismatch), mismatch
    reset(config["base"])
    assert measure("restored") == baseline
else:
    assert mode == "retired" and git("rev-parse","HEAD").decode().strip() == config["selected"]
    selected = measure("selected")
    assert all("tools/LICENSE" not in line for line in selected)
    reset(config["retired"])
    previous = measure("rollback")
    empty = "FILEMAP-PATTERN-EMPTY tools/LICENSE: non-run-local FILEMAP pattern matches no tracked repository path"
    assert previous == selected | {empty}
    reset(config["selected"])
    remove_rule("LICENSE")
    negative = measure("host-license-control")
    extra = negative-selected
    assert selected <= negative and extra and all("LICENSE" in line and "tools/LICENSE" not in line for line in extra)
    reset(config["selected"])
    assert measure("restored") == selected
(out/"verified.json").write_text(json.dumps(dict(config=config,mode=mode,states=states,
    system=platform.system(),machine=platform.machine(),controller=os.environ["GITHUB_SHA"]),indent=2)+"\n")
