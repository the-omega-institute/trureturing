"""Run a research deposit on its real path with a clean consumer and private origin."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess

host = Path.cwd()
scratch = Path(os.environ["RUNNER_TEMP"])
fixture = Path(os.environ["LAND_FIXTURE"])
out = scratch / "guard-deposit-result"
out.mkdir()

def run(*args, **options):
    return subprocess.check_output([str(item) for item in args], **options)

def git(*args):
    return run("git", *args).decode().strip()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def store(name, data):
    (out / name).write_text(json.dumps(data, indent=2) + "\n")

def check_retirement():
    archive_files = sorted(str(item) for item in Path("build/tools-releases").rglob("*")
                           if item.is_file() and item.name != "install.lock")
    observed = dict(pin=Path("Meta/tools-release.json").exists(),
                    old_project=Path("tools/StrataLint.Cli/StrataLint.Cli.csproj").exists(),
                    old_archive_files=archive_files)
    assert observed == {"pin": False, "old_project": False, "old_archive_files": []}, observed
    return observed

binding = json.loads((fixture / "guard-binding.json").read_bytes())
assert git("rev-parse", "HEAD") == os.environ["AMEND_HOST"] == binding["host"]
assert not Path("tools").exists() and not Path("build/tools-releases").exists()
assert json.loads(Path("Meta/tools-release.json").read_bytes())["source_sha"] == binding["old"]
git("config", "user.name", "Research qualification")
git("config", "user.email", "research-qualification@localhost")
bare = scratch / "private-origin.git"
run("git", "clone", "--bare", "--shared", host, bare)
git("remote", "set-url", "origin", str(bare))
run("git", "-C", bare, "update-ref", "refs/heads/dev", binding["host"])
assert Path(git("remote", "get-url", "--push", "origin")).resolve() == bare.resolve()
branch = "research-verified-deposit"
git("switch", "-c", branch)
git("rm", "--", "Meta/tools-release.json")
config = Path("Meta/research-worktree/mise.toml")
for path, name in [(config, "current.toml"), (Path("Makefile"), "selected.Makefile"),
                   (Path("Meta/research-deposit-ledger/mise.toml"), "writer.toml"),
                   (Path("Meta/research-header-check/mise.toml"), "header.toml"),
                   (Path("Meta/research-renderer-corpus/mise.toml"), "profile.toml")]:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((fixture / name).read_bytes())
    git("add", "--", path)

checkout = scratch / "research-caller"
run("git", "init", "-q", checkout)
run("git", "-C", checkout, "fetch", "--quiet", "--filter=blob:none", "--no-tags", "--depth=1",
    "https://github.com/the-omega-institute/trureturing-tools.git", binding["source"])
assert run("git", "-C", checkout, "rev-parse", "FETCH_HEAD").decode().strip() == binding["source"]
entry = Path("tools/scripts/agent/openproblem/op-land.sh")
entry.parent.mkdir(parents=True)
for name in ("op-land.sh", "op-require-base.sh"):
    file = entry.with_name(name)
    file.write_bytes(run("git", "-C", checkout, "show", "FETCH_HEAD:" + str(file)))
    file.chmod(0o755)
    assert digest(file) == binding["callers"][name]

stem = "D5/S3/Analytic/Chebyshev/PositivityThreshold"
state = Path("Golden/Frozen/state/" + stem + ".lean.json")
source = Path("Blueprint/" + stem + ".scribe.cs")
mirror = Path("Blueprint/" + stem + ".md")
git("rm", "--", state)
git("commit", "-qm", "Select the independently fetched research callers and production components")
before = git("rev-parse", "HEAD")
paths = out / "scope.paths"
paths.write_bytes(str(source).encode() + b"\0")
trailer = out / "trailer.txt"
trailer.write_text("Research-Input: Chebyshev positivity threshold\n")
env = os.environ | {"PATHS": str(paths), "BASE": binding["host"], "VSLANG": "1033", "DOTNET_CLI_UI_LANGUAGE": "en-US"}
for var in ("OP_BASE_GIT", "OP_BASE_MISE", "TRURETURING_REG_MANIFEST", "TRURETURING_INTERFACE_INVENTORY", "TRURETURING_REG_CONFIG_DIR"):
    env.pop(var, None)
args = ["bash", str(entry), str(host), stem, branch, "Reproduce the historical Chebyshev deposit", str(trailer)]
check_retirement()
config.write_bytes((fixture / "previous.toml").read_bytes())
rollback = subprocess.run(args, env=env, capture_output=True)
(out / "rollback.stdout").write_bytes(rollback.stdout)
(out / "rollback.stderr").write_bytes(rollback.stderr)
assert rollback.returncode == 7 and b"BASE_CHECK_PROVIDER_FAILED" in rollback.stderr and b"LAND_ABORT_FOREIGN_CLONE" in rollback.stdout
assert git("rev-parse", "HEAD") == before and not state.exists()
config.write_bytes((fixture / "current.toml").read_bytes())
old, new = b"The question treated here is for which s", b"The question addressed here is for which s"
assert source.read_bytes().count(old) == mirror.read_bytes().count(old) == 1
source.write_bytes(source.read_bytes().replace(old, new))
expected_mirror = mirror.read_bytes().replace(old, new)
child = subprocess.Popen(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
stdout, stderr = child.communicate()
(out / "deposit.stdout").write_bytes(stdout)
(out / "deposit.stderr").write_bytes(stderr)
for name in ("report", "align", "emit1", "emit2", "scribe", "push"):
    log = Path("/tmp") / f"op-land-{name}-{child.pid}.log"
    if log.is_file():
        (out / (name + ".log")).write_bytes(log.read_bytes())
text = stdout.decode()
stages = {k: int(v) for k, v in re.findall(r"^([A-Z_0-9]+_EXIT)=(\d+)", text, flags=re.M)}
after = git("rev-parse", "HEAD")
observed = dict(stages=stages, exit=child.returncode, before=before, after=after)
store("observed.json", observed)
assert child.returncode == 0 and stages == binding["expected"]["stages"], observed
assert "BASE_CHECK_OK" in text and git("rev-parse", "HEAD^") == before
assert run("git", "-C", bare, "rev-parse", "refs/heads/" + branch).decode().strip() == after
assert set(git("diff", "--name-only", before, after).splitlines()) == {str(state), str(source), str(mirror)}
assert digest(state) == binding["expected"]["state"] and digest(mirror) == binding["expected"]["mirror"] and mirror.read_bytes() == expected_mirror
assert json.loads(state.read_bytes())["statement_id"] and git("log", "-1", "--format=%B").endswith(trailer.read_text().strip())
assert re.search(r"Total:\s*2\b", text) and "ACCEPTED_STATE=" + str(state) in text
binary = Path(run("mise", "--quiet", "-C", config.parent, "which", "chrono-worktree").decode().strip())
assert digest(binary) == binding["binary"]
store("verified.json", observed | dict(rollback=rollback.returncode, state=digest(state), mirror=digest(mirror),
                                       released_binary=digest(binary), retirement=check_retirement(), binding=binding))
