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
cfg = json.loads(os.environ["DEPOSIT_WRITER_REFS"])
logical = Path(cfg["source"])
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


for name, rev in cfg["cold"].items():
    switch(rev)
    assert git("rev-parse", "HEAD^") == cfg["full"][name]
    retired()
    log = measure(name)
    if name in ("missing-source", "wrong-digest"):
        reason = b"missing package member" if name == "missing-source" else b"SHA-256 differs from the published package member"
        assert rows[name]["exit"] != 0 and reason in log and str(logical).encode() in log, log[-1800:]
    else:
        assert rows[name]["exit"] == 2 and b"INFRASTRUCTURE_FAILURE" not in log
        registered = name + "-registered"
        measure(registered, ("ci-unit", "UNIT=filemap"))
        assert rows[name] == rows[registered] and findings[name] == findings[registered]
    retired()

original = findings["original"]
candidate = findings["candidate"]
assert original == findings["previous-checker"] == findings["previous-deposit"] == findings["unbound"]
actor_lines = [line for line in original if line.startswith(b"FILEMAP-ACTOR-DANGLING Golden/Frozen/state/") and b"consumed_by names DagLedgerAlignWriter," in line]
assert len(actor_lines) == 3 and candidate == [line for line in original if line not in actor_lines]
assert any(line.startswith(b"FILEMAP-PATTERN-EMPTY tools/StrataLint.Cli/Commands/Ledger/**/*.cs:") for line in candidate)
if cfg["lane"] == "fixed":
    assert len(original) == 505 and len(candidate) == 502
switch(cfg["cold"]["candidate"])
mise_env = os.environ | {"MISE_OVERRIDE_CONFIG_FILENAMES":"mise.toml", "MISE_CEILING_PATHS":str(Path("Meta").resolve()), "MISE_ACTIVATE_AGGRESSIVE":"1"}
profile = Path(cfg["profile"]).parent
installed = Path(subprocess.check_output(["mise", "-q", "-C", profile, "where",
    "http:trureturing-lean-deposit@" + cfg["version"]], text=True, env=mise_env).strip())
member = installed / "sources" / logical
assert installed.is_absolute() and member.is_file() and not member.is_symlink()
data = member.read_bytes()
mode = stat.S_IMODE(member.stat().st_mode)
assert mode == 0o644 and hashlib.sha256(data).hexdigest() == cfg["digest"]
for control in ("changed-content", "changed-mode"):
    try:
        if control == "changed-content":
            member.write_bytes(data + b"\n")
        else:
            member.chmod(0o755)
        log = measure(control)
        reason = b"SHA-256 differs from the published package member" if control == "changed-content" else b"expected a regular package file with its published mode"
        assert rows[control]["exit"] != 0 and reason in log and str(logical).encode() in log, log[-1800:]
        assert findings[control] != candidate
    finally:
        member.write_bytes(data)
        member.chmod(mode)
measure("restored-member")
assert findings["restored-member"] == candidate and rows["restored-member"]["exit"] == 2
logical.parent.mkdir(parents=True, exist_ok=True)
logical.write_bytes(data)
git("add", "-f", "--", logical)
git("-c", "user.name=fixture", "-c", "user.email=fixture@localhost", "commit", "-qm", "Track the selected writer for an actual index-removal control")
git("rm", "-q", "--", logical)
assert git("diff", "--cached", "--name-status") == "D\t" + str(logical)
measure("staged-deletion")
assert all(line in findings["staged-deletion"] for line in actor_lines)
git("reset", "--hard", cfg["cold"]["candidate"])
retired()

for name in ("original", "candidate"):
    switch(cfg["full"][name])
    pin = json.loads(Path("Meta/tools-release.json").read_bytes())
    measure(name + "-historical")
    assert Path("tools/.release-sha256").read_text().strip() == pin["sha256"]
    assert any(hashlib.file_digest(p.open("rb"), "sha256").hexdigest() == pin["sha256"]
               for p in Path("build/tools-releases").glob("*.tar.gz"))
    for path in (Path("tools"), Path("build/tools-releases")):
        path.rename(out.parent / (name + "-historical-" + path.name))
assert findings["original-historical"] == findings["candidate-historical"]
assert rows["original-historical"]["exit"] == rows["candidate-historical"]["exit"]
(out / "comparison.json").write_text(json.dumps({"resolved":[v.decode() for v in actor_lines]}, indent=2) + "\n")
