"""Run the documented check.py against real compiler inputs in one linked worktree."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tomllib

FIXTURE = Path(__file__).absolute().parent
OUT = Path(os.environ["RUNNER_TEMP"]) / "fork-audit-results"
ENTRY = "tools/scripts/lean-fork-contribute/scripts/check.py"
SKILL = "skills/lean-fork-contribute/SKILL.md"
OUTER = "skills/lean-fork-contribute/scripts/check.py"
AGGREGATE = Path("Meta/tools-release.json")
AUDIT = Path("Meta/fork-audit/mise.toml")
SCOPE = Path(".config/mise/conf.d/fork-scope.toml")
ARENA = "D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena"
LEAN = Path("D5/S3/ForkAudit/Fixture.lean")
MIRROR = Path("Reg") / LEAN
SUPPORT = Path("Reg/Support/ForkAuditTemplate.lean")
BLUEPRINT = Path("Blueprint/D5/S3/ForkAudit/Fixture.scribe.cs")
REPORT = Path(".lake/build/stratalint/scoped-lean-report.json")
REVISIONS = {key: os.environ[f"HOST_{key.upper()}"] for key in ("head", "historical", "outer")}
PLATFORMS = {("Linux", "aarch64"): ("linux-arm64", "so"), ("Darwin", "arm64"): ("macos-arm64", "dylib")}
REG_OK = "FORK_AUDIT theorem=ForkAudit.result result=declared_validated"
REG_BAD = "FORK_AUDIT theorem=ForkAudit.result result=unfinished"
ROWS = {}


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def run(*cmd):
    subprocess.run(cmd, check=True)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def status():
    return git("status", "--porcelain", "--untracked-files=all").splitlines()


def checkout(key):
    git("switch", "--quiet", "--detach", REVISIONS[key])
    assert git("rev-parse", "HEAD") == REVISIONS[key]
    assert not status()


def pins():
    paths = git("ls-files", "Meta/*/mise.toml", ".config/mise/conf.d/*.toml", str(AGGREGATE))
    return {path: sha(Path(path)) for path in paths.splitlines() if path != str(AUDIT)}


def logged_environment():
    """Record real process execution and leave the original binaries in control."""
    wrappers = OUT / "bin"
    wrappers.mkdir()
    for tool in ("dotnet", "mise"):
        actual = str(Path(shutil.which(tool)).resolve())
        wrapper = wrappers / tool
        wrapper.write_text("#!/usr/bin/env bash\nprintf '%s\\t' \"$PWD\" \"$@\" >> \"$FORK_TRACE\"\n"
                           "printf '\\n' >> \"$FORK_TRACE\"\n"
                           f"exec {shlex.quote(actual)} \"$@\"\n")
        wrapper.chmod(0o755)
    # check.py resolves the wrapper to the absolute SDK host path. The wrapper
    # executes the genuine SDK for every invocation.
    os.environ["PATH"] = str(wrappers) + os.pathsep + os.environ["PATH"]


def install(key):
    run("make", "install-tools")
    pin = json.loads(AGGREGATE.read_bytes())
    assert Path("tools/.release-sha256").read_text().strip() == pin["sha256"]
    archive = Path("build/tools-releases") / f'{pin["sha256"]}.tar.gz'
    assert sha(archive) == pin["sha256"]
    assert sha(Path(ENTRY)) == os.environ[f"{key.upper()}_ENTRY_SHA"]
    return pin


def execute(label, base, module, *, code, diagnostic, installed, check_path=ENTRY, dirty=False):
    before = status()
    assert bool(before) == dirty, (label, before)
    trace = OUT / f"{label}.trace"
    trace.touch()
    log = OUT / f"{label}.log"
    REPORT.unlink(missing_ok=True)
    REPORT.with_suffix(".json.materials.zip").unlink(missing_ok=True)
    args = [sys.executable, check_path, "--repository", str(Path.cwd()), "--base", base, "--module", module]
    with log.open("wb") as stream:
        completed = subprocess.run(args, stdout=stream, stderr=subprocess.STDOUT,
                                   env=os.environ | {"FORK_TRACE": str(trace)})
    output = log.read_text(errors="replace")
    received = trace.read_text(errors="replace")
    assert completed.returncode == code, (label, completed.returncode, output[-8000:])
    assert diagnostic in output, (label, output[-8000:])
    assert ("FORK_CHECK_OK" in output) == (code == 0)
    if diagnostic != "missing/deleted Lean input":
        assert REPORT.is_file(), (label, output[-8000:])
        assert ("lib/StrataLint.Scribe.dll\tfork-audit\t" in received) == installed, (label, received[-5000:])
        assert ("-p:ForkScopedHostSource=" in received) != installed, (label, received[-5000:])
        assert ("trureturing-fork-scope\t" in received) == SCOPE.is_file()
    observed = [line for line in output.splitlines() if line.startswith(("FORK_", "content-check:", "markdown:"))]
    stable = [line for line in observed if not line.startswith(("FORK_CHECK_OK", "FORK_CHECK_FAILED"))]
    ROWS[label] = dict(head=git("rev-parse", "HEAD"), base=base, args=args[1:], status=before,
                       native_scope=SCOPE.is_file(),
                       exit=code, diagnostic=diagnostic, installed=installed,
                       report=sha(REPORT) if REPORT.is_file() else None, observations=stable,
                       audit_pin=sha(AUDIT) if AUDIT.is_file() else None)
    (OUT / "results.json").write_text(json.dumps(ROWS, indent=2) + "\n")
    print(label, code, flush=True)


def stage_fixture():
    original = (FIXTURE / "Fixture.lean").read_text()
    assert original.count("\ntheorem result") == 1
    baseline = re.sub(r"^theorem result[^\n]*\n", "", original, count=1, flags=re.M)
    for target, contents in {
        LEAN: baseline,
        BLUEPRINT: (FIXTURE / "ForkAuditFixture.scribe.cs").read_text(),
        SUPPORT: (FIXTURE / "ForkAuditTemplate.lean").read_text(),
    }.items():
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(contents)
    git("add", LEAN, BLUEPRINT, SUPPORT)
    git("commit", "--quiet", "-m", "Seed the compiler-backed fork audit fixture")
    return git("rev-parse", "HEAD"), original


def setup_package():
    family, extension = PLATFORMS[platform.system(), platform.machine()]
    spec = tomllib.loads(AUDIT.read_text())["tools"]["http:trureturing-scribe-fork-audit"]
    asset = spec["platforms"][family]
    release = json.loads((FIXTURE / "publication.json").read_bytes())
    assert release["files"][asset["url"].rsplit("/", 1)[1]] == asset["checksum"].removeprefix("sha256:")
    run("mise", "-C", AUDIT.parent, "install", "http:trureturing-scribe-fork-audit")
    found = Path(subprocess.check_output(
        ["mise", "-C", AUDIT.parent, "which", "trureturing-scribe-fork-audit"],
        text=True).strip())
    native = sha(found.parent.parent / "lib" / f"libtrureturing_fork_audit_policy.{extension}")
    job = release["jobs"]["linux-aarch64" if family == "linux-arm64" else "macos-aarch64"]
    assert native == job["native_sha256"], (native, job)
    return {"package": asset, "native": native, "publication": release["source"]}


def outer_probe():
    checkout("outer")
    assert not AGGREGATE.exists() and not Path("tools/.release-sha256").exists()
    doc = Path(SKILL).read_text()
    entry_block, = [block for block in re.findall(r"```sh\n(.*?)\n```", doc, flags=re.S)
                    if f"python3 {OUTER} " in block]
    assert "make install-tools" not in entry_block
    assert '--repository "$PWD" --base "$CONTRIBUTION_BASE"' in entry_block
    run("make", "-n", "lean-report-prepare", f"LEAN_TARGETS={ARENA}")
    run("make", "-n", "lean-report-scoped", f"LEAN_TARGETS={ARENA}")
    execute("outer-without-aggregate", REVISIONS["outer"], ARENA, code=0,
            diagnostic="FORK_CHECK_OK", installed=True, check_path=OUTER)
    assert not Path("tools/.release-sha256").exists()
    assert not list(Path("build/tools-releases").glob("*.tar.gz"))


def main():
    OUT.mkdir()
    repo = Path.cwd()
    host = Path(os.environ["RUNNER_TEMP"]) / "linked-fork-audit"
    run("git", "worktree", "add", "--detach", host, REVISIONS["outer"])
    if (repo / ".lake").exists():
        shutil.move(repo / ".lake", host / ".lake")
    os.chdir(host)
    os.environ["LAKE_CACHE_DIR"] = str(host / ".lake/ci-artifact-cache")
    assert git("rev-parse", "--absolute-git-dir") != git("rev-parse", "--path-format=absolute", "--git-common-dir")
    git("config", "user.name", "Fork audit fixture")
    git("config", "user.email", "fork-audit-fixture@example.invalid")
    os.environ["MISE_TRUSTED_CONFIG_PATHS"] = os.pathsep.join([str(repo), str(host)])
    checkout("outer")
    package = setup_package()
    logged_environment()

    # Give setup_package a real trace target for every subsequent make/install.
    os.environ["FORK_TRACE"] = str(OUT / "setup.trace")
    try:
        outer_probe()
        outer = {"exit": 0}
    except (AssertionError, OSError, subprocess.CalledProcessError) as failure:
        outer = {"exit": 1, "failure": str(failure)}
        log = OUT / "outer-without-aggregate.log"
        if not log.exists():
            log.write_text(str(failure) + "\n")
        print("outer retirement control failed:", failure, flush=True)
    checkout("historical")
    historical = install("historical")
    execute("historical-clean", REVISIONS["historical"], ARENA, code=0,
            diagnostic="FORK_CHECK_OK", installed=False)
    checkout("head")
    current = install("head")
    execute("installed-clean", REVISIONS["head"], ARENA, code=0,
            diagnostic="FORK_CHECK_OK", installed=True)
    clean_artifact = ROWS["installed-clean"]["report"]
    if (FIXTURE / "fixed-scope.toml").is_file():
        assert not SCOPE.exists()
        SCOPE.write_bytes((FIXTURE / "fixed-scope.toml").read_bytes())
        try:
            execute("fixed-scope-installed", REVISIONS["head"], ARENA, code=0,
                    diagnostic="FORK_CHECK_OK", installed=True, dirty=True)
            assert ROWS["fixed-scope-installed"]["report"] == clean_artifact
        finally:
            SCOPE.unlink()
    baseline, new = stage_fixture()
    LEAN.write_text(new)
    MIRROR.parent.mkdir(parents=True, exist_ok=True)
    MIRROR.write_bytes((FIXTURE / "registered.lean").read_bytes())
    module = "D5.S3.ForkAudit.Fixture"
    execute("registered-dirty", baseline, module, code=0, diagnostic=REG_OK, installed=True, dirty=True)
    git("add", LEAN, MIRROR, BLUEPRINT.with_suffix("").with_suffix(".md"))
    git("commit", "--quiet", "-m", "Add a genuine registered fork contribution")
    execute("registered-clean", baseline, module, code=0, diagnostic=REG_OK, installed=True)
    before = pins()
    audit = AUDIT.read_bytes()
    AUDIT.unlink()
    execute("audit-pin-removed", baseline, module, code=0, diagnostic=REG_OK, installed=False, dirty=True)
    assert pins() == before
    AUDIT.write_bytes(audit)
    execute("audit-pin-restored", baseline, module, code=0, diagnostic=REG_OK, installed=True)
    assert pins() == before
    for label in ("registered-dirty", "audit-pin-removed", "audit-pin-restored"):
        assert ROWS[label]["report"] == ROWS["registered-clean"]["report"], label
        assert ROWS[label]["observations"] == ROWS["registered-clean"]["observations"], label
    MIRROR.write_bytes((FIXTURE / "unregistered.lean").read_bytes())
    execute("unregistered-dirty", baseline, module, code=1, diagnostic=REG_BAD, installed=True, dirty=True)
    git("add", MIRROR)
    git("commit", "--quiet", "-m", "Remove the typed registration without breaking Lean")
    execute("unregistered-clean", baseline, module, code=1, diagnostic=REG_BAD, installed=True)
    execute("missing-module", baseline, "D5.S3.ForkAudit.MissingFixture", code=1,
            diagnostic="missing/deleted Lean input", installed=False)
    assert ROWS["unregistered-clean"]["report"] == ROWS["unregistered-dirty"]["report"]
    result = dict(platform=platform.system(), machine=platform.machine(), revisions=REVISIONS,
                  package=package, historical=historical, current=current, other_pins=before,
                  rows=ROWS, installed_clean_report=clean_artifact, outer=outer)
    (OUT / "results.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
