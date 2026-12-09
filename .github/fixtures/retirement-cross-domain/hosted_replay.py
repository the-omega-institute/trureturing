"""Run the scoped public entries on an Actions checkout of the retirement commit."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import zipfile

from routes import BLUEPRINT, GOLD, LOCK, ROOTS, SCRIBE_TAG
from provenance import attribution, archive_observations
from generated_material import verify as verify_generated

OUT = Path(os.environ["RUNNER_TEMP"]) / "cross-domain-results"
OUT.mkdir(exist_ok=True)
ARCHIVES = Path("build/tools-releases")
STAMP = Path("tools/.release-sha256")
REPORT = Path(".lake/build/stratalint/scoped-lean-report.json")
BINDING = json.loads(os.environ["CROSS_DOMAIN_BINDING"])
CASE = os.environ["CROSS_DOMAIN_CASE"]
MODE = os.environ["CROSS_DOMAIN_MODE"]
REVISION = os.environ["CROSS_DOMAIN_REVISION"]
ROW = dict(BINDING) | {"case": CASE, "mode": MODE, "run": int(os.environ["GITHUB_RUN_ID"]),
                      "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
                      "controller": os.environ["GITHUB_SHA"], "platform": platform.system(),
                      "arch": platform.machine(), "commands": {}}


def save():
    tmp = OUT / "row.tmp"
    tmp.write_text(json.dumps(ROW, indent=2) + "\n")
    tmp.replace(OUT / "row.json")


def sha(file):
    with file.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args]).strip()


def state(file):
    return {"bytes": file.stat().st_size, "sha256": sha(file)} if file.is_file() else None


def run(label, *argv):
    log = OUT / (label + ".log")
    with log.open("wb") as dest:
        exit_code = subprocess.run(argv, stdout=dest, stderr=subprocess.STDOUT, timeout=3600).returncode
    ROW["commands"][label] = {"argv": argv, "exit": exit_code, "log": state(log)}
    save()
    return exit_code


def plan():
    roots = "LEAN_TARGETS=" + " ".join(ROOTS)
    if run("prepare", "make", "lean-report-prepare", roots):
        return
    ROW["prepared"] = {module: state(Path(".lake/build/lib/lean") / (module.replace(".", "/") + ".olean"))
                       for module in ROOTS}
    run("build", "make", "lean", roots)
    run("report", "make", "lean-report-scoped", roots)
    if REPORT.is_file():
        shutil.copyfile(REPORT, OUT / "lean-report.json")
        ROW["report"] = state(OUT / "lean-report.json")


def emit():
    source, md = Path(BLUEPRINT + ".scribe.cs"), Path(BLUEPRINT + ".md")
    baseline = subprocess.check_output(["git", "show", f'HEAD:{md}'])
    assert hashlib.sha256(baseline).hexdigest() == GOLD
    assert source.read_bytes() == subprocess.check_output(["git", "show", f'HEAD:{source}'])
    selection = OUT / "paths.nul"
    selection.write_bytes(os.fsencode(source) + b"\0")
    ROW["fixed_source"] = {str(source): state(source)}
    perturb = b"<!-- fixed emitter replay -->\n" + baseline
    md.write_bytes(perturb)
    try:
        run("emit", "make", "emit", f"PATHS={selection}")
        shutil.copyfile(md, OUT / "blueprint.md")
        ROW["files"] = {str(md): {"actual": state(md), "expected_sha256": GOLD,
                                  "changed": md.read_bytes() != perturb, "equal": md.read_bytes() == baseline}}
        if REPORT.is_file():
            shutil.copyfile(REPORT, OUT / "emit-report.json")
            ROW["report"] = state(OUT / "emit-report.json")
    finally:
        md.write_bytes(baseline)


def fetch():
    digest = SCRIBE_TAG.removeprefix("scribe-resources-")
    asset = json.loads(Path(os.environ["CROSS_DOMAIN_ASSET"]).read_text())
    results = {}
    pack = Path("Generated/scribe-resources") / digest / asset["name"]
    assert not pack.exists()
    for label, value in [("cold", digest), ("warm", digest), ("refusal", "invalid")]:
        run(label, "make", "scribe-release-fetch", f"DIGEST={value}")
        results[label] = {str(pack): state(pack)}
    ROW["zip_after_each_call"] = results


def scribe_release():
    if run("release", "make", "scribe-release"):
        return
    generated = Path("Generated/scribe-release")
    archive = generated / "scribe-resources.zip"
    with zipfile.ZipFile(archive) as pack:
        if pack.testzip() is not None:
            raise ValueError("corrupt Scribe resource package")
        manifest = [{"path": item.filename, "bytes": item.file_size,
                     "sha256": hashlib.sha256(pack.read(item)).hexdigest()}
                    for item in pack.infolist() if not item.is_dir()]
    ROW["package"] = state(archive)
    encoded = json.dumps(manifest, separators=(",", ":")).encode()
    # Store a compact canonical file/digest inventory, not the 50 MB pack.
    import gzip
    (OUT / "package-files.json.gz").write_bytes(gzip.compress(encoded, mtime=0))


def fork_audit():
    from fork_entry import NATIVE, PROFILE, SKILL, documented
    command, _ = documented(Path(SKILL).read_text())
    if command == NATIVE:
        assert Path(PROFILE).is_file()
    elif command[1].startswith("tools/") and run("install", "make", "install-tools"):
        return
    os.environ["SCRIBE_DOTNET"] = str(Path(shutil.which("dotnet")).resolve())
    for label, module in (("audit", ROOTS[0]), ("missing", "D5.NonexistentRetirementAuditFixture")):
        run(label, *command, "--repository", str(Path.cwd()),
            "--base", BINDING["base"], "--module", module)
        if label == "audit" and REPORT.is_file():
            shutil.copyfile(REPORT, OUT / "fork-report.json")


def keys():
    path = OUT / "keys.actions"
    path.touch()
    env = os.environ.copy()
    env["GITHUB_OUTPUT"] = str(path)
    command = Path(os.environ["CROSS_DOMAIN_KEYS"])
    log = OUT / "keys.log"
    with log.open("wb") as dest:
        proc = subprocess.run(["bash", "-eo", "pipefail", command], env=env, stdout=dest, stderr=subprocess.STDOUT, timeout=600)
    ROW["commands"]["keys"] = {"argv": ["bash", "-eo", "pipefail", command.name], "exit": proc.returncode, "log": state(log)}
    ROW["keys"] = sorted(set(re.findall(r"^(\w+)(?:=|<<)", path.read_text(), re.M)))
    # Forward the production outputs to the unchanged actions/cache restore action.
    with Path(env.get("CROSS_DOMAIN_ACTION_OUTPUT", os.environ["GITHUB_OUTPUT"])).open("ab") as dest:
        dest.write(path.read_bytes())

    if proc.returncode:
        return
    matches = re.findall(r"^project_key=(.+)$", path.read_text(), re.M)
    assert len(matches) == 1
    ROW["project_key"] = matches[0]
    if run("build", "make", "lean", "LEAN_TARGETS=" + " ".join(ROOTS)):
        return
    ROW["cache_objects"] = {module: state(Path(".lake/build/lib/lean") / (module.replace(".", "/") + ".olean"))
                            for module in ROOTS}
    assert all(record and record["bytes"] for record in ROW["cache_objects"].values())
    save()


def main():
    assert os.environ["GITHUB_ACTIONS"] == "true"
    if CASE == "scribe-fork":
        # The published fork entry inspects the Git worktree registration.
        linked = Path(os.environ["RUNNER_TEMP"]) / "fork-contribution"
        git("worktree", "add", "--detach", str(linked), REVISION)
        os.chdir(linked)
        os.environ["GITHUB_WORKSPACE"] = str(linked)
        os.environ["MISE_TRUSTED_CONFIG_PATHS"] = str(linked)
        git_dir = Path(git("rev-parse", "--absolute-git-dir").decode())
        common = Path(git("rev-parse", "--path-format=absolute", "--git-common-dir").decode())
        assert git_dir.parent == common / "worktrees"
        ROW["linked_worktree"] = str(linked)
    assert git("rev-parse", "HEAD").decode() == REVISION
    ROW["revision"] = REVISION
    ROW["checkout_tree"] = git("rev-parse", "HEAD^{tree}").decode()
    if MODE in ("current", "restored"):
        assert ROW["checkout_tree"] == BINDING["tree"]
    assert git("rev-parse", "origin/dev").decode() == BINDING["base"]
    assert not git("status", "--porcelain", "--untracked-files=all")
    required_absences = (STAMP, ARCHIVES, "tools", ".lake")
    assert not any(Path(p).exists() for p in required_absences)
    assert MODE == "historical" or not Path(LOCK).exists()
    assert not any((Path(os.environ[var]) / "installs").exists() for var in ("MISE_DATA_DIR", "MISE_CACHE_DIR"))
    ROW["initial_clean"] = True
    events_file = OUT / "aggregate-events.jsonl"
    events_file.touch()
    watch = subprocess.Popen(["node", Path(__file__).with_name("watch.cjs"), Path.cwd(), events_file],
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    try:
        assert watch.stdout.readline() == b"ready\n"
        if CASE in ("lean-scoped", "scribe-emit", "scribe-fork", "cache-keys"):
            status = run("toolchain", "mise", "-C", "Meta/analysis-toolchain", "exec",
                         "http:trureturing-lean-toolchain", "http:elan-init", "--",
                         "/usr/bin/env", "-C", str(Path.cwd()), "trureturing-lean-toolchain", "lean-toolchain",
                         "--github-path", os.environ["GITHUB_PATH"])
            if status:
                return
            for binary_path in Path(os.environ["GITHUB_PATH"]).read_text().splitlines():
                os.environ["PATH"] = binary_path + os.pathsep + os.environ["PATH"]
        {"lean-scoped": plan, "scribe-emit": emit, "scribe-fetch": fetch, "cache-keys": keys,
         "scribe-release": scribe_release, "scribe-fork": fork_audit}[CASE]()
    finally:
        watch.stdin.close()
        assert watch.wait(timeout=10) == 0
        events = [json.loads(line) for line in events_file.read_text().splitlines()]
        archives = {p.name: sha(p) for p in ARCHIVES.glob("*.tar.gz")}
        ROW["aggregate"] = {"stamp": STAMP.exists(), "lock": Path(LOCK).exists(), "archives": archives}
        ROW["provenance"] = attribution(Path("tools"), archive_observations(events, archives))
        try:
            verify_generated(ROW["provenance"])
        except (AssertionError, ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
            ROW["provenance"]["verification_errors"].append({"generated": str(error)})
        save()


if __name__ == "__main__":
    main()
