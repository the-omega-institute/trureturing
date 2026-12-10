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
out = Path(os.environ["RUNNER_TEMP"]) / "wrapper-evidence"
out.mkdir()
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(root), MISE_CEILING_PATHS=str(root.parent),
                        MISE_ACTIVATE_AGGRESSIVE="1", SCRIBE_DOTNET=shutil.which("dotnet"))
commands = {"direct":["make", "filemap-conform"], "registered":["make", "ci-unit", "UNIT=filemap"]}
states = {}
wrapper = config["wrapper"]

def git(*args):
    return subprocess.check_output(["git", *args])

def remove_rule(pattern):
    before = registry.read_bytes()
    line, = [line for line in before.splitlines(keepends=True) if f'pattern = "{pattern}"'.encode() in line]
    parsed, = [r for r in tomllib.loads(before.decode())["files"] if r["pattern"] == pattern]
    expected = {wrapper: (["automation"], ["make-gate"]), "LICENSE": (["reader"], ["repository-policy"]),
                "tools/lean-inspector/scoped.py": (["Lean"], ["lean-inspector"])}[pattern]
    assert (parsed["consumed_by"], parsed["verified_by"]) == expected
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
        results[name] = dict(exit=run.returncode,findings=findings)
        if phase=="previous-checker" and mode=="retired" and config.get("shared_delivery"):
            errors=[line.decode() for line in (run.stdout+b"\n"+run.stderr).splitlines() if line.startswith(b"INFRASTRUCTURE_FAILURE ")]
            assert run.returncode==2 and not findings and len(errors)==1 and errors[0] in (
                "INFRASTRUCTURE_FAILURE filemap-conform: Meta/report-prepare-workspace/mise.toml: expected the issued report preparation workspace",
                "INFRASTRUCTURE_FAILURE filemap-conform: Meta/lean-build-workspace/mise.toml: expected the issued public Lean build workspace",
            ), (name, errors, findings)
            results[name]["infrastructure_failure"] = errors[0]
        else:
            assert (run.returncode == 2 and findings) or (run.returncode == 0 and not findings)
    assert results["direct"] == results["registered"]
    assert not git("status","--porcelain")
    if mode == "retired":
        assert not Path("tools").exists() and not Path("Meta/tools-release.json").exists()
        assert not list(Path("build/tools-releases").glob("*.tar.gz"))
    states[phase] = dict(tree=git("rev-parse","HEAD^{tree}").decode().strip(),results=results)
    return set(results["direct"]["findings"])

def reset(ref):
    git("checkout","-q","--detach",ref)

def previous_checker():
    profile = Path(config["checker_profile"])
    assert profile.read_bytes() == config["selected_profile"].encode()
    profile.write_text(config["previous_profile"])
    git("add", "--", str(profile))
    git("-c", "user.name=Qualification", "-c", "user.email=qualification@invalid",
        "commit", "-qm", "Restore only the preceding released FILEMAP checker")

def verify_checker(edition):
    profile = Path(config["checker_profile"])
    path = subprocess.check_output(["mise", "-C", profile.parent, "which", "trureturing-ci-check",
                                    "--tool", "http:trureturing-ci-check"], env=env, text=True).strip()
    arch = {"Darwin": "macos-aarch64", "Linux": "linux-aarch64"}[platform.system()]
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest() == config[edition]["files"][arch]["binary_sha256"]

def measure_routes():
    routes = {}
    for name, extra in (("normal", {}), ("protected", {"STRATALINT_REPORT_FACT_SELECTION": "current"}),
                        ("explicit-driver", {"STRATALINT_REPORT_FACT_SELECTION": "current", "STRATALINT_SCOPED_REPORT_DRIVER": "selected"})):
        result = subprocess.run(["make", "-n", "lean-report-scoped", "LEAN_TARGETS=" + config["targets"]],
                                env=env | extra, text=True, capture_output=True, check=True)
        (out / (name + "-plan.stdout")).write_text(result.stdout)
        (out / (name + "-plan.stderr")).write_text(result.stderr)
        old = any(line.lstrip().startswith(wrapper + " --targets ") for line in result.stdout.splitlines())
        new = 'workspace="$(MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/scoped-report-workspace' in result.stdout
        if mode == "retired":
            assert new and not old, (name, result.stdout)
        elif name == "explicit-driver":
            assert old and not new, result.stdout
        routes[name] = {"historical_wrapper": old, "registered_runtime": new}
    return routes

git("update-ref","refs/remotes/origin/dev",config["base"])
routes = measure_routes()
if mode == "candidate":
    assert git("rev-parse","HEAD").decode().strip() == config["base"]
    # Search the real checkout before installation introduces the historical files.
    uses = git("grep","-I","-l","-F",wrapper,"HEAD","--").decode().splitlines()
    (out/"host-references.txt").write_text("\n".join(uses)+"\n")
    assert {"HEAD:Makefile", "HEAD:Meta/FILEMAP.toml"} <= set(uses)
    subprocess.run(["make","install-tools"],env=env,check=True)
    pin = json.loads(Path("Meta/tools-release.json").read_bytes())
    assert pin == config["pin"]
    archive = Path("build/tools-releases") / (pin["sha256"]+".tar.gz")
    with archive.open("rb") as stream:
        assert hashlib.file_digest(stream,"sha256").hexdigest() == pin["sha256"]
    with tarfile.open(archive) as pkg:
        member, = [entry for entry in pkg if entry.name.removeprefix("./") == wrapper]
        assert member.isfile() and pkg.extractfile(member).read() == Path(wrapper).read_bytes()
    assert hashlib.sha256(Path(wrapper).read_bytes()).hexdigest() == config["wrapper_sha256"]
    baseline = measure("historical")
    assert not baseline
    remove_rule(wrapper)
    mismatch = measure("withdrawn-declaration")
    assert mismatch == set(config["historical_rejections"]), mismatch
    if "previous_profile" in config:
        verify_checker("checker")
        previous_checker()
        assert measure("previous-checker") == mismatch
        verify_checker("prior_checker")
    reset(config["base"])
    assert measure("restored") == baseline
else:
    assert mode == "retired" and git("rev-parse","HEAD").decode().strip() == config["selected"]
    selected = measure("selected")
    assert all(wrapper not in line for line in selected)
    if "previous_profile" in config:
        verify_checker("checker")
        previous_checker()
        failed = measure("previous-checker")
        verify_checker("prior_checker")
        if config.get("shared_delivery"):
            assert not failed and states["previous-checker"]["results"]["direct"]["infrastructure_failure"]
        else:
            assert failed == selected | set(config["retired_rejections"])
        assert not selected.intersection(config["retired_rejections"])
        reset(config["selected"])
        remove_rule("tools/lean-inspector/scoped.py")
        unregistered = measure("inspector-registration-missing")
        assert all(line in unregistered - selected for line in config["retired_rejections"]
                   if line.startswith("FILEMAP-DATA-VERIFIER-DANGLING "))
    reset(config["retired"])
    previous = measure("rollback")
    empty = f"FILEMAP-PATTERN-EMPTY {wrapper}: non-run-local FILEMAP pattern matches no tracked repository path"
    expected = selected if "previous_profile" in config else selected - set(config["retired_rejections"])
    if "previous_profile" not in config:
        assert set(config["retired_rejections"]) <= selected
    assert previous == expected | {empty}
    reset(config["selected"])
    remove_rule("LICENSE")
    negative = measure("host-license-control")
    extra = negative-selected
    assert selected <= negative and extra and all("LICENSE" in line and wrapper not in line for line in extra)
    reset(config["selected"])
    assert measure("restored") == selected
(out/"verified.json").write_text(json.dumps(dict(config=config,mode=mode,states=states,
    routes=routes,system=platform.system(),machine=platform.machine(),controller=os.environ["GITHUB_SHA"]),indent=2)+"\n")
