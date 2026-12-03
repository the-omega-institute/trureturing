#!/usr/bin/env python3
"""Compare the two public deposit targets on the fixed public Linux ARM host."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import tomllib

FIXTURE = Path(__file__).resolve().parent
ROOT = Path.cwd()
REPOSITORY = "the-omega-institute/trureturing"
ORIGIN = f"https://github.com/{REPOSITORY}.git"
EARLY = "4159cba9c76a341c4a49d78e5c809ddb6aa6e291"
HISTORICAL = "93a2173f93162619016b91dfd20aec5d79b1a2e1"
PROTECTED = "f6bfe8bd3a1a66efd17684ffa8f58ab7d137c5c3"
STEM = "D5/S3/Analytic/Chebyshev/PositivityThreshold"
MODULE = STEM + ".lean"
TARGET = STEM.replace("/", ".")
GID = STEM + ".forall_pos_eval_T_iff_one_le"
MIRROR = "Blueprint/" + STEM + ".md"
SCRIBE = "Blueprint/" + STEM + ".scribe.cs"
MEMBER = "Golden/Frozen/state/" + MODULE + ".json"
MISSING = "D5/S3/Analytic/Chebyshev/DepositReplayMissingMirror"
PIN = "Meta/tools-release.json"
PROFILE = "Meta/lean-deposit/mise.toml"
FILEMAP = "Meta/FILEMAP.toml"
SCRIPT = "tools/scripts/workflow/playbook-workflows.sh"
REPORT = ".lake/build/stratalint/delivery-lean-report.json"
SCRIBE_REPORT = ".lake/build/stratalint/scoped-lean-report.json"
PRODUCER_DLL = "tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll"
REPORT_SUFFIXES = ("", ".sha256", ".input.attestation", ".provenance.json", ".materials.zip")
HTTP_TOOL = "http:trureturing-lean-deposit"
PLATFORM = "linux-arm64"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def git(*args):
    return subprocess.check_output(["git", *args])


def digest(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def run_logged(path, argv, env=None):
    argv = list(map(str, argv))
    with path.open("wb") as log:
        result = subprocess.run(argv, env=env, stdout=log, stderr=subprocess.STDOUT)
    print(f"{path.parent.name}/{path.name} exit={result.returncode}", flush=True)
    return result.returncode


def checked(path, *argv, env=None):
    if run_logged(path, argv, env):
        raise RuntimeError(f"{argv[0]} failed, see {path}")


def input_blob(commit, path):
    return git("show", f"{commit}:{path}")


def installer():
    spec = importlib.util.spec_from_file_location("host_tools_installer", ROOT / ".github/scripts/install-tools.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def host_guard():
    host, paired = os.environ["DEPOSIT_HOST"], os.environ["DEPOSIT_PAIRED_HOST"]
    require(re.fullmatch(r"[0-9a-f]{40}", host) and
            (not paired or re.fullmatch(r"[0-9a-f]{40}", paired)), "full Git commit IDs required")
    require(platform.system() == "Linux" and platform.machine() == "aarch64", "Linux ARM64 required")
    require(os.environ.get("GITHUB_ACTIONS") == "true" and
            os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch" and
            os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
            os.environ.get("GITHUB_REF") == "refs/heads/" + os.environ["DEPOSIT_CONTROLLER_BRANCH"],
            "dispatch this replay from its dedicated branch")
    require(ROOT == Path(os.environ["GITHUB_WORKSPACE"]).resolve() / "host" and
            (ROOT / ".git").is_dir() and not (ROOT / ".git").is_symlink() and
            git("rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip() == str(ROOT / ".git"),
            "a standalone Actions host checkout is required")
    require(git("rev-parse", "HEAD").decode().strip() == host and
            not git("for-each-ref", "refs/heads") and (ROOT / ".git/HEAD").read_text().strip() == host,
            "the host must be detached at the fixed commit")
    require(paired or host == EARLY, "the early comparison has a single fixed host")
    return host, paired


def setup(area, host, paired):
    require(not git("status", "--porcelain", "--untracked-files=normal"), "host checkout must start clean")
    area.mkdir()
    checked(area / "historical-fetch.log", "git", "fetch", "--no-tags", "--depth=2", ORIGIN, HISTORICAL)
    require(git("rev-parse", HISTORICAL + "^").decode().strip() == PROTECTED, "unexpected historical parent")
    require(not git("ls-tree", PROTECTED, "--", MEMBER), "historical pre-deposit base already contains the member")
    require(git("ls-tree", PROTECTED, "--", MODULE), "historical base does not track the fixture module")
    content = json.loads((FIXTURE / "content-parity.json").read_bytes())
    require(set(content) == {MODULE, MIRROR, SCRIBE, MEMBER}, "unexpected fixture inventory")
    for path, expected in content.items():
        fixed, historical = Path(path).read_bytes(), input_blob(HISTORICAL, path)
        require(fixed == historical and hashlib.sha256(fixed).hexdigest() == expected["fixed_sha256"]
                == expected["historical_sha256"] and expected["same_bytes"], f"fixture mismatch: {path}")

    checked(area / "host-patch-check.log", "git", "apply", "--unidiff-zero", "--check", FIXTURE / "host.patch")
    read = installer()
    original = Path(PIN).read_bytes()
    old_pin = read.parse_pin(original)
    candidate = original
    if paired:
        checked(area / "paired-host-fetch.log", "git", "fetch", "--no-tags", "--depth=1", ORIGIN, paired)
        candidate = input_blob(paired, PIN)
        new_pin = read.parse_pin(candidate)
        require(re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+-pr\.159\.[1-9][0-9]*\.g[0-9a-f]{12}", new_pin["version"])
                and "source_sha" in new_pin and new_pin["sha256"] != old_pin["sha256"],
                "expected the distinct #159 public release pin")
        require(new_pin.get("previous_pin") == git("rev-parse", f"{host}:{PIN}").decode().strip(),
                "the fixed host must carry the actual pairing predecessor")
        read.verify_adopted_source(new_pin, inherited=True)
        require(read.contains(old_pin["source_sha"], new_pin["source_sha"]), "paired tools are missing the predecessor source")
    else:
        require(original == (FIXTURE / "early-tools-release.json").read_bytes(), "early tools lock changed")
    (area / "original-tools-release.json").write_bytes(original)
    (area / "candidate-tools-release.json").write_bytes(candidate)
    (area / "cache-targets.txt").write_text(TARGET + "\n")
    save(area / "inputs.json", dict(host=host, protected_base=PROTECTED, historical_freeze=HISTORICAL,
                                  paired_host=paired or None, original_tools=old_pin,
                                  candidate_tools=read.parse_pin(candidate), fixture=content))
    checked(area / "install-original.log", "make", "install-tools")


def install_native(area):
    prefix = ["mise", "-C", str(Path(PROFILE).parent), "exec", HTTP_TOOL, "--"]
    env = dict(os.environ, MISE_ACTIVATE_AGGRESSIVE="1")
    installed = Path(subprocess.check_output([*prefix, "/usr/bin/which", "trureturing-lean-deposit"],
                                             env=env, text=True).strip())
    profile = tomllib.loads(Path(PROFILE).read_text())["tools"][HTTP_TOOL]
    checksum = "sha256:" + digest(installed)
    expected = profile["platforms"][PLATFORM]
    require(checksum == expected["checksum"], "installed Linux ARM binary checksum mismatch")
    previous = json.loads((FIXTURE / "binary-parity.json").read_bytes())
    require(any(row["name"] == expected["url"].rsplit("/", 1)[1] and row["binary_sha256"] == checksum
                for row in previous), "Linux ARM binary does not match the previously compared release asset")
    save(area / "native-binary.json", dict(asset=expected["url"], sha256=checksum, path=str(installed)))


def compare_paired_host(host, paired):
    if not paired:
        return
    make = Path("Makefile").read_bytes().splitlines()
    first = next(i for i, line in enumerate(make) if line.startswith(b"deposit deposit-uncovered:"))
    require(b"\n".join(make[first:first + 4]) in input_blob(paired, "Makefile"),
            "paired host Make entry differs from the reviewed command")
    registered = [line for line in Path(FILEMAP).read_bytes().splitlines() if PROFILE.encode() in line]
    require(len(registered) == 1 and registered[0] in input_blob(paired, FILEMAP).splitlines(),
            "paired host FILEMAP entry differs from the reviewed registration")
    require(input_blob(paired, PROFILE) == Path(PROFILE).read_bytes(),
            "paired host deposit profile differs from the reviewed pin")
    for path in ("global.json", "lean-toolchain", "lake-manifest.json", "lakefile.toml",
                 "Meta/scribe-emit/mise.toml", "Meta/analysis-toolchain/mise.toml",
                 "Meta/elan-cache-key/mise.toml", "Meta/ci-cache-paths.json"):
        require(input_blob(paired, path) == Path(path).read_bytes(), f"paired host changed invariant input {path}")
    require(not git("diff", "--name-only", host, paired, "--", ".config/mise"),
            "paired host changed the report or other global mise profiles")


def installed_inputs(area):
    pin = json.loads(Path(PIN).read_bytes())
    archive = Path("build/tools-releases") / (pin["sha256"] + ".tar.gz")
    require(digest(archive) == pin["sha256"] and Path("tools/.release-sha256").read_text().strip() == pin["sha256"],
            "installed tools do not match the locked public archive")
    paths = [PIN, SCRIPT, "global.json", "lean-toolchain", "lake-manifest.json", "lakefile.toml",
             "Meta/scribe-emit/mise.toml", "Meta/analysis-toolchain/mise.toml", "Meta/elan-cache-key/mise.toml",
             "Meta/ci-cache-paths.json", PRODUCER_DLL,
             "tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll"]
    result = dict(pin=pin, sha256={path: digest(path) for path in paths})
    save(area / "installed.json", result)
    return result


def snapshot():
    files = set()
    for args in (("diff", "--name-only", "-z", "HEAD"), ("ls-files", "--others", "--exclude-standard", "-z")):
        files.update(os.fsdecode(path) for path in git(*args).split(b"\0") if path)
    files.update([MEMBER, MODULE, MIRROR, SCRIBE])
    state = {}
    for path in sorted(files):
        file = Path(path)
        if file.is_symlink():
            state[path] = {"target": os.readlink(file), "mtime_ns": file.lstat().st_mtime_ns}
        elif file.is_file():
            info = file.stat()
            state[path] = dict(sha256=digest(file), mode=stat.S_IMODE(info.st_mode),
                               mtime_ns=info.st_mtime_ns, ctime_ns=info.st_ctime_ns, inode=info.st_ino)
        else:
            state[path] = None
    return state


def artifacts(directory, report):
    provenance = json.loads(Path(report + ".provenance.json").read_bytes())
    scope = provenance["inputs"]["scope"]
    require(scope["roots"] == [TARGET] and TARGET in [module["module"] for module in scope["modules"]],
            "fresh report provenance has the wrong scope")
    hashes = {}
    for suffix in REPORT_SUFFIXES:
        path = Path(report + suffix)
        shutil.copyfile(path, directory / path.name)
        hashes[suffix or "report"] = digest(path)
    return dict(scope=scope, sha256=hashes)


def observe(directory, entry, native, env, before, phase, base=PROTECTED, gid=GID, rejection=None):
    directory.mkdir(parents=True)
    save(directory / "before.json", before)
    if phase in ("first", "repeat"):
        for report in (REPORT, SCRIBE_REPORT):
            for suffix in REPORT_SUFFIXES:
                Path(report + suffix).unlink(missing_ok=True)
    arguments = ["make", entry, "BASE=" + base, "GID=" + gid]
    code = run_logged(directory / "make.log", arguments, dict(env, DEPOSIT_CAPTURE=str(directory)))
    after = snapshot()
    save(directory / "after.json", after)
    log = (directory / "make.log").read_text(errors="replace")
    event_path = directory / "children.jsonl"
    events = [json.loads(line) for line in event_path.read_text().splitlines()] if event_path.exists() else []
    save(directory / "exit.json", dict(make=code, argv=arguments))
    native_events = [row for row in events if row["operation"] == "native-entry"]
    require(len(native_events) == int(native), f"{directory}: wrong entry point")
    if native:
        require(native_events[0]["argv"][-4:] == ["trureturing-lean-deposit", entry, base, gid],
                f"{directory}: wrong native arguments")
    children = [row for row in events if row["operation"] != "native-entry"]
    if rejection:
        child_status, diagnostic = rejection
        require(code == 2 and diagnostic in log and f"Error {child_status}" in log
                and (not native or native_events[0]["exit"] == child_status),
                f"{directory}: rejected with the wrong status or diagnostic")
        require(not children and before == after, f"{directory}: rejection reached producers or changed content")
        return dict(make=code, entry_exit=child_status, diagnostic=diagnostic)

    require(code == 0 and f"PLAYBOOK_DEPOSIT_FROZEN gid={GID}" in log and
            (not native or native_events[0]["exit"] == 0), f"{directory}: deposit failed")
    wanted = ["lean-report-prepare", "lean-report-scoped", "deposit-header-check",
              "lean-report-prepare", "lean-report-scoped", "scribe-render",
              "scribe-emit-selected", "emit", "ledger-frozen"]
    statuses = [0] * len(wanted)
    if phase == "first":
        wanted += ["ledger-align", "ledger-frozen"]
        statuses[-1:] = [1, 0, 0]
        require("LEDGER_ALIGN selectors_considered=1 changed=0 added=1 unchanged=0 conflicts=0" in log,
                f"{directory}: ledger did not report a new freeze")
        require(before.keys() == after.keys() and before[MEMBER] is None and after[MEMBER] is not None and
                all(before[path] == after[path] for path in before if path != MEMBER),
                f"{directory}: first deposit changed paths besides the member or failed to add it")
    else:
        require(log.count("PLAYBOOK_SKIP command=deposit detail=module-already-frozen") == 2 and before == after,
                f"{directory}: repeat changed content or missed the skip")
    require([(row["operation"], row["exit"]) for row in children] == list(zip(wanted, statuses)),
            f"{directory}: unexpected child sequence or status")
    absolute_report = str(ROOT / REPORT)
    cli_args = {"deposit-header-check": ["--target", MODULE, "--protected-base", PROTECTED],
                "ledger-frozen": ["--target", MODULE],
                "ledger-align": ["--add", MODULE, "--candidate-lean-report", REPORT]}
    for row in children:
        operation = row["operation"]
        if operation in cli_args:
            require(row["cli_args"] == cli_args[operation] and row["report"] == absolute_report,
                    f"{directory}: wrong report or CLI arguments for {operation}")
    scope = "LEAN_TARGETS=" + TARGET
    prepare = ["lean-report-prepare", scope]
    scoped = ["lean-report-scoped", scope]
    render, selected, emitter = children[5:8]
    require(children[0]["argv"] == children[3]["argv"] == prepare and
            children[1]["argv"] == [*scoped, "LEAN_REPORT=" + absolute_report] and
            children[4]["argv"] == scoped and
            bytes.fromhex(emitter["paths_hex"]) == MODULE.encode() + b"\0" and
            render["argv"][1:] == ["emit", "--paths-from", emitter["argv"][1].removeprefix("PATHS="), "--scoped"] and
            render["report_sha256"] == digest(SCRIBE_REPORT) and
            render["assembly_sha256"] == selected["assembly_sha256"],
            f"{directory}: wrong Make scope or Scribe manifest")
    shutil.copyfile(MEMBER, directory / "state.json")
    return dict(make=code, state_sha256=digest(MEMBER), report=artifacts(directory, REPORT),
                scribe_report=artifacts(directory, SCRIBE_REPORT),
                scribe_assembly_sha256=selected["assembly_sha256"])


def entry_cases(directory, entry, native, env, historical):
    directory.mkdir()
    member = Path(MEMBER)
    require(member.read_bytes() == historical, "fixture member must be pristine")
    member.unlink()
    try:
        first = observe(directory / "first", entry, native, env, snapshot(), "first")
        actual, original = json.loads(member.read_bytes()), json.loads(historical)
        identity = ("declaration_name_key", "kind")
        require(actual["statement_id"] == original["statement_id"] and
                [tuple(row[key] for key in identity) for row in actual["declarations"]] ==
                [tuple(row[key] for key in identity) for row in original["declarations"]],
                "new member differs from historical statement identity or declaration inventory")
        first["same_bytes_as_historical"] = member.read_bytes() == historical
        repeat = observe(directory / "repeat", entry, native, env, snapshot(), "repeat")
        rejected = {}
        for name, overrides, rejection in (
            ("invalid-gid", {"gid": "D5/DepositReplayAbsent.bad"}, (2, "GID does not resolve to a Lean module")),
            ("invalid-base", {"base": "deposit-replay-absent-ref"}, (2, "base does not resolve to a commit")),
            ("atom-id", {}, (2, "usage:")),
        ):
            case_env = dict(env, ATOM_ID="") if name == "atom-id" else env
            rejected[name] = observe(directory / name, entry, native, case_env, snapshot(), name,
                                      rejection=rejection, **overrides)
        source = Path(MISSING + ".lean")
        with source.open("xb") as fresh:
            fresh.write(Path(MODULE).read_bytes())
        try:
            require(not Path("Blueprint/" + MISSING + ".md").exists() and
                    not git("ls-tree", PROTECTED, "--", source), "missing-mirror fixture is already registered")
            rejected["missing-mirror"] = observe(directory / "missing-mirror", entry, native, env, snapshot(),
                                                "missing-mirror", gid=MISSING + ".result",
                                                rejection=(1, "missing Blueprint mirror"))
        finally:
            source.unlink()
        return dict(first=first, repeat=repeat, rejected=rejected)
    finally:
        member.write_bytes(historical)


def exercise(area, host, paired):
    original = (area / "original-tools-release.json").read_bytes()
    candidate = (area / "candidate-tools-release.json").read_bytes()
    historical = input_blob(HISTORICAL, MEMBER)
    original_make = Path("Makefile").read_bytes()
    require(Path(PIN).read_bytes() == original, "tools pin changed during setup")
    for name in ("STRATALINT_SCOPED_REPORT_DRIVER", "STRATALINT_REPORT_FACT_SELECTION", "ATOM_ID", "MAKEFLAGS"):
        require(name not in os.environ, f"unexpected override {name}")
    real_tools = {name: shutil.which(name) for name in ("make", "mise", "dotnet")}
    require(all(real_tools.values()), "make, mise and dotnet are required")
    shim = area / "bin"
    shim.mkdir()
    env = dict(os.environ, PATH=str(shim) + os.pathsep + os.environ["PATH"],
               STRATALINT_LEAN_PRODUCER_DLL=str(ROOT / PRODUCER_DLL))
    for name, real in real_tools.items():
        launcher = shim / name
        shutil.copyfile(FIXTURE / "observe.py", launcher)
        launcher.chmod(0o755)
        env["DEPOSIT_REAL_" + name.upper()] = real

    results = {}
    refs = git("show-ref", "--head")
    allowed = {"Makefile", FILEMAP, PROFILE, PIN}
    for variant in ("old", "candidate", "rollback"):
        directory = area / variant
        directory.mkdir()
        if variant == "candidate":
            checked(directory / "apply.log", "git", "apply", "--unidiff-zero", FIXTURE / "host.patch")
            require(Path(PROFILE).read_bytes() == (FIXTURE / "mise.toml").read_bytes(), "profile mismatch")
            compare_paired_host(host, paired)
            install_native(directory)
            if original != candidate:
                Path(PIN).write_bytes(candidate)
                checked(directory / "install.log", "make", "install-tools")
        if variant == "rollback":
            Path("Makefile").write_bytes(original_make)
        if variant != "rollback":
            for project in ("StrataLint.Lean", "StrataLint.Cli"):
                checked(directory / f"{project}.log", "make", "-C", "tools", "dotnet",
                        f"DOTNET_PROJECT=tools/{project}/{project}.csproj")
        installed = installed_inputs(directory)
        require(Path(PIN).read_bytes() == (original if variant == "old" else candidate),
                f"{variant}: wrong lock")
        changed = set(os.fsdecode(path) for path in
                      (git("diff", "--name-only", "-z", "HEAD") +
                       git("ls-files", "--others", "--exclude-standard", "-z")).split(b"\0") if path)
        require(changed <= allowed, f"{variant}: unexpected host delta {changed - allowed}")
        cases = {entry: entry_cases(directory / entry, entry, variant == "candidate", env, historical)
                 for entry in ("deposit", "deposit-uncovered")}
        require(installed == installed_inputs(directory), f"{variant}: inputs changed during the replay")
        require(refs == git("show-ref", "--head"), f"{variant}: Git refs changed")
        results[variant] = dict(inputs=installed, entries=cases)
        save(directory / "receipt.json", results[variant])

    require(results["candidate"]["inputs"] == results["rollback"]["inputs"], "rollback changed tools inputs")
    reference = results["old"]["entries"]["deposit"]
    for variant in results.values():
        for entry in variant["entries"].values():
            require(entry["rejected"] == reference["rejected"], "rejected outcomes differ")
            for phase in ("first", "repeat"):
                measured = entry[phase]
                baseline = reference[phase]
                require(measured["state_sha256"] == baseline["state_sha256"] and
                        measured["scribe_assembly_sha256"] == baseline["scribe_assembly_sha256"],
                        "deposit output or Scribe assembly differs")
                for artifact in ("report", "scribe_report"):
                    require(measured[artifact]["scope"] == baseline[artifact]["scope"] and
                            measured[artifact]["sha256"]["report"] == baseline[artifact]["sha256"]["report"],
                            f"{artifact} scope or content differs")
    for entry in ("deposit", "deposit-uncovered"):
        for phase in ("first", "repeat"):
            for artifact in ("report", "scribe_report"):
                require(results["candidate"]["entries"][entry][phase][artifact] ==
                        results["rollback"]["entries"][entry][phase][artifact],
                        f"candidate and rollback {artifact} bundles differ")
    save(area / "comparison.json", dict(status="DEPOSIT_COMPARISON_OK", variants=results))
    print("DEPOSIT_COMPARISON_OK", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", choices=("setup", "exercise"))
    args = parser.parse_args()
    host, paired = host_guard()
    area = Path(os.environ["RUNNER_TEMP"]).resolve() / "deposit-comparison"
    if args.step == "setup":
        setup(area, host, paired)
    else:
        exercise(area, host, paired)


if __name__ == "__main__":
    main()
