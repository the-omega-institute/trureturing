"""Qualify the documented project entries on a disposable host checkout."""

from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import platform
import re
import shlex
import shutil
import subprocess
import tempfile
import tomllib
import xml.etree.ElementTree as ET
import zipfile

PROFILE = "Meta/admission-test-project/mise.toml"
PREVIOUS = "Meta/admission-check-fast/mise.toml"
LOCK = "Meta/tools-release.json"
SPEC = "docs/develop/spec/golden-ledger-repo-spec.md"
INPUTS = (
    PROFILE, PREVIOUS, LOCK, "Makefile", "Meta/FILEMAP.toml",
    "CLAUDE.md", "docs/CONTRIBUTING.md", "agents/CONTEXT.md", SPEC,
)
TOOL = "http:trureturing-admission"
EVIDENCE = "StrataLint.TestEvidence.Tests"
ENGINEERING = "StrataLint.Engineering.Tests"
OTHER = "StrataLint.Runtime.Tests"
FILTER = "FullyQualifiedName~RequiredIdentityCannotBeReplacedByTrxSelfReporting"
COMPOUND = "(FullyQualifiedName~RequiredIdentityCannotBeReplacedByTrxSelfReporting|FullyQualifiedName=Documented.Missing.Scenario)&Name!~Two Words"
OTHER_METHOD = "SuccessfulProcessOutputIsReturnedWithoutReplacement"
ACCEPTED = b"TEST_ASSEMBLY_EVIDENCE_ACCEPTED "
NO_MATCH = b"TEST_EVIDENCE_FAILED dotnet test executed zero tests"
HISTORICAL_CASES = {
    EVIDENCE: (EVIDENCE, None, 45),
    ENGINEERING: (ENGINEERING, None, 13),
    "filtered": (EVIDENCE, FILTER, 1),
    "no-match": (EVIDENCE, "FullyQualifiedName=Documented.Missing.Scenario", 0),
    "missing": ("UnknownProject", None, 0),
}
PLATFORMS = {
    ("Linux", "x86_64"): "linux-x64",
    ("Linux", "aarch64"): "linux-arm64",
    ("Darwin", "arm64"): "macos-arm64",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def project(owner):
    return f"tools/tests/{owner}/{owner}.csproj"


def make_args(target, path=None, selector=None):
    args = ["make", "--no-print-directory"]
    args += ["-C", "tools", "test"] if target == "legacy" else ["test-project"]
    if path is not None:
        args.append("TEST_PROJECT=" + path)
    if selector is not None:
        args.append("TEST_FILTER=" + selector)
    return args


def commands(host):
    cases = {}
    for mode in ("legacy", "installed"):
        for name, (owner, selector, _) in HISTORICAL_CASES.items():
            cases[f"{mode}-{name}"] = make_args(mode, project(owner), selector)
    cases.update({
        "legacy-other": make_args("legacy", project(OTHER), "FullyQualifiedName~" + OTHER_METHOD),
        "legacy-absolute": make_args("legacy", str(host / project(OTHER)), "FullyQualifiedName~" + OTHER_METHOD),
        "installed-other": make_args("installed", project(OTHER)),
        "installed-empty": make_args("installed"),
        "installed-alias": make_args("installed", "./" + project(EVIDENCE)),
        "installed-blank-filter": make_args("installed", project(EVIDENCE), "\u2003"),
        "compound": make_args("installed", project(EVIDENCE), COMPOUND),
        "profile-missing": make_args("installed", project(EVIDENCE)),
        "profile-corrupt": make_args("installed", project(EVIDENCE)),
        "profile-no-tool": make_args("installed", project(EVIDENCE)),
        "child-failure": make_args("installed", project(EVIDENCE), COMPOUND),
        "without-tools-legacy-other": make_args("legacy", project(OTHER), "FullyQualifiedName~" + OTHER_METHOD),
        "without-tools-installed-other": make_args("installed", project(OTHER)),
    })
    for mode in ("cold", "rollback", "restored"):
        for owner in (EVIDENCE, ENGINEERING):
            cases[f"{mode}-{owner}"] = make_args("installed", project(owner))
    return cases


def trx_cases(data):
    document = ET.fromstring(data)
    assert document.tag.rsplit("}", 1)[-1] == "TestRun"
    definitions = {test.get("id"): test.find("{*}TestMethod") for test in document.findall(".//{*}UnitTest")}
    rows = []
    for result in document.findall(".//{*}UnitTestResult"):
        method = definitions[result.attrib["testId"]]
        owner = PurePosixPath(method.attrib["codeBase"].replace("\\", "/")).name
        rows.append([owner, method.attrib["className"], method.attrib["name"],
                     result.attrib["testName"], result.attrib["outcome"]])
    return sorted(rows)


def trx_records(directory):
    records = {}
    for path in sorted(directory.rglob("*.trx")):
        data = path.read_bytes()
        records[path.relative_to(directory).as_posix()] = {"sha256": sha(data), "cases": trx_cases(data)}
    return records


def result_rows(records):
    return sorted(case for entry in records.values() for case in entry["cases"])


def evidence_lines(stdout, stderr):
    return sorted(line.decode() for line in (stdout + b"\n" + stderr).splitlines()
                  if line.startswith((ACCEPTED, b"TEST_EVIDENCE_FAILED ")))


def load_historical(area):
    """Read the recorded results and check them against both original CI zip files."""
    history = json.loads((area / "historical-project-selections.json").read_bytes())
    assert set(history["versions"]) == {"226", "229"}
    references = {}
    sizes = {"226": 34, "229": 33}
    for version, observation in history["versions"].items():
        archive = area / f"{version}-original.zip"
        assert file_sha(archive) == observation["archive_sha256"]
        with zipfile.ZipFile(archive) as bundle:
            assert bundle.read("revision").decode().strip() == observation["revision"]
            pin = json.loads(bundle.read("pin.json"))
            assert (pin["source_sha"], pin["sha256"]) == (observation["source"], observation["aggregate_sha256"])
            inventory = json.loads(bundle.read("available-projects.json"))
            assert inventory == observation["available_projects"] and len(inventory) == sizes[version]
            assert set(observation["cases"]) == set(HISTORICAL_CASES)
            for name, row in observation["cases"].items():
                owner, selector, count = HISTORICAL_CASES[name]
                assert row["argv"] == make_args("legacy", project(owner), selector)
                assert json.loads(bundle.read(f"{name}/command.json")) == {"argv": row["argv"], "exit": row["exit"]}
                assert row["exit"] == (0 if count else 2)
                assert row["evidence"] == evidence_lines(*(bundle.read(f"{name}/{stream}") for stream in ("stdout", "stderr")))
                cases = []
                assert sorted(item["path"] for item in row["trx"]) == sorted(
                    path for path in bundle.namelist() if path.startswith(f"{name}/trx/") and path.endswith(".trx")
                )
                for item in row["trx"]:
                    data = bundle.read(item["path"])
                    assert sha(data) == item["sha256"]
                    cases.extend(trx_cases(data))
                assert sorted([owner, display, result] for owner, _, _, display, result in cases) == sorted(row["tests"])
                assert len(cases) == count
                case = {"rows": sorted(cases), "evidence": row["evidence"]}
                assert references.setdefault(name, case) == case, (version, name)
    return references


def profile_details(raw, slug):
    source = re.match(rb"# Source ([0-9a-f]{40})\n", raw)[1].decode()
    config = tomllib.loads(raw.decode())
    assert set(config) == {"tools"} and set(config["tools"]) == {TOOL}
    tool = config["tools"][TOOL]
    assert set(tool["platforms"]) == set(PLATFORMS.values())
    asset = tool["platforms"][slug]
    assert re.fullmatch(r"sha256:[0-9a-f]{64}", asset["checksum"])
    return {"source": source, "version": tool["version"], "asset": asset}


def verify_evidence(payload, dest, historical=None):
    host = Path(payload["host"])
    assert host.is_absolute()
    slug = PLATFORMS[payload["system"], payload["arch"]]
    assert set(payload["inputs"]) == set(INPUTS)
    for path, digest in payload["inputs"].items():
        assert file_sha(dest / "inputs" / path) == digest
    pin = json.loads((dest / "inputs" / LOCK).read_bytes())
    assert payload["archive"] == pin["sha256"] and payload["historical_source"] == pin["source_sha"]
    assert payload["aggregate_withdrawn"] == ["tools", "build/tools-releases", LOCK]
    installs = payload["installs"]
    assert set(installs) == {"selected", "previous", "restored"}
    for phase, path in (("selected", PROFILE), ("previous", PREVIOUS), ("restored", PROFILE)):
        row = installs[phase]
        assert row["profile"] == profile_details((dest / "inputs" / path).read_bytes(), slug)
        assert re.fullmatch(r"[0-9a-f]{64}", row["executable_sha256"])
    assert installs["selected"] == installs["restored"]
    assert installs["selected"]["profile"]["source"] != installs["previous"]["profile"]["source"]
    assert installs["selected"]["executable_sha256"] != installs["previous"]["executable_sha256"]

    records = payload["records"]
    expected_commands = commands(host)
    assert set(records) == set(expected_commands)
    for name, row in records.items():
        assert row["argv"] == expected_commands[name], name
        directory = dest / name
        stdout, stderr = ((directory / stream).read_bytes() for stream in ("stdout", "stderr"))
        assert row["stdout"] == sha(stdout) and row["stderr"] == sha(stderr), name
        trx = trx_records(directory / "trx")
        assert row["trx"] == trx and row["evidence"] == evidence_lines(stdout, stderr), name
        assert len(trx) <= 1, name

    def passed(name, owner, count):
        row = records[name]
        cases = result_rows(row["trx"])
        methods = {(cls, method) for _, cls, method, _, _ in cases}
        expected = f"{ACCEPTED.decode()}assembly={owner} evidence=trx executed={len(methods)}"
        assert row["exit"] == 0 and row["evidence"] == [expected], (name, row)
        assert len(cases) == count and all(t[0] == owner + ".dll" and t[-1] == "Passed" for t in cases), name
        return cases

    def rejected(name, diagnostic, *, empty_trx=False):
        row = records[name]
        assert row["exit"] == 2 and not result_rows(row["trx"]), (name, row)
        assert bool(row["trx"]) == empty_trx and all(not line.startswith(ACCEPTED.decode()) for line in row["evidence"]), name
        output = (dest / name / "stdout").read_bytes() + (dest / name / "stderr").read_bytes()
        assert diagnostic in output, (name, output)

    for name, (owner, _, count) in HISTORICAL_CASES.items():
        original = f"legacy-{name}"
        installed = f"installed-{name}"
        if count:
            rows = passed(original, owner, count)
            assert passed(installed, owner, count) == rows, name
        elif name == "no-match":
            rejected(original, NO_MATCH, empty_trx=True)
            rejected(installed, NO_MATCH, empty_trx=True)
        else:
            rejected(original, b"MSB1009")
            rejected(installed, b"USAGE: trureturing-admission project-test")
        if historical is not None:
            assert {"rows": result_rows(records[original]["trx"]), "evidence": records[original]["evidence"]} == historical[name], name

    filtered = result_rows(records["legacy-filtered"]["trx"])
    assert filtered[0][2] == FILTER.split("~")[1]
    assert passed("compound", EVIDENCE, 1) == filtered
    other = passed("legacy-other", OTHER, 1)
    assert other[0][2] == OTHER_METHOD and passed("legacy-absolute", OTHER, 1) == other
    for name in ("installed-other", "installed-empty", "installed-alias", "installed-blank-filter",
                 "without-tools-installed-other"):
        rejected(name, b"USAGE: trureturing-admission project-test")
    rejected("without-tools-legacy-other", b"No such file or directory")
    rejected("profile-missing", b"config file not found")
    rejected("profile-corrupt", b"TOML parse error")
    rejected("profile-no-tool", b"Key not found")
    rejected("child-failure", b"Error 23")
    child = (dest / "child-failure" / "child-argv").read_text().splitlines()
    assert child[:2] == [str(host), "vstest"]
    assert child[2].endswith(f"/project-tests/assemblies/{EVIDENCE}.dll")
    assert child[3] == f"--TestCaseFilter:{COMPOUND}"
    for owner in (EVIDENCE, ENGINEERING):
        rejected(f"rollback-{owner}", b"USAGE")
        original = result_rows(records[f"legacy-{owner}"]["trx"])
        for phase in ("cold", "restored"):
            assert passed(f"{phase}-{owner}", owner, HISTORICAL_CASES[owner][2]) == original


def qualify_host(host, output):
    host, output = Path(host).resolve(), Path(output).resolve()
    output.mkdir(parents=True)
    cases = commands(host)
    records, installs = {}, {}
    for name in INPUTS:
        copy = output / "inputs" / name
        copy.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(host / name, copy)
    pin = json.loads((host / LOCK).read_bytes())
    profile = (host / PROFILE).read_bytes()
    previous = (host / PREVIOUS).read_bytes()
    archived = host / "build/tools-releases"
    slug = PLATFORMS[platform.system(), platform.machine()]
    env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_YES="1", LC_ALL="C",
                            DOTNET_NOLOGO="1", DOTNET_CLI_TELEMETRY_OPTOUT="1",
                            MSBUILDDISABLENODEREUSE="1")
    for key in ("MAKEFLAGS", "MFLAGS", "MAKEOVERRIDES", "TEST_PROJECT", "TEST_FILTER"):
        env.pop(key, None)

    def call(*args):
        result = subprocess.run(args, cwd=host, env=env, capture_output=True, timeout=1800)
        assert result.returncode == 0, (args, result.stdout, result.stderr)
        return result.stdout.decode().strip()

    def install(phase):
        mise = ["mise", "--quiet", "-C", str(Path(PROFILE).parent)]
        call(*mise, "install", TOOL)
        executable = Path(call(*mise, "which", "trureturing-admission", "--tool", TOOL)).resolve(strict=True)
        assert executable.is_relative_to(Path(env["MISE_DATA_DIR"])) and os.access(executable, os.X_OK)
        installs[phase] = {"profile": profile_details((host / PROFILE).read_bytes(), slug),
                           "executable_sha256": file_sha(executable)}

    def run(name, *, extra=None):
        directory = output / name
        directory.mkdir()
        result = subprocess.run(cases[name], cwd=host, capture_output=True, timeout=1200,
                                env=env | {"TEST_RESULTS_DIRECTORY": str(directory / "trx")} | (extra or {}))
        for stream in ("stdout", "stderr"):
            (directory / stream).write_bytes(getattr(result, stream))
        records[name] = dict(argv=cases[name], exit=result.returncode, stdout=sha(result.stdout),
                             stderr=sha(result.stderr), evidence=evidence_lines(result.stdout, result.stderr),
                             trx=trx_records(directory / "trx"))
        print(name, result.returncode, flush=True)

    revision = call("git", "rev-parse", "HEAD")
    call("python3", ".github/scripts/install-tools.py", "--archive-only")
    assert file_sha(archived / (pin["sha256"] + ".tar.gz")) == pin["sha256"]
    expected_paths = ("tools", "build/tools-releases", LOCK)
    with tempfile.TemporaryDirectory(prefix="admission-project-test-", dir=output.parent) as scratch:
        scratch = Path(scratch)
        for field in ("DATA", "CACHE", "STATE", "CONFIG"):
            env[f"MISE_{field}_DIR"] = str(scratch / field.lower())
        install("selected")
        for name in cases:
            if name.startswith(("legacy-", "installed-")) or name == "compound":
                run(name)
        # A parent pin and a warm install can mask the loss of the project pin.
        parent_profile = (host / PROFILE).parent.parent / "mise.toml"
        parent_profile_original = parent_profile.read_bytes() if parent_profile.exists() else None
        try:
            parent_profile.write_bytes(profile)
            (host / PROFILE).unlink()
            run("profile-missing")
            (host / PROFILE).write_text("[tools.\n")
            run("profile-corrupt")
            (host / PROFILE).write_text('[tasks.documented-project-test]\nrun = "trureturing-admission project-test"\n')
            run("profile-no-tool")
        finally:
            (host / PROFILE).write_bytes(profile)
            if parent_profile_original is None:
                parent_profile.unlink(missing_ok=True)
            else:
                parent_profile.write_bytes(parent_profile_original)

        wrapper = scratch / "dotnet"
        dotnet = shutil.which("dotnet", path=env["PATH"])
        assert dotnet
        wrapper.write_text('#!/bin/sh\nif [ "$1" = vstest ]; then\n'
                           '  printf "%s\\n" "$PWD" "$@" > "$PROJECT_TEST_CHILD_LOG"\n'
                           '  exit 23\nfi\nexec ' + shlex.quote(dotnet) + ' "$@"\n')
        wrapper.chmod(0o755)
        run("child-failure", extra={"PATH": str(scratch) + os.pathsep + env["PATH"],
                                  "PROJECT_TEST_CHILD_LOG": str(output / "child-failure" / "child-argv")})

        moved = []
        try:
            for index, name in enumerate(expected_paths):
                holder = scratch / f"withdrawn-{index}"
                (host / name).rename(holder)
                moved.append((host / name, holder))
            assert not any((host / name).exists() for name in expected_paths)
            for name in cases:
                if name.startswith(("cold-", "without-tools-")):
                    run(name)
            (host / PROFILE).write_bytes(previous)
            install("previous")
            for owner in (EVIDENCE, ENGINEERING):
                run(f"rollback-{owner}")
            (host / PROFILE).write_bytes(profile)
            install("restored")
            for owner in (EVIDENCE, ENGINEERING):
                run(f"restored-{owner}")
            assert not any((host / name).exists() for name in expected_paths)
        finally:
            (host / PROFILE).write_bytes(profile)
            for original, holder in reversed(moved):
                holder.rename(original)

    payload = dict(revision=revision, host=str(host), system=platform.system(), arch=platform.machine(),
                   records=records, installs=installs, archive=pin["sha256"], historical_source=pin["source_sha"],
                   aggregate_withdrawn=list(expected_paths),
                   inputs={name: file_sha(host / name) for name in INPUTS})
    verify_evidence(payload, output)
    return payload
