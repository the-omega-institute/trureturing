#!/usr/bin/env python3
"""Rebuild only the issued StrataLint CLI and exercise the documented route entry."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import signal
import subprocess
import tarfile
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
TOOLS_GIT = HERE / "../../documented-compile-proof/managed-source"
ARCHIVES = HERE / "../../pair-after-230"
MAIN = "https://github.com/the-omega-institute/trureturing.git"
HOSTS = {
    "155": "04381babe019ea5fedd5b1f763512b3abfc10ef7",
    "226": "b332b947917a045a6c5d9906d6e84de445a2043d",
    "229": "bf60f05f80caedc58ddd28a2145dc228d46ae2b1",
}
PROJECT = "tools/StrataLint.Cli/StrataLint.Cli.csproj"
DLL = "tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll"
SCOPE = [
    "/Directory.Build.props", "/Directory.Packages.props", "/global.json",
    "/.gitignore", "/agents/CONTEXT.md", "/Meta/FILEMAP*.toml",
    "/Meta/domains.yaml", "/Meta/tools-release.json", "/Meta/current-admission/mise.toml",
    "/D5/S0/Carrier/", "/Blueprint/D5/S0/Carrier/",
    "/D5/S3/Arith/FibonacciAtomic/", "/Blueprint/D5/S3/Arith/FibonacciAtomic/",
]
BUCKET = "D5/S3/Arith/FibonacciAtomic/Observer"
PROBE = "RouteCapacityProbe"
BASE = dict(theory="D5", plane="F", domain="Carrier", module="AlgebraicModel",
            generality="G", selector="", artifact="lean", tag="")


def run(argv, cwd, env, data=None, timeout=60, check=True):
    with subprocess.Popen(
        argv, cwd=cwd, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, start_new_session=True,
    ) as process:
        try:
            stdout, stderr = process.communicate(data, timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate()
            raise
    if check and process.returncode:
        raise RuntimeError(f"{argv}: {process.returncode}\n{stdout.decode(errors='replace')}\n"
                           f"{stderr.decode(errors='replace')}")
    return process.returncode, stdout, stderr


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def git(root, env, *args, data=None, timeout=60):
    return run(["git", "-c", "gc.auto=0", *args], root, env, data, timeout)[1]


def prepare_host(root, revision, env):
    root.mkdir()
    git(root, env, "init", "--quiet")
    git(root, env, "remote", "add", "origin", MAIN)
    git(root, env, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", MAIN, revision)
    git(root, env, "sparse-checkout", "set", "--no-cone", "--stdin",
        data=("\n".join(SCOPE) + "\n").encode())
    git(root, env, "checkout", "--detach", revision, timeout=100)
    assert git(root, env, "rev-parse", "HEAD").decode().strip() == revision


def restore_archived_tools(root, issue, env):
    release = ARCHIVES / issue / "release"
    archive = release / "trureturing-tools.tar.gz"
    pin = json.loads((release / "installed-pin.json").read_bytes())
    assert json.loads((root / "Meta/tools-release.json").read_bytes()) == pin
    assert sha(archive.read_bytes()) == pin["sha256"]
    source = pin["source_sha"]
    entries = {}
    for entry in git(TOOLS_GIT, env | {"GIT_NO_LAZY_FETCH": "1"},
                     "ls-tree", "-rz", source, "--", "LICENSE", "tools").split(b"\0"):
        if not entry:
            continue
        meta, raw = entry.split(b"\t", 1)
        mode, kind, oid = meta.decode().split()
        assert kind == "blob"
        path = raw.decode()
        entries["tools/LICENSE" if path == "LICENSE" else path] = (mode, oid)
    with tarfile.open(archive) as tar:
        members = tar.getmembers()
        assert sum(member.size for member in members) <= 50 * 1024 * 1024
        assert sorted(member.name for member in members) == sorted(entries)
        for member in members:
            name = PurePosixPath(member.name)
            assert member.isfile() and name.parts[0] == "tools" and ".." not in name.parts
            data = tar.extractfile(member).read()
            mode, oid = entries[member.name]
            assert f"{0o100000 + member.mode:o}" == mode
            assert hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == oid
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            dest.chmod(member.mode)
    cache = root / "build/tools-releases" / (pin["sha256"] + ".tar.gz")
    cache.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(archive, cache)
    for path in ("Directory.Build.props", "Directory.Packages.props", "global.json"):
        source_oid = git(TOOLS_GIT, env, "rev-parse", f"{source}:{path}")
        assert git(root, env, "hash-object", path) == source_oid
    return pin, len(entries), cache


def prepare_restore(root, feed, global_packages):
    pending = [root / PROJECT]
    projects = set()
    from xml.etree import ElementTree
    while pending:
        project = pending.pop()
        if project in projects:
            continue
        projects.add(project)
        references = ElementTree.parse(project).findall(".//ProjectReference")
        pending.extend((project.parent / item.attrib["Include"]).resolve() for item in references)
        lock_file = project.with_name("packages.lock.json")
        for dependencies in json.loads(lock_file.read_bytes())["dependencies"].values():
            for name, item in dependencies.items():
                if item["type"] == "Project":
                    continue
                package = name.lower()
                version = item["resolved"]
                filename = f"{package}.{version}.nupkg"
                dest = feed / filename
                if not dest.exists():
                    shutil.copyfile(global_packages / package / version / filename, dest)
    return sorted(str(project.relative_to(root)) for project in projects)


def case_inputs():
    deep = dict(domain="Arith", subdomain="FibonacciAtomic/Observer", module=PROBE)
    return [
        ("formal-file-existing", BASE, "file", 0, "D5/S0/Carrier/AlgebraicModel",
         "D5/S0/Carrier/AlgebraicModel.lean", "S0"),
        ("formal-stdin", BASE | dict(module="RouteManifestProbe"),
         "stdin", 0, "D5/S0/Carrier/RouteManifestProbe",
         "D5/S0/Carrier/RouteManifestProbe.lean", "S0"),
        ("blueprint-yaml-file", BASE | dict(plane="B", artifact="markdown"), "yaml", 0,
         "D5/B/S0/Carrier/AlgebraicModel", "Blueprint/D5/S0/Carrier/AlgebraicModel.md", "S0"),
        ("formal-real-overfull", BASE | deep, "file", 2, "SL-003 route:", None, None),
        ("blueprint-real-overfull", BASE | deep | dict(plane="B", artifact="markdown"),
         "stdin", 2, "SL-003 route:", None, None),
        ("formal-real-recovery", BASE | deep | dict(subdomain="FibonacciAtomic/Observer/Constructor"),
         "stdin", 0, "D5/S3/Arith/FibonacciAtomic/Observer/Constructor/" + PROBE,
         BUCKET + "/Constructor/" + PROBE + ".lean", "S3"),
        ("blueprint-real-recovery", BASE | deep | dict(subdomain="FibonacciAtomic/Observer/Constructor",
                                                        plane="B", artifact="markdown"),
         "file", 0, "D5/B/S3/Arith/FibonacciAtomic/Observer/Constructor/" + PROBE,
         "Blueprint/" + BUCKET + "/Constructor/" + PROBE + ".md", "S3"),
        ("evidence-overfull-formal-bucket", BASE | deep | dict(plane="E", selector="result", artifact="json"),
         "stdin", 0, "D5/E/S3/Arith/FibonacciAtomic/Observer/" + PROBE + ".result--json",
         "Evidence/" + BUCKET + "/" + PROBE + ".result.json", "S3"),
        ("chronicle", BASE | dict(plane="C", domain="2026-07-11", module="round-168", artifact="markdown"),
         "file", 0, "D5/C/2026-07-11/round-168", "Chronicle/2026/07/11-round-168.md", None),
        ("library", BASE | dict(plane="L", domain="Notes", module="sample2026paper", artifact="markdown"),
         "stdin", 0, "D5/L/sample2026paper", "Library/notes/sample2026paper.md", None),
        ("paper-recipe", BASE | dict(plane="P", domain="Papers", module="D5-P001", artifact="recipe"),
         "stdin", 0, "D5/P/D5-P001", "Papers/recipes/D5-P001.yaml", None),
        ("paper-frozen", BASE | dict(plane="P", domain="Papers", module="D5-P001", artifact="frozen",
                                     tag="frozen"), "file", 0,
         "D5/P/D5-P001--frozen", "Papers/frozen/D5-P001/manifest.sha256", None),
        ("formal-stdin-selector", BASE | dict(module="RouteManifestProbe", selector="probe_lemma"),
         "stdin", 2, "SL-015 route: routed path does not have a canonical GID inverse", None, None),
        ("unknown-theory", BASE | dict(theory="D6"), "stdin", 2, "SL-021 route:", None, None),
        ("unknown-domain", BASE | dict(domain="RouteUnknownDomain"), "file", 2,
         "SL-015 route: formal route requires a controlled domain", None, None),
        ("repeated-subdomain", BASE | dict(subdomain="Part/Part"), "stdin", 2,
         "SL-015 route: subdomain segments must not repeat", None, None),
        ("disallowed-subdomain", BASE | dict(plane="P", subdomain="Part"), "stdin", 2,
         "INFRASTRUCTURE_FAILURE subdomain is only allowed", None, None),
        ("wrong-blueprint-artifact", BASE | dict(plane="B"), "stdin", 2,
         "SL-015 route: B manifest requires", None, None),
        ("wrong-evidence-kind", BASE | dict(plane="E", selector="result", artifact="unknown"), "stdin", 2,
         "SL-015 route: E manifest references an unknown artifact kind or selector", None, None),
        ("malformed-json", b'{"theory":', "stdin", 2, "INFRASTRUCTURE_FAILURE", None, None),
        ("missing-fields", b'{"theory":"D5"}', "stdin", 2, "INFRASTRUCTURE_FAILURE manifest keys", None, None),
        ("duplicate-field", b'{"theory":"D5","theory":"D5"}', "stdin", 2,
         "INFRASTRUCTURE_FAILURE manifest has a duplicate key or non-string value", None, None),
        ("yaml-anchor", b'theory: &value D5\n', "stdin", 2,
         "INFRASTRUCTURE_FAILURE manifest anchors and custom tags are forbidden", None, None),
        ("invalid-utf8", b'\xff', "stdin", 2, "INFRASTRUCTURE_FAILURE", None, None),
        ("missing-file", b'', "missing", 2, "INFRASTRUCTURE_FAILURE", None, None),
        ("absolute-path", b'', "absolute", 2, "INFRASTRUCTURE_FAILURE manifest path must be repository-relative",
         None, None),
        ("missing-argument", b'', "none", 2, "USAGE: StrataLint route MANIFEST|-", None, None),
        ("extra-argument", b'', "extra", 2, "USAGE: StrataLint route MANIFEST|-", None, None),
    ]


def manifest_bytes(value, mode):
    if isinstance(value, bytes):
        return value
    if mode == "yaml":
        return "".join(f"{key}: {json.dumps(item)}\n" for key, item in value.items()).encode()
    return (json.dumps(value, separators=(",", ":")) + "\n").encode()



def expected_skeleton(manifest, gid):
    module = manifest["module"]
    match manifest["plane"]:
        case "F":
            return [
                f"/- GID: {gid}", f"   generality: {manifest['generality']}",
                "   mirror-B: D5/B/" + gid.removeprefix("D5/"),
                "   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)",
                "   anchors: []", "   utility: EDIT-ME", "   digest: EDIT-ME -/",
            ]
        case "B" | "C" | "L":
            return [f"<!-- GID: {gid} -->", f"# {module}", "", "EDIT-ME"]
        case "E":
            return ["{", f'  "gid": "{gid}",', '  "result": "EDIT-ME"', "}"]
        case "P" if manifest["artifact"] == "frozen":
            return ["EDIT-ME  manifest.sha256"]
        case "P":
            return [f"id: {module}", "decls: []", "blueprint: []", "evidence: []", "venue: EDIT-ME"]
        case unexpected:
            raise AssertionError(unexpected)

def invoke(root, env, out, command, case):
    name, value, mode, expected_exit, expected, path, stratum = case
    payload = manifest_bytes(value, mode)
    relative = f"build/route-inputs/{name}.manifest"
    if mode in {"file", "yaml"}:
        destination = root / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(payload)
    arguments = {
        "stdin": ["-"], "file": [relative], "yaml": [relative], "missing": [relative],
        "absolute": ["/route-evidence.manifest"], "none": [], "extra": ["-", "-"],
    }[mode]
    argv = [*command, "route", *arguments]
    code, stdout, stderr = run(argv, root, env, payload if mode == "stdin" else None, check=False)
    for suffix, data in (("input", payload), ("stdout", stdout), ("stderr", stderr)):
        (out / f"{name}.{suffix}").write_bytes(data)
    receipt = dict(case=name, argv=argv, exit=code, input_mode=mode, input_sha256=sha(payload),
                   stdout_sha256=sha(stdout), stderr_sha256=sha(stderr),
                   expected_exit=expected_exit, expected_gid_or_diagnostic=expected)
    if code == 0:
        result = json.loads(stdout)
        receipt["route"] = result
        receipt["verified"] = (
            expected_exit == code and not stderr and stdout.endswith(b"\n")
            and list(result) == ["gid", "path", "stratum", "skeleton"]
            and (result["gid"], result["path"], result["stratum"]) == (expected, path, stratum)
            and result["skeleton"] == expected_skeleton(value, expected)
        )
    else:
        diagnostic = stderr.decode()
        receipt["diagnostic"] = diagnostic
        receipt["verified"] = expected_exit == code and not stdout and diagnostic.startswith(expected)
        if "real-overfull" in name:
            receipt["verified"] &= all(
                item in diagnostic for item in (
                    f"{BUCKET} projected occupancy 101 exceeds maximum 96",
                    f"Blueprint/{BUCKET} projected occupancy 101 exceeds maximum 96",
                    "choose a sibling bucket or a new bucket, or create a subdomain in this bucket",
                    "Observer=100",
                )
            )
    return receipt


def extra_cases(root, env, out, direct, archive):
    result = []
    real_policy = root / "Meta/domains.yaml"
    saved = real_policy.read_bytes()
    try:
        real_policy.write_bytes(b"broken: [")
        result.append(invoke(root, env, out, direct, (
            "invalid-repository-policy", BASE, "stdin", 2, "INFRASTRUCTURE_FAILURE", None, None)))
    finally:
        real_policy.write_bytes(saved)
    saved = archive.read_bytes()
    try:
        archive.write_bytes(b"wrong digest\n")
        result.append(invoke(root, env, out, direct, (
            "archive-digest-refusal", BASE, "stdin", 2,
            "INFRASTRUCTURE_FAILURE tools release digest mismatch:", None, None)))
        evidence = case_inputs()[7]
        result.append(invoke(root, env, out, direct, ("evidence-does-not-load-capacity-snapshot", *evidence[1:])))
    finally:
        archive.write_bytes(saved)
    result.append(invoke(root, env, out, direct, ("formal-after-archive-restored", *case_inputs()[0][1:])))

    lean = root / "D5/S0/Carrier/RouteBoundaryFixture"
    blueprint = root / "Blueprint/D5/S0/Carrier/RouteBoundaryFixture"
    lean.mkdir()
    blueprint.mkdir()
    fixture = BASE | dict(module=PROBE, subdomain="RouteBoundaryFixture")
    for index in range(95):
        (lean / f"Fixture{index:02}.lean").touch()
        (blueprint / f"Fixture{index:02}.scribe.cs").touch()
        (blueprint / f"Fixture{index:02}.md").touch()
    def formal_case(name):
        return (name, fixture, "stdin", 0, "D5/S0/Carrier/RouteBoundaryFixture/" + PROBE,
                "D5/S0/Carrier/RouteBoundaryFixture/" + PROBE + ".lean", "S0")

    result.append(invoke(root, env, out, direct, formal_case("capacity-95-plus-one")))
    (blueprint / "Fixture95.scribe.cs").touch()
    result.append(invoke(root, env, out, direct, (
        "blueprint-mirror-96-plus-one", fixture, "stdin", 2,
        "SL-003 route: bucket at capacity", None, None)))
    (blueprint / "Fixture95.scribe.cs").unlink()
    (blueprint / (PROBE + ".scribe.cs")).touch()
    (lean / (PROBE + ".lean")).touch()
    result.append(invoke(root, env, out, direct, formal_case("capacity-96-existing-output")))
    refusal = next(row for row in result if row["case"] == "blueprint-mirror-96-plus-one")
    mechanism = (b"Blueprint/D5/S0/Carrier/RouteBoundaryFixture projected occupancy 97 exceeds maximum 96"
                 in (out / "blueprint-mirror-96-plus-one.stderr").read_bytes())
    refusal["verified"] &= mechanism and refusal["diagnostic"].count("projected occupancy") == 1
    return result


def run_release(issue, tmp, output, env, cache):
    root = tmp / ("host-" + issue)
    out = output / issue
    out.mkdir()
    revision = HOSTS[issue]
    prepare_host(root, revision, env)
    pin, members, archive = restore_archived_tools(root, issue, env)
    policy_paths = sorted(str(path.relative_to(root)) for path in (root / "Meta").glob("FILEMAP*.toml"))
    policy_paths += ["Meta/domains.yaml", "Meta/tools-release.json", "agents/CONTEXT.md"]
    policies = {}
    for path in policy_paths:
        data = (root / path).read_bytes()
        blob = git(root, env, "rev-parse", f"HEAD:{path}").decode().strip()
        assert git(root, env, "hash-object", path).decode().strip() == blob
        policies[path] = {"blob": blob, "sha256": sha(data)}
    caller = json.loads((HERE / "../caller.json").read_bytes())
    guide = (root / "agents/CONTEXT.md").read_text()
    line = next((number, line) for number, line in enumerate(guide.splitlines(), 1)
                if "-- route <manifest>" in line)
    if issue == "155":
        assert caller["base"] == revision and caller["pin"] == pin
        assert policies["agents/CONTEXT.md"]["blob"] == caller["blob"] and list(line) == caller["line"]
    (out / "caller-line.txt").write_text(line[1] + "\n")
    (out / "tracked-bucket-files.nul").write_bytes(git(
        root, env, "ls-tree", "-rz", "HEAD", "--", "D5/S0/Carrier", "Blueprint/D5/S0/Carrier",
        "D5/S3/Arith/FibonacciAtomic", "Blueprint/D5/S3/Arith/FibonacciAtomic"))
    snapshot = (out / "tracked-bucket-files.nul").read_bytes()
    assert all((root / entry.split(b"\t", 1)[1].decode()).is_file()
               for entry in snapshot.split(b"\0") if entry)
    feed = tmp / "feed"
    feed.mkdir(exist_ok=True)
    projects = prepare_restore(root, feed, cache)
    env = env | {"RestoreSources": str(feed), "RestoreLockedMode": "true"}
    build = ["dotnet", "build", PROJECT, "--configuration", "Release", "--disable-build-servers",
             "-maxcpucount:1", "-p:UseSharedCompilation=false"]
    _, stdout, stderr = run(build, root, env, timeout=120)
    (out / "build.stdout").write_bytes(stdout)
    (out / "build.stderr").write_bytes(stderr)
    dll_path = root / DLL
    product = {path.name: sha(path.read_bytes()) for path in sorted(dll_path.parent.glob("*.dll"))}
    direct = ["dotnet", DLL]
    documented = ["dotnet", "run", "--project", PROJECT, "--configuration", "Release", "--"]
    cases = case_inputs()
    results = [invoke(root, env, out, direct, case) for case in cases]
    direct_results = {row["case"]: row for row in results}
    doc_cases = ("formal-file-existing", "formal-stdin", "formal-real-overfull",
                 "formal-real-recovery", "formal-stdin-selector")
    for case in cases:
        name = case[0]
        if name not in doc_cases:
            continue
        row = invoke(root, env, out, documented, ("documented-" + name, *case[1:]))
        row["byte_identical_to_direct"] = all(
            row[field] == direct_results[name][field]
            for field in ("exit", "stdout_sha256", "stderr_sha256")
        )
        row["verified"] &= row["byte_identical_to_direct"]
        results.append(row)
    results.extend(extra_cases(root, env, out, direct, archive))
    report = dict(release_pin=pin, tracked_host_commit=revision,
                  tracked_host_tree=git(root, env, "rev-parse", "HEAD^{tree}").decode().strip(),
                  host_platform=os.uname().sysname + "/" + os.uname().machine,
                  cli_sdk=run(["dotnet", "--version"], root, env)[1].decode().strip(),
                  archive_git_members_verified=members, policy_and_guide=policies, guide_line=line[0],
                  sparse_patterns=SCOPE, tracked_bucket_records_sha256=sha(snapshot),
                  build_argv=build, built_projects=projects, binary_sha256=product, results=results)
    write_json(out / "receipt.json", report)
    return [(issue, row["case"]) for row in results if not row["verified"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=Path.home() / ".nuget/packages",
                        help="read-only NuGet cache supplying the versions in the issued lock files")
    parser.add_argument("--output", type=Path, default=Path("evidence"))
    parser.add_argument("release", choices=list(HOSTS), nargs="*")
    args = parser.parse_args()
    output = (HERE / args.output).resolve()
    if not output.is_relative_to(HERE):
        parser.error("output must be inside the replay directory")
    output.mkdir(exist_ok=True)
    tmp_parent = HERE / "tmp"
    tmp_parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="replay-", dir=tmp_parent) as location:
        tmp = Path(location)
        env = os.environ | {
            "DOTNET_CLI_HOME": str(tmp / "dotnet"), "TMPDIR": str(tmp),
            "NUGET_PACKAGES": str(tmp / "packages"), "NUGET_HTTP_CACHE_PATH": str(tmp / "nuget-http"),
            "NUGET_PLUGINS_CACHE_PATH": str(tmp / "nuget-plugins"),
            "DOTNET_NOLOGO": "1", "DOTNET_CLI_TELEMETRY_OPTOUT": "1",
            "DOTNET_CLI_WORKLOAD_UPDATE_NOTIFY_DISABLE": "true", "DOTNET_PROCESSOR_COUNT": "2",
            "MSBUILDDISABLENODEREUSE": "1", "UseSharedCompilation": "false",
            "NuGetAudit": "false", "GIT_OPTIONAL_LOCKS": "0", "GIT_TERMINAL_PROMPT": "0",
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull, "LC_ALL": "en_US.UTF-8",
        }
        failures = []
        for issue in args.release or HOSTS:
            failures.extend(run_release(issue, tmp, output, env, args.packages))
            print(f"Captured Tools #{issue}", flush=True)
        print(json.dumps({"expectation_mismatches": failures}))
        return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
