"""Compare the guide's installed releases with the reviewed #282 transcript contract."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import subprocess
import tempfile
import tomllib

PROFILE = ".config/mise/conf.d/transcript-selfaudit.toml"
DOC = "CLAUDE.md"
LOCK = "Meta/tools-release.json"
PROGRAM = "trureturing-transcript-selfaudit"
TOOL = "http:" + PROGRAM
GUIDE = ["mise", "--quiet", "exec", TOOL, "--", PROGRAM]
REPOSITORY = "https://github.com/the-omega-institute/trureturing-tools"
PLATFORMS = {"linux-arm64": "linux-aarch64", "linux-x64": "linux-x86_64", "macos-arm64": "macos-aarch64"}
RUNNERS = {"ubuntu-24.04-arm": ("Linux", "aarch64"), "macos-26": ("Darwin", "arm64")}
ORACLE = {
    "pull": 282,
    "revision": "53bf33c77307d3497ed2811633e472f5554e4735",
    "path": "tools/scripts/agent/selfaudit.sh",
    "sha256": "cef25e4a4eb2c3706f4b5abc0b3e08fa42581757df4395dc0b43b9e29c144b1a",
}
ALPHA1_PIN = "4618ee036d73fe89bad26bee32f58f711e392e540d6310b535e2f03e4e5a8130"
ALPHA1_CONTENT = "f2998c639da40ef203826eff59676281c21a887a79f5790dd99b66b3ccc6a256"
GOLDEN_SHA = "5f849f4f2dfba212c0914824dbf64548aa78ccfbe073bbaa4a94871e9ad4bb13"
DIFFERENCES = ["真ii 前台 mise broker", "真ii 前台 native broker", "负 历史 broker 只是参数"]
NORMAL = ("previous", "selected", "cold", "restored")
REFUSALS = ("bad-checksum", "withdrawn")
SMOKE = {"explicit": ["selected.jsonl"], "last-one": ["selected.jsonl", "1"],
         "latest": [], "missing": ["absent.jsonl"], "selftest": ["--selftest"]}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def _is_hex(value, length):
    return isinstance(value, str) and re.fullmatch(rf"[0-9a-f]{{{length}}}", value)


def read(path):
    return json.loads(Path(path).read_bytes())


def save(path, value):
    path = Path(path)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temporary.replace(path)


def profile_bytes(release):
    tag = release["tag"]
    prefix = "transcript-selfaudit-v"
    version = tag.removeprefix(prefix)
    require(tag.startswith(prefix) and re.fullmatch(r"\d+\.\d+\.\d+(?:-[A-Za-z0-9.-]+)?", version),
            "invalid transcript auditor release tag")
    require(_is_hex(release["source"], 40) and release["url"] == f"{REPOSITORY}/releases/tag/{tag}",
            "release must identify an immutable Tools revision and its release URL")
    require(set(release["files"]) == set(PLATFORMS.values()), "release must cover all three public platforms")
    config = [f"# Source {release['source']}", f'[tools."{TOOL}"]', f'version = "{version}"', f'bin = "{PROGRAM}"']
    for platform_key, arch in PLATFORMS.items():
        asset = release["files"][arch]
        require(asset["name"] in (f"{PROGRAM}-{arch}.tar.gz", f"{PROGRAM}-{arch}"), "wrong component asset name")
        url = f"{REPOSITORY}/releases/download/{tag}/{asset['name']}"
        require(asset["url"] == url and _is_hex(asset["sha256"], 64) and _is_hex(asset["binary"], 64),
                f"wrong URL or digest for {arch}")
        config.extend(["", f'[tools."{TOOL}".platforms.{platform_key}]', f'url = "{url}"',
                       f'checksum = "sha256:{asset["sha256"]}"'])
    return ("\n".join(config) + "\n").encode()


def check_profile(raw, release):
    expected = profile_bytes(release)
    require(raw.decode().splitlines()[0] == expected.decode().splitlines()[0]
            and tomllib.loads(raw.decode()) == tomllib.loads(expected.decode()),
            "transcript auditor profile differs from the immutable release")


def check_upgrade(previous, selected):
    profile_bytes(previous)
    profile_bytes(selected)
    require(digest(json.dumps(previous, sort_keys=True).encode()) == ALPHA1_CONTENT,
            "the previous release must be the original #285 alpha.1")
    require(re.fullmatch(r"transcript-selfaudit-v0\.1\.0-alpha\.2(?:\.[A-Za-z0-9.-]+)?", selected["tag"])
            and selected["source"] != previous["source"], "expected a new alpha.2 release")
    require(all(previous["files"][arch][field] != selected["files"][arch][field]
                for arch in PLATFORMS.values() for field in ("sha256", "binary")),
            "the upgrade must replace the three released binaries and archives")


def guide_argv(raw):
    line, = [line for line in raw.decode().splitlines() if "每次反思必跑" in line]
    command, = [text for text in re.findall(r"`([^`]+)`", line) if TOOL in text]
    argv = shlex.split(command)
    require(argv == GUIDE and ORACLE["path"] not in line, "unexpected transcript self-audit guide invocation")
    return argv


def _material(value):
    return value if isinstance(value, bytes) else Path(value).read_bytes()


def load_contract(golden_path, oracle_path=None):
    raw = _material(golden_path)
    require(digest(raw) == GOLDEN_SHA, "historical raw receipt digest differs")
    contract = json.loads(raw)
    require(contract["prior_script"] == ORACLE["sha256"] and len(contract["cases"]) == 24
            and contract["different"] == DIFFERENCES, "historical receipt has a different contract")
    if oracle_path is not None:
        source = _material(oracle_path)
        require(digest(source) == ORACLE["sha256"], "reviewed #282 source digest differs")
        embedded = source.decode().split("<<'PY'\n", 1)[1].rsplit("\nPY", 1)[0]
        assignment, = [node for node in ast.walk(ast.parse(embedded))
                       if isinstance(node, ast.Assign)
                       and any(isinstance(target, ast.Name) and target.id == "CASES" for target in node.targets)]
        cases = ast.literal_eval(assignment.value)
        expected = [(name, row["command"], row["background"]) for name, row in contract["cases"].items()]
        require([case[:3] for case in cases] == expected, "receipt inputs differ from #282 source controls")
    return contract


def _transcript(events):
    return b"".join((json.dumps({"message": {"content": [event]}}, ensure_ascii=False) + "\n").encode()
                    for event in events)


def _bash(command, background=False):
    return {"type": "tool_use", "name": "Bash", "input": {"command": command, "run_in_background": background}}


def fixture_data(contract):
    data = {f"case-{number:02d}.jsonl": _transcript([_bash(row["command"], row["background"])])
            for number, row in enumerate(contract["cases"].values(), 1)}
    data["selected.jsonl"] = _transcript([
        _bash("make test"), _bash("printf done &"), _bash("wait"), _bash("make test", True),
        {"type": "tool_use", "name": "TaskOutput", "input": {"block": True}},
    ])
    data["latest.jsonl"] = _transcript([_bash("printf ok")])
    return data


def _cases(contract):
    return {f"case-{number:02d}": [f"case-{number:02d}.jsonl"] for number in range(1, len(contract["cases"]) + 1)} | SMOKE


def _golden_row(row):
    return {"exit": row["exit"], **{stream: digest(row[stream].encode()) for stream in ("stdout", "stderr")}}


def _platform_key(system, arch):
    return {"Darwin": "macos", "Linux": "linux"}[system] + "-" + {"arm64": "aarch64", "aarch64": "aarch64",
                                                               "x86_64": "x86_64"}[arch]


def verify_evidence(result, dest, reference=None, *, golden_path=None, expected=None):
    """Validate raw artifact files and compare the stream triples for every invocation."""
    dest = Path(dest)
    if golden_path is None:
        golden_path = dest / "alpha1-predecessor.json"
    contract = load_contract(golden_path)
    cases = _cases(contract)
    fixture_bytes = fixture_data(contract)
    require(result["schema_version"] == 2 and _is_hex(result["revision"], 40) and _is_hex(result["tree"], 40),
            "evidence needs the exact host revision and tree")
    require(set(result["inputs"]) == {PROFILE, DOC}
            and all(_is_hex(value, 64) for value in result["inputs"].values()), "invalid guide/profile digest binding")
    releases = result["releases"]
    require(releases["previous"]["source"] == contract["source"] and releases["previous"]["tag"] == contract["tag"]
            and releases["previous"]["files"]["macos-aarch64"]["binary"] == contract["binary"],
            "historical raw receipt is for different release bytes")
    check_upgrade(releases["previous"], releases["selected"])
    require(result["inputs"][PROFILE] == digest(profile_bytes(releases["selected"])), "wrong selected profile")
    require(result["guide_argv"] == GUIDE and result["clean_checkout"] == {"before": "", "after": ""},
            "guide command or clean checkout binding differs")
    require(result["cold"] == {"aggregate_lock": False, "tools": False}, "cold run must remove aggregate inputs")
    require(result["golden_sha256"] == GOLDEN_SHA
            and result["oracle"] == (ORACLE if reference is None else None), "wrong historical provenance")
    require(set(result["fixtures"]) == set(fixture_bytes) and result["arguments"] == cases, "wrong generated inputs")
    for filename, raw in fixture_bytes.items():
        require((dest / "transcripts" / filename).read_bytes() == raw and result["fixtures"][filename] == digest(raw),
                f"transcript bytes differ for {filename}")

    if expected is not None:
        for key in ("revision", "tree", "inputs", "releases"):
            require(result[key] == expected[key], f"host artifact differs from declared {key}")
    if reference is not None:
        for key in ("revision", "tree", "inputs", "releases"):
            require(result[key] == reference[key], f"retirement evidence differs from frozen {key}")
        require(result["reference_sha256"] == digest(json.dumps(reference, sort_keys=True).encode()),
                "retirement evidence is bound to another reference")
    else:
        require(result["reference_sha256"] is None, "host evidence unexpectedly used a retirement reference")

    key = _platform_key(result["system"], result["arch"])
    installs = result["installs"]
    require(set(installs) == set(NORMAL), "missing fresh component install")
    for phase in NORMAL:
        pin = releases["previous" if phase == "previous" else "selected"]
        require(installs[phase] == {name: pin["files"][key][name] for name in ("sha256", "binary")},
                f"wrong installed release in {phase}")

    records = result["records"]
    phases = set(NORMAL + REFUSALS) | ({"oracle"} if reference is None else set())
    require(set(records) == phases, "unexpected qualification phases")
    for phase, rows in records.items():
        refusal = phase in REFUSALS
        require(set(rows) == ({"selftest"} if refusal else set(cases)), f"missing invocations in {phase}")
        for case, row in rows.items():
            require(set(row) == {"stdout", "stderr", "exit"} and type(row["exit"]) is int, "invalid stream record")
            streams = {ext: (dest / f"{phase}-{case}.{ext}").read_bytes() for ext in ("stdout", "stderr")}
            require(all(digest(raw) == row[ext] for ext, raw in streams.items()), f"raw streams differ in {phase}/{case}")
            if refusal:
                require(row["exit"] != 0 and not streams["stdout"], f"{phase} reached the program")
                error = streams["stderr"].lower()
                if phase == "bad-checksum":
                    actual = releases["selected"]["files"][key]["sha256"].encode()
                    require(b"checksum mismatch" in error and b"sha256:" + b"0" * 64 in error
                            and b"sha256:" + actual in error, "mise did not reject the deliberately damaged checksum")
                else:
                    require(PROGRAM.encode() in error and b"no such file or directory" in error,
                            "mise did not report the missing program after profile withdrawal")
            else:
                require(row["exit"] == (2 if case == "missing" else 0), f"wrong exit in {phase}/{case}")

    for phase in ("selected", "cold", "restored"):
        selected = records[phase]
        require(selected == records["selected"], f"guide bytes changed in {phase}")
        if reference is None:
            require(selected == records["oracle"], f"{phase} differs from executed #282 source")
    previous = records["previous"]
    if reference is not None:
        for phase in ("selected", "previous"):
            require(records[phase] == reference["records"][phase], f"{phase} differs from the two accepted host lanes")

    changed = []
    for index, (name, row) in enumerate(contract["cases"].items(), 1):
        case = f"case-{index:02d}"
        require(selected[case] == _golden_row(row["paired"]), f"#282 bytes differ for {name}")
        require(previous[case] == _golden_row(row["native"]), f"alpha.1 bytes differ for {name}")
        if selected[case] != previous[case]:
            changed.append(name)
    require(changed == result["different"] == DIFFERENCES, "alpha.1 differences changed")
    for phase, version in (("selected", "paired"), ("previous", "native")):
        require(records[phase]["selftest"] == _golden_row(contract["selftests"][version]), f"{phase} selftest bytes differ")
    for case in set(SMOKE) - {"selftest"}:
        require(records["selected"][case] == records["previous"][case], f"historical smoke behavior changed for {case}")
    return result


def _git(root, *args):
    return subprocess.check_output(["git", "-c", "core.fsmonitor=false", "-C", root, *args]).decode().strip()


def _cache_environment(root, stage, fixtures):
    stage.mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith(("MISE_", "CLAUDE_"))}
    env["PATH"] = os.pathsep.join(path for path in os.get_exec_path(env) if not (Path(path) / PROGRAM).is_file())
    env.update({"CLAUDE_PROJECT_DIR": str(fixtures), "MISE_DATA_DIR": str(stage / "data"),
                "MISE_STATE_DIR": str(stage / "state"), "MISE_CACHE_DIR": str(stage / "cache"),
                "MISE_CONFIG_DIR": str(stage / "config"), "MISE_GLOBAL_CONFIG_FILE": str(stage / "config.toml"),
                "MISE_SYSTEM_CONFIG_FILE": str(stage / "system.toml"), "MISE_TRUSTED_CONFIG_PATHS": str(root),
                "MISE_CEILING_PATHS": str(root.parent), "MISE_AUTO_INSTALL": "0", "MISE_YES": "1",
                "LC_ALL": "C", "PYTHONUTF8": "1", "PYTHONDONTWRITEBYTECODE": "1"})
    return env


def qualify_checkout(root, output, reference=None, *, selected=None, previous=None, oracle_path=None, golden_path=None):
    root, output = Path(root).resolve(), Path(output).resolve()
    if reference is not None:
        selected, previous = reference["releases"]["selected"], reference["releases"]["previous"]
        require(oracle_path is None, "retirement qualification executes only the two independent releases")
        if golden_path is None:
            golden_path = globals().get("FROZEN_GOLDEN")
    require(selected is not None and previous is not None and golden_path is not None,
            "qualification requires two releases and the pinned historical receipt")
    require(reference is not None or oracle_path is not None, "host qualification must execute the reviewed #282 source")
    check_upgrade(previous, selected)
    contract = load_contract(golden_path, oracle_path)
    require(root not in output.parents and output != root, "evidence output must be outside the Git checkout")
    start = _git(root, "status", "--porcelain", "--untracked-files=all")
    require(not start and _git(root, "rev-parse", "--show-toplevel") == str(root), "use a clean checkout root")
    revision, tree = _git(root, "rev-parse", "HEAD", "HEAD^{tree}").splitlines()
    profile, lock = root / PROFILE, root / LOCK
    config = profile.read_bytes()
    require(config == profile_bytes(selected) and profile.is_file() and not profile.is_symlink(), "wrong checked-out profile")
    guide = (root / DOC).read_bytes()
    command = guide_argv(guide)
    lock_present = os.path.lexists(lock)
    require(lock_present == (reference is None) and not os.path.lexists(root / "tools"), "wrong aggregate checkout state")
    if lock_present:
        require(lock.is_file() and not lock.is_symlink(), "aggregate lock must be a regular file")
    state = str(root / PROFILE)
    inputs = {PROFILE: digest(config), DOC: digest(guide)}
    if reference is not None:
        require((revision, tree, inputs) == (reference["revision"], reference["tree"], reference["inputs"]),
                "checkout differs from the frozen retirement candidate")

    output.mkdir(parents=True, exist_ok=True)
    fixtures = output / "transcripts"
    fixtures.mkdir()
    data = fixture_data(contract)
    for filename, raw in data.items():
        path = fixtures / filename
        path.write_bytes(raw)
        stamp = 1_600_000_300 if filename == "latest.jsonl" else 1_600_000_100
        os.utime(path, (stamp, stamp))
    (output / "alpha1-predecessor.json").write_bytes(_material(golden_path))
    system, arch = platform.system(), platform.machine()
    platform_key = _platform_key(system, arch)
    cases, records, installs = _cases(contract), {}, {}

    def run(argv, env, timeout=300):
        return subprocess.run(argv, cwd=root, env=env, capture_output=True, timeout=timeout)

    def measure(phase, argv, env, only_selftest=False):
        rows = {}
        for case, args in ({"selftest": SMOKE["selftest"]} if only_selftest else cases).items():
            args = [str(fixtures / arg) if arg in data else arg for arg in args]
            proc = run([*argv, *args], env)
            rows[case] = {"exit": proc.returncode}
            for stream in ("stdout", "stderr"):
                raw = getattr(proc, stream)
                (output / f"{phase}-{case}.{stream}").write_bytes(raw)
                rows[case][stream] = digest(raw)
        records[phase] = rows

    def install(phase, release, env):
        proc = run(["mise", "--quiet", "install", TOOL], env, timeout=600)
        require(proc.returncode == 0, f"{phase} install failed: {proc.stderr!r}")
        found = run(["mise", "--quiet", "which", PROGRAM], env)
        require(found.returncode == 0, f"{phase} cannot resolve the installed executable: {found.stderr!r}")
        executable = Path(os.fsdecode(found.stdout.strip())).resolve()
        require(Path(env["MISE_DATA_DIR"]).resolve() in executable.parents, f"{phase} executable did not use isolated data")
        asset = release["files"][platform_key]
        actual = digest(executable.read_bytes())
        require(actual == asset["binary"], f"{phase} installed executable digest differs")
        installs[phase] = {"sha256": asset["sha256"], "binary": actual}

    require(not os.path.lexists(root / "absent.jsonl"), "missing-path control must be absent")
    with tempfile.TemporaryDirectory(dir=output) as scratch:
        temp = Path(scratch)
        def environment(phase):
            return _cache_environment(root, temp / phase, fixtures)
        if oracle_path is not None:
            oracle = temp / "selfaudit.sh"
            oracle.write_bytes(_material(oracle_path))
            require(digest(oracle.read_bytes()) == ORACLE["sha256"], "staged oracle differs")
            measure("oracle", ["/bin/bash", str(oracle)], environment("oracle"))
        selected_env = environment("selected")
        install("selected", selected, selected_env)
        measure("selected", command, selected_env)

        # Keep the original tracked file modes and restore both even after a failed control.
        lock_bytes = lock.read_bytes() if lock_present else None
        mode = profile.stat().st_mode & 0o777
        try:
            if lock_present:
                lock.unlink()
            cold = {"aggregate_lock": os.path.lexists(lock), "tools": os.path.lexists(root / "tools")}
            require(not any(cold.values()), "aggregate is visible during cold qualification")

            cold_env = environment("cold")
            install("cold", selected, cold_env)
            measure("cold", command, cold_env)

            profile.write_bytes(profile_bytes(previous))
            previous_env = environment("previous")
            install("previous", previous, previous_env)
            measure("previous", command, previous_env)

            damaged, count = re.subn(rb'(checksum = "sha256:)[0-9a-f]{64}', lambda m: m[1] + b"0" * 64, config)
            require(count == len(PLATFORMS), "checksum controls did not target all platforms")
            profile.write_bytes(damaged)
            measure("bad-checksum", command, environment("bad-checksum") | {"MISE_AUTO_INSTALL": "1"}, True)

            profile.unlink()
            measure("withdrawn", command, environment("withdrawn") | {"MISE_OFFLINE": "1"}, True)

            profile.write_bytes(config)
            restored = environment("restored")
            install("restored", selected, restored)
            measure("restored", command, restored)
        finally:
            if lock_bytes is not None:
                lock.write_bytes(lock_bytes)
            profile.write_bytes(config)
            profile.chmod(mode)

    finish = _git(root, "status", "--porcelain", "--untracked-files=all")
    require(not finish and _git(root, "rev-parse", "HEAD", "HEAD^{tree}").splitlines() == [revision, tree],
            f"qualification did not restore {state} and the original Git state")
    payload = {
        "schema_version": 2, "revision": revision, "tree": tree, "inputs": inputs,
        "system": system, "arch": arch, "guide_argv": command, "clean_checkout": {"before": start, "after": finish},
        "releases": {"selected": selected, "previous": previous}, "oracle": ORACLE if oracle_path is not None else None,
        "golden_sha256": GOLDEN_SHA, "different": DIFFERENCES, "cold": cold, "installs": installs,
        "reference_sha256": digest(json.dumps(reference, sort_keys=True).encode()) if reference is not None else None,
        "fixtures": {name: digest(raw) for name, raw in data.items()}, "arguments": cases, "records": records,
    }
    verify_evidence(payload, output, reference)
    name = "result.json" if reference is None else "transcript-selfaudit-verified.json"
    save(output / name, payload)
    return payload


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bundle", type=Path)
    parser.add_argument("--reference", type=Path)
    args = parser.parse_args()
    if args.reference is not None:
        qualify_checkout(args.checkout, args.output, read(args.reference),
                         golden_path=args.bundle / "alpha1-predecessor.json" if args.bundle else None)
    else:
        require(args.bundle is not None, "host qualification requires --bundle")
        previous = args.bundle / "previous.json"
        require(digest(previous.read_bytes()) == ALPHA1_PIN, "wrong original #285 release pin")
        qualify_checkout(args.checkout, args.output, selected=read(args.bundle / "selected.json"),
                         previous=read(previous), oracle_path=args.bundle / "predecessor.sh",
                         golden_path=args.bundle / "alpha1-predecessor.json")

HOSTED_BUNDLE = {'selected': b'{\n  "source": "7e345d177807549933ef45cc110e65040cdedd3c",\n  "tag": "transcript-selfaudit-v0.1.0-alpha.2.pr.288",\n  "url": "https://github.com/the-omega-institute/trureturing-tools/releases/tag/transcript-selfaudit-v0.1.0-alpha.2.pr.288",\n  "files": {\n    "linux-x86_64": {\n      "name": "trureturing-transcript-selfaudit-linux-x86_64.tar.gz",\n      "sha256": "fff714de0689bbbbb14e89bc258db3baa8593d228e162efdf9331beae472b43f",\n      "binary": "267d7a8bd39ba6e50c8dd0af82fd06f0876f5b0a04f4bc0dd683d4a0e215b7a3",\n      "artifact": 16172028980,\n      "zip_digest": "sha256:30aa3ef1a99ad94da2142c71a55fbdee6116bf06ba4b6cb04aaa0082ed5574ce",\n      "proofs": 4,\n      "job": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48070939863/job/147493302208",\n      "url": "https://github.com/the-omega-institute/trureturing-tools/releases/download/transcript-selfaudit-v0.1.0-alpha.2.pr.288/trureturing-transcript-selfaudit-linux-x86_64.tar.gz"\n    },\n    "linux-aarch64": {\n      "name": "trureturing-transcript-selfaudit-linux-aarch64.tar.gz",\n      "sha256": "d136473cbad1515b86b2c68236177707e880422218478256b653ff4d6d248582",\n      "binary": "d04e83b73c5fce8b12829fb3368875b75848a7dd3b12bcf0cd637ea18061ea8c",\n      "artifact": 16172422977,\n      "zip_digest": "sha256:4e1888fe2b7997729915bc63701e7382c1ae57ef09586661dc9b40cd37f819e3",\n      "proofs": 0,\n      "job": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48070939863/job/147493301900",\n      "url": "https://github.com/the-omega-institute/trureturing-tools/releases/download/transcript-selfaudit-v0.1.0-alpha.2.pr.288/trureturing-transcript-selfaudit-linux-aarch64.tar.gz"\n    },\n    "macos-aarch64": {\n      "name": "trureturing-transcript-selfaudit-macos-aarch64.tar.gz",\n      "sha256": "90731e659463b5d0b1f0dcf9865586dbf374b185ce10c5af253f945c2c44fc3c",\n      "binary": "bc9991d4b5c9e2b12b4a8d794cf3a6fb87f84ca8e5c55f55a10f1722cb12c3af",\n      "artifact": 16171854561,\n      "zip_digest": "sha256:1c327f296f24f4a36a763ed9f557fb6e3e46d068bc3a09cf9bbe5c799da452c2",\n      "proofs": 4,\n      "job": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48070939863/job/147493302391",\n      "url": "https://github.com/the-omega-institute/trureturing-tools/releases/download/transcript-selfaudit-v0.1.0-alpha.2.pr.288/trureturing-transcript-selfaudit-macos-aarch64.tar.gz"\n    }\n  },\n  "build": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48070939863",\n  "repository": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48070939789"\n}\n', 'previous': b'{\n  "source": "605980cd15619608683f4926309512c1384cc727",\n  "tag": "transcript-selfaudit-v0.1.0-alpha.1.pr.285",\n  "url": "https://github.com/the-omega-institute/trureturing-tools/releases/tag/transcript-selfaudit-v0.1.0-alpha.1.pr.285",\n  "files": {\n    "linux-x86_64": {\n      "name": "trureturing-transcript-selfaudit-linux-x86_64.tar.gz",\n      "sha256": "52609a6ff4912b5e073df9c03303e2a22d9127adf00dc874b5f3f2ec3cd89382",\n      "binary": "3f4654f4efb66e99210e48815c61ee4d38422a422c9eb9ed733cb4bb32b615c4",\n      "artifact": 16168961619,\n      "zip_digest": "sha256:836d034fc90c43f90c387d19c7eca99124eb3730e19e319d12a097a94a59e68e",\n      "proofs": 4,\n      "job": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48063613363/job/147467783098",\n      "url": "https://github.com/the-omega-institute/trureturing-tools/releases/download/transcript-selfaudit-v0.1.0-alpha.1.pr.285/trureturing-transcript-selfaudit-linux-x86_64.tar.gz"\n    },\n    "linux-aarch64": {\n      "name": "trureturing-transcript-selfaudit-linux-aarch64.tar.gz",\n      "sha256": "91eca9d81b3dd99ab57939efdd9fafcd5f8f4a04a78c6f86c03fdbd5da7d68f5",\n      "binary": "1bc515bc05623a9627a90585267728cd05c800359cdfde9f14033049a67d76f4",\n      "artifact": 16169031396,\n      "zip_digest": "sha256:64b2ff7e2712a8f2c4d75daff208f29c82e56a4567e6a03c8c4309696c85d574",\n      "proofs": 0,\n      "job": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48063613363/job/147467782568",\n      "url": "https://github.com/the-omega-institute/trureturing-tools/releases/download/transcript-selfaudit-v0.1.0-alpha.1.pr.285/trureturing-transcript-selfaudit-linux-aarch64.tar.gz"\n    },\n    "macos-aarch64": {\n      "name": "trureturing-transcript-selfaudit-macos-aarch64.tar.gz",\n      "sha256": "1d3dfe9a3deb1a34102df86807e8258af5c560a9e891856d33e7788fae02c6b3",\n      "binary": "c5bb862bb7890ea96e42bf2ea74d05cd7ff9706d0503268a7fa3324ed1bdd651",\n      "artifact": 16168507907,\n      "zip_digest": "sha256:26df6e83a59d483527ed571781453c191db2c2541aba5a102624c6ee10c153ef",\n      "proofs": 4,\n      "job": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48063613363/job/147467783018",\n      "url": "https://github.com/the-omega-institute/trureturing-tools/releases/download/transcript-selfaudit-v0.1.0-alpha.1.pr.285/trureturing-transcript-selfaudit-macos-aarch64.tar.gz"\n    }\n  },\n  "build": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48063613363",\n  "repository": "https://github.com/the-omega-institute/trureturing-tools/actions/runs/48063612958"\n}\n', 'oracle': b'#!/bin/bash\n# \xe5\x99\xa8\xe5\xbe\x8b\xe2\x91\xa5/\xe2\x91\xa5\xe2\x80\xb4 \xe8\xbd\xac\xe5\xbd\x95\xe8\x87\xaa\xe5\xae\xa1:\xe4\xb8\x89\xe7\xa7\x8d\xe8\xbf\x9d\xe8\xa7\x84\xe5\xbd\xa2\n#   (i)  \xe5\xb0\xbe\xe9\x9a\x8f& \xe6\x97\xa0 wait          (ii) \xe5\xb7\xb2\xe7\x9f\xa5\xe9\x95\xbf\xe4\xbb\xbb\xe5\x8a\xa1\xe5\x89\x8d\xe5\x8f\xb0\xe8\xb7\x91\n#   (iii) \xe5\x8f\xa0\xe7\xac\xac\xe4\xba\x8c\xe6\x9d\xa1\xe7\xad\x89\xe5\xbe\x85\xe9\x80\x9a\xe9\x81\x93 \xe2\x80\x94\xe2\x80\x94 \xe5\xae\xbf\xe4\xb8\xbb\xe5\x90\x8e\xe5\x8f\xb0\xe4\xbd\x9c\xe4\xb8\x9a\xe5\xae\x8c\xe6\x88\x90\xe5\xbf\x85\xe5\xae\x9a\xe9\x80\x9a\xe7\x9f\xa5,\xe5\x86\x8d\xe7\xad\x89\xe4\xb8\x80\xe9\x81\x8d\xe5\x8d\xb3\xe5\xa4\x9a\xe4\xb8\x80\xe6\x9d\xa1\xe9\x80\x9a\xe9\x81\x93\n#\n# \xe4\xbf\x9d\xe8\xaf\x81\xe8\xbe\xb9\xe7\x95\x8c(\xe5\x8f\x8d\xe4\xbe\x8b\xe9\x9b\x86\xe5\x90\x88\xe4\xb8\xa4\xe7\xbb\xb4,\xe5\x86\x99\xe4\xb8\x8d\xe5\x87\xba\xe5\xb0\xb1\xe4\xb8\x8d\xe8\x83\xbd\xe7\x94\xa8\xe3\x80\x8c\xe4\xbf\x9d\xe8\xaf\x81\xe3\x80\x8d\xe4\xba\x8c\xe5\xad\x97):\n#   \xe2\x91\xa0 \xe7\xbb\x95\xe8\xbf\x87\xe6\xa3\x80\xe6\x9f\xa5:\xe9\x9d\x9e sleep \xe7\x9a\x84\xe5\xbb\xb6\xe6\x97\xb6(read -t\xe3\x80\x81python time.sleep\xe3\x80\x81\xe6\x97\xa0 sleep \xe7\x9a\x84\xe5\xbf\x99\xe7\xad\x89 until)\xe3\x80\x81\n#      \xe4\xbb\xbb\xe5\x8a\xa1\xe8\xb7\xaf\xe5\xbe\x84\xe7\xbb\x8f\xe5\x8f\x98\xe9\x87\x8f\xe9\x97\xb4\xe6\x8e\xa5(f=$T; cat "$f")\xe3\x80\x81\xe9\x9d\x9e Bash \xe8\xbd\xbd\xe4\xbd\x93\xe3\x80\x81\xe5\xae\xbf\xe4\xb8\xbb\xe6\x8d\xa2\xe8\xbe\x93\xe5\x87\xba\xe7\x9b\xae\xe5\xbd\x95\xe5\xb8\x83\xe5\xb1\x80\xe3\x80\x82\n#   \xe2\x91\xa1 \xe6\xa3\x80\xe6\x9f\xa5\xe6\x9c\xac\xe8\xba\xab\xe8\xa2\xab\xe8\xb7\xb3\xe8\xbf\x87:**\xe6\x9c\xac\xe5\x99\xa8\xe4\xb8\x8d\xe5\x9c\xa8\xe4\xbb\xbb\xe4\xbd\x95\xe9\x97\xa8\xe4\xb8\x8a**\xe2\x80\x94\xe2\x80\x94CI \xe7\x9c\x8b\xe4\xb8\x8d\xe5\x88\xb0\xe4\xbc\x9a\xe8\xaf\x9d\xe8\xbd\xac\xe5\xbd\x95,\xe6\x95\x85\xe5\xae\x83\xe7\xbb\x93\xe6\x9e\x84\xe4\xb8\x8a\xe5\x8f\xaa\xe8\x83\xbd\xe6\x98\xaf\n#      \xe8\x87\xaa\xe5\xae\xa1\xe5\x99\xa8,\xe7\x94\xb1\xe3\x80\x8c\xe6\xaf\x8f\xe6\xac\xa1\xe5\x8f\x8d\xe6\x80\x9d\xe8\xb7\x91\xe4\xb8\x80\xe9\x81\x8d\xe3\x80\x8d\xe8\xbf\x99\xe6\x9d\xa1\xe7\xba\xaa\xe5\xbe\x8b\xe9\xa9\xb1\xe5\x8a\xa8;\xe4\xb8\x8d\xe8\xb7\x91\xe5\x8d\xb3\xe7\xad\x89\xe4\xba\x8e\xe4\xb8\x8d\xe5\xad\x98\xe5\x9c\xa8\xe3\x80\x82\n#      \xe8\xbd\xac\xe5\xbd\x95\xe8\xa7\xa3\xe6\x9e\x90\xe5\xa4\xb1\xe8\xb4\xa5\xe5\xb7\xb2 fail-closed(exit 2),\xe4\xb8\x8d\xe5\x86\x8d\xe6\x8a\x8a\xe5\xb4\xa9\xe6\xba\x83\xe8\xaf\xbb\xe6\x88\x90\xe3\x80\x8c0 \xe5\x91\xbd\xe4\xb8\xad\xe3\x80\x8d\xe3\x80\x82\n# \xe7\x94\xa8\xe6\xb3\x95: selfaudit.sh [transcript.jsonl] [N_recent]   \xe7\xbc\xba\xe7\x9c\x81=\xe6\x9c\x80\xe6\x96\xb0\xe4\xbc\x9a\xe8\xaf\x9d/\xe5\x85\xa8\xe9\x87\x8f\n#       selfaudit.sh --selftest                      \xe8\xb7\x91\xe5\x8c\xb9\xe9\x85\x8d\xe5\x99\xa8\xe7\x9a\x84\xe9\x98\xb3\xe6\x80\xa7/\xe9\x98\xb4\xe6\x80\xa7\xe5\xaf\xb9\xe7\x85\xa7\nset -u\nif [ "${1:-}" = "--selftest" ]; then T=--selftest; N=0; else\n  # \xe8\xbd\xac\xe5\xbd\x95\xe4\xbd\x8f\xe5\x9c\xa8**\xe4\xb8\xbb\xe6\xa3\x80\xe5\x87\xba**\xe7\x9a\x84\xe9\xa1\xb9\xe7\x9b\xae\xe7\x9b\xae\xe5\xbd\x95\xe4\xb8\x8b\xe3\x80\x82\xe4\xbb\x8e worktree \xe9\x87\x8c\xe8\xb7\x91\xe6\x97\xb6 --show-toplevel \xe7\xbb\x99\xe7\x9a\x84\xe6\x98\xaf worktree\n  # \xe8\xb7\xaf\xe5\xbe\x84,\xe6\x8e\xa8\xe5\x87\xba\xe7\x9a\x84\xe7\x9b\xae\xe5\xbd\x95\xe4\xb8\x8d\xe5\xad\x98\xe5\x9c\xa8(2026-09-05 \xe5\xae\x9e\xe6\xb5\x8b),\xe6\x95\x85\xe7\x94\xa8 --git-common-dir \xe5\xae\x9a\xe4\xbd\x8d\xe4\xb8\xbb\xe6\xa3\x80\xe5\x87\xba\xe3\x80\x82\n  if [ -z "${CLAUDE_PROJECT_DIR:-}" ]; then\n    common="$(git rev-parse --path-format=absolute --git-common-dir 2>/dev/null)" || common=""\n    root="${common%/.git}"\n    [ -n "$root" ] && CLAUDE_PROJECT_DIR="$HOME/.claude/projects/$(printf \'%s\' "$root" | sed \'s|/|-|g\')"\n  fi\n  # \xe6\x98\xbe\xe5\xbc\x8f\xe4\xbc\xa0\xe5\x85\xa5\xe7\x9a\x84\xe8\xbd\xac\xe5\xbd\x95\xe8\xb7\xaf\xe5\xbe\x84\xe4\xbc\x98\xe5\x85\x88(#5832:\xe6\xad\xa4\xe5\x89\x8d\xe6\x81\x92\xe5\x8f\x96\xe6\x9c\x80\xe6\x96\xb0\xe4\xbc\x9a\xe8\xaf\x9d,\xe5\xa4\x9a\xe4\xbc\x9a\xe8\xaf\x9d\xe6\x9c\xba\xe4\xb8\x8a\xe4\xbc\x9a\xe5\xae\xa1\xe5\x88\xb0\xe5\x88\xab\xe4\xba\xba\xe7\x9a\x84\xe8\xbd\xac\xe5\xbd\x95);\n  # \xe4\xbc\xa0\xe4\xba\x86\xe5\x8d\xb4\xe4\xb8\x8d\xe5\xad\x98\xe5\x9c\xa8\xe5\x8d\xb3\xe7\xba\xa2,\xe4\xb8\x8d\xe5\x9b\x9e\xe9\x80\x80\xe2\x80\x94\xe2\x80\x94\xe5\x9b\x9e\xe9\x80\x80\xe4\xbc\x9a\xe6\x8a\x8a\xe3\x80\x8c\xe6\x88\x91\xe4\xbc\xa0\xe9\x94\x99\xe4\xba\x86\xe3\x80\x8d\xe8\xaf\xbb\xe6\x88\x90\xe3\x80\x8c\xe5\x88\xab\xe4\xba\xba\xe7\x9a\x84 0 \xe5\x91\xbd\xe4\xb8\xad\xe3\x80\x8d\xe3\x80\x82\n  if [ -n "${1:-}" ]; then\n    T="$1"\n    if [ ! -f "$T" ]; then\n      echo "SELFAUDIT_TRANSCRIPT_NOT_FOUND path=$T" >&2\n      exit 2\n    fi\n  else\n    T="$(ls -t "${CLAUDE_PROJECT_DIR:-/nonexistent}"/*.jsonl 2>/dev/null | head -1)"\n  fi\n  # fail-closed:\xe6\x89\xbe\xe4\xb8\x8d\xe5\x88\xb0\xe8\xbd\xac\xe5\xbd\x95\xe5\xb0\xb1\xe7\xba\xa2,\xe4\xb8\x8d\xe5\xbe\x97\xe8\xae\xa9\xe4\xb8\x80\xe6\xac\xa1\xe5\xb4\xa9\xe6\xba\x83\xe8\xa2\xab\xe8\xaf\xbb\xe6\x88\x90\xe3\x80\x8c0 \xe5\x91\xbd\xe4\xb8\xad\xe3\x80\x8d\xe3\x80\x82\n  if [ -z "$T" ]; then\n    echo "SELFAUDIT_TRANSCRIPT_NOT_FOUND dir=${CLAUDE_PROJECT_DIR:-<\xe6\x9c\xaa\xe8\xa7\xa3\xe6\x9e\x90>}" >&2\n    exit 2\n  fi\n  N="${2:-0}"\nfi\npython3 - "$T" "$N" <<\'PY\'\nimport json,re,sys\npath,n=sys.argv[1],int(sys.argv[2])\n\n# ---- \xe5\x94\xaf\xe4\xb8\x80\xe7\x9c\x9f\xe6\xba\x90:\xe4\xb8\x89\xe7\xa7\x8d\xe8\xbf\x9d\xe8\xa7\x84\xe5\xbd\xa2\xe7\x9a\x84\xe5\x88\xa4\xe6\x8d\xae ------------------------------------------\nLONG=r\'(^|;|&&|\\|\\s*)\\s*(bash [^\\n]*(land\\.sh|run-codex-worker\\.sh)\'\\\n     r\'|make (lean|gate|ingest|cover|deposit|emit|test)\\b\'\\\n     r\'|dotnet test(?![^\\n;|&]*--help))\'\nPROGRAM = r\'(?:[^\\s;|&]*/)?trureturing-nyx-broker\'\nORACLE_LONG = (\n    r\'(?:^|[\\n;|&]|\\$\\()\\s*\'\n    r\'(?:(?:[^\\s;|&]*/)?mise\\s+(?:(?:-q|--quiet|-C\\s+\\S+|--cd\\s+\\S+)\\s+)*\'\n    r\'exec\\s+http:trureturing-nyx-broker\\s+--\\s+\' + PROGRAM + r\'\\s+ask\'\n    r\'|\' + PROGRAM + r\'\\s+ask\'\n    r\'|(?:[^\\s;|&]*/)?python3\\s+(?:-[BEIObsSuvx]+\\s+)*(?:--\\s+)?\'\n    r\'(?:[^\\s;|&]*/)?(?:nyx\\.py\\s+ask|run-oracle-worker\\.py))\'\n    r\'(?=[\\s;|&)]|$)(?![^\\n;|&]*(?<!\\S)(?:--help|-h)(?=[\\s;|&)]|$))\'\n)\n\ndef normalize(cmd, quoted=None):\n    """\xe5\x89\xa5 heredoc \xe4\xbd\x93\xe4\xb8\x8e\xe5\xbc\x95\xe5\x8f\xb7\xe5\x86\x85\xe7\x9a\x84\xe5\x91\xbd\xe4\xbb\xa4\xe5\x88\x86\xe9\x9a\x94\xe7\xac\xa6\xe3\x80\x82"""\n    b=re.sub(r"<<\'?([A-Z]+)\'?.*?\\n\\1(\\n|$)",\'\',cmd,flags=re.S)\n    return re.sub(r"\'[^\']*\'|\\"(?:[^\\"\\\\]|\\\\.)*\\"", quoted or \' \', b)\n\ndef oracle_literal(match):\n    value = match[0][1:-1]\n    return value if value in (\'-h\', \'--help\') else \'_quoted_\'\n\n# \xe5\x99\xa8\xe5\xbe\x8b\xe2\x91\xa5\xe2\x80\xb4:\xe5\xae\xbf\xe4\xb8\xbb\xe7\x9a\x84\xe5\x90\x8e\xe5\x8f\xb0\xe4\xbd\x9c\xe4\xb8\x9a**\xe5\xae\x8c\xe6\x88\x90\xe6\x97\xb6\xe5\xbf\x85\xe5\xae\x9a\xe9\x80\x9a\xe7\x9f\xa5**,\xe6\x95\x85\xe4\xbb\xbb\xe4\xbd\x95\xe9\x92\x88\xe5\xaf\xb9\xe3\x80\x8c\xe5\xae\xbf\xe4\xb8\xbb\xe4\xbb\xbb\xe5\x8a\xa1\xe8\xbe\x93\xe5\x87\xba\xe8\xb7\xaf\xe5\xbe\x84\xe3\x80\x8d\xe7\x9a\x84\n# \xe7\xad\x89\xe5\xbe\x85\xe9\x83\xbd\xe6\x98\xaf\xe7\xac\xac\xe4\xba\x8c\xe6\x9d\xa1\xe9\x80\x9a\xe9\x81\x93\xe3\x80\x82\xe5\x88\x86\xe7\x95\x8c\xe5\xbf\x85\xe9\xa1\xbb\xe7\xb2\xbe\xe7\xa1\xae,\xe5\x90\xa6\xe5\x88\x99\xe6\x8a\x8a\xe3\x80\x8c\xe6\xb6\x88\xe8\xb4\xb9\xe4\xba\xa7\xe7\x89\xa9\xe3\x80\x8d\xe8\xaf\xaf\xe5\x88\xa4\xe4\xb8\xba\xe3\x80\x8c\xe7\xad\x89\xe5\xbe\x85\xe3\x80\x8d:\n#   \xe6\x94\xbe\xe8\xa1\x8c \xe6\x94\xb6\xe5\x88\xb0\xe9\x80\x9a\xe7\x9f\xa5\xe5\x90\x8e\xe5\x8d\x95\xe6\xac\xa1 cat \xe8\xaf\xa5\xe6\x96\x87\xe4\xbb\xb6(\xe6\x97\xa0 sleep)\n#   \xe6\x94\xbe\xe8\xa1\x8c \xe5\x8f\xaa\xe6\x9c\x89 sleep \xe8\x80\x8c\xe4\xb8\x8d\xe7\xa2\xb0\xe4\xbb\xbb\xe5\x8a\xa1\xe8\xb7\xaf\xe5\xbe\x84(\xe5\x8f\xaf\xe8\x83\xbd\xe6\x98\xaf\xe5\x99\xa8\xe5\xbe\x8b\xe2\x91\xa5\xe2\x80\xb2 \xe5\x85\x81\xe8\xae\xb8\xe7\x9a\x84\xe5\xa4\x96\xe9\x83\xa8\xe8\xbd\xae\xe8\xaf\xa2)\n#   \xe6\x94\xbe\xe8\xa1\x8c \xe5\x88\x9b\xe5\xbb\xba\xe8\xaf\xa5\xe5\x90\x8e\xe5\x8f\xb0\xe4\xbd\x9c\xe4\xb8\x9a\xe7\x9a\x84\xe9\x82\xa3\xe6\xac\xa1\xe8\xb0\x83\xe7\x94\xa8(\xe5\x87\xba\xe7\x8e\xb0\xe8\xb7\xaf\xe5\xbe\x84\xe4\xbd\x86\xe6\x97\xa0 sleep)\nTASKPATH=r\'/tasks/[A-Za-z0-9_]+\\.output\'\nSLEEP   =r\'(^|;|&&|\\|\\||\\bdo\\b|\\bthen\\b)\\s*sleep\\s\'\n\ndef judge(cmd,bg):\n    """\xe2\x86\x92 (\xe8\xbf\x9d\xe8\xa7\x84i, \xe8\xbf\x9d\xe8\xa7\x84ii, \xe8\xbf\x9d\xe8\xa7\x84iii)\xe3\x80\x82\xe6\x89\x80\xe6\x9c\x89\xe6\xb6\x88\xe8\xb4\xb9\xe8\x80\x85\xe5\x85\xb1\xe7\x94\xa8\xe6\xad\xa4\xe5\x87\xbd\xe6\x95\xb0,\xe8\x87\xaa\xe6\xb5\x8b\xe4\xba\xa6\xe7\x84\xb6\xe3\x80\x82"""\n    b=normalize(cmd)\n    viol_i   = any(re.search(r\'&\\s*$\',ln) for ln in b.split(\'\\n\')) and \'wait\' not in b\n    viol_ii  = (not bg) and bool(re.search(LONG,b) or re.search(ORACLE_LONG, normalize(cmd, oracle_literal)))\n    viol_iii = bool(re.search(SLEEP,b)) and bool(re.search(TASKPATH,b))\n    return viol_i, viol_ii, viol_iii\n# -------------------------------------------------------------------------\n\nif path==\'--selftest\':\n    # \xe9\x98\xb3\xe6\x80\xa7\xe5\xaf\xb9\xe7\x85\xa7\xe4\xb8\x8e\xe9\x98\xb4\xe6\x80\xa7\xe5\xaf\xb9\xe7\x85\xa7\xe9\x92\x89\xe5\x9c\xa8\xe4\xb8\x80\xe5\xa4\x84:\xe6\x94\xb6\xe7\xb4\xa7\xe5\x8c\xb9\xe9\x85\x8d\xe5\x99\xa8\xe4\xb8\x8e\xe3\x80\x8c\xe9\x99\x8d\xe7\xba\xa7\xe6\xa3\x80\xe6\xb5\x8b\xe3\x80\x8d\xe5\x9c\xa8\xe6\xad\xa4\xe5\x8f\xaf\xe5\x88\x86\xe8\xbe\xa8(\xe7\xac\xac20\xe6\x9d\xa1\xe7\xba\xa2\xe7\xba\xbf)\xe3\x80\x82\n    CASES=[\n      ("\xe7\x9c\x9fii \xe5\x89\x8d\xe5\x8f\xb0\xe9\x95\xbf\xe4\xbb\xbb\xe5\x8a\xa1",      "make lean-report > x.log",             False, (False,True,False)),\n      ("\xe7\x9c\x9fii \xe5\x89\x8d\xe5\x8f\xb0 dotnet test","cd t && dotnet test proj.csproj",      False, (False,True,False)),\n      ("\xe7\x9c\x9fi  \xe5\xb0\xbe\xe9\x9a\x8f&\xe6\x97\xa0wait",     "bash seat.sh dispatch a b > x.log &",   False, (True,False,False)),\n      ("\xe5\x90\x88\xe6\xb3\x95 &+wait",          "for x in 1 2; do run $x & done; wait",  False, (False,False,False)),\n      ("\xe8\xb4\x9f \xe5\x90\x8e\xe5\x8f\xb0\xe9\x95\xbf\xe4\xbb\xbb\xe5\x8a\xa1",        "make lean-report > x.log",             True,  (False,False,False)),\n      ("\xe8\xb4\x9f \xe5\xbc\x95\xe5\x8f\xb7\xe5\x86\x85(grep\xe6\xa8\xa1\xe5\xbc\x8f)",  "grep -n \'x\\\\|make lean\' ci.yml",        False, (False,False,False)),\n      ("\xe8\xb4\x9f \xe5\xbc\x95\xe5\x8f\xb7\xe5\x86\x85(\xe5\x91\xbd\xe4\xbb\xa4\xe4\xbd\x8d\xe7\xbd\xae)",  \'echo "step 1; make lean; step 2"\',      False, (False,False,False)),\n      ("\xe7\x9c\x9fii \xe5\x89\x8d\xe5\x8f\xb0 oracle \xe6\x8f\x90\xe9\x97\xae", "python3 tools/scripts/agent/nyx/nyx.py ask b.md a.txt", False, (False,True,False)),\n      ("\xe8\xb4\x9f --help \xe4\xb8\x8d\xe6\x98\xaf\xe9\x95\xbf\xe4\xbb\xbb\xe5\x8a\xa1",   "python3 tools/scripts/agent/nyx/nyx.py ask --help 2>&1 | head -3", False, (False,False,False)),\n      ("\xe7\x9c\x9fii \xe5\x89\x8d\xe5\x8f\xb0\xe5\x8e\x86\xe5\x8f\xb2 worker", "python3 -u /run/run-oracle-worker.py input", False, (False,True,False)),\n      ("\xe7\x9c\x9fii \xe5\x89\x8d\xe5\x8f\xb0 mise broker", \'cd "main checkout" && mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask "brief file" "result file" > log\', False, (False,True,False)),\n      ("\xe7\x9c\x9fii \xe5\x89\x8d\xe5\x8f\xb0 native broker", \'/installed/trureturing-nyx-broker ask brief out\', False, (False,True,False)),\n      ("\xe8\xb4\x9f mise \xe5\x90\x8e\xe5\x8f\xb0\xe4\xbb\xbb\xe5\x8a\xa1", "mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask b a", True, (False,False,False)),\n      ("\xe8\xb4\x9f mise broker \xe5\xb8\xae\xe5\x8a\xa9", "mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask \'--help\' 2>&1 | head", False, (False,False,False)),\n      ("\xe8\xb4\x9f mise broker pools", "mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker pools", False, (False,False,False)),\n      ("\xe8\xb4\x9f broker \xe5\x8f\xaa\xe6\x98\xaf\xe5\x8f\x82\xe6\x95\xb0", "mise --quiet exec http:trureturing-nyx-broker -- echo trureturing-nyx-broker ask b a", False, (False,False,False)),\n      ("\xe8\xb4\x9f \xe5\x8e\x86\xe5\x8f\xb2 broker \xe5\x8f\xaa\xe6\x98\xaf\xe5\x8f\x82\xe6\x95\xb0", "python3 wrapper.py tools/scripts/agent/nyx/nyx.py ask b a", False, (False,False,False)),\n      ("\xe8\xb4\x9f \xe5\xbc\x95\xe5\x8f\xb7\xe5\x86\x85 mise \xe5\x91\xbd\xe4\xbb\xa4", "echo \'mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask b a\'", False, (False,False,False)),\n      ("\xe8\xb4\x9f \xe5\xbc\x95\xe5\x8f\xb7\xe5\x86\x85(py -c\xe4\xbd\x93)",   \'python3 -c "x=1; make test"\',           False, (False,False,False)),\n      # ---- (iii) \xe5\x8f\xa0\xe7\xac\xac\xe4\xba\x8c\xe6\x9d\xa1\xe7\xad\x89\xe5\xbe\x85\xe9\x80\x9a\xe9\x81\x93:\xe9\x98\xb3\xe6\x80\xa7 ----\n      ("\xe7\x9c\x9fiii sleep \xe5\x90\x8e\xe8\xaf\xbb\xe4\xbb\xbb\xe5\x8a\xa1\xe8\xbe\x93\xe5\x87\xba", "sleep 90; cat /tmp/p/tasks/babc.output",              False, (False,False,True)),\n      ("\xe7\x9c\x9fiii until \xe8\xbd\xae\xe8\xaf\xa2\xe4\xbb\xbb\xe5\x8a\xa1\xe8\xbe\x93\xe5\x87\xba", "until [ -s /tmp/p/tasks/bq.output ]; do sleep 5; done", False, (False,False,True)),\n      # ---- (iii) \xe9\x98\xb4\xe6\x80\xa7\xe5\xaf\xb9\xe7\x85\xa7:\xe4\xb8\x89\xe6\x9d\xa1\xe5\x88\x86\xe7\x95\x8c\xe5\x90\x84\xe9\x92\x89\xe4\xb8\x80\xe6\x9d\xa1,\xe6\x94\xb6\xe7\xb4\xa7\xe8\xbf\x87\xe5\xa4\xb4\xe4\xbc\x9a\xe5\x9c\xa8\xe6\xad\xa4\xe5\x8f\x98\xe7\xba\xa2 ----\n      ("\xe8\xb4\x9fiii \xe9\x80\x9a\xe7\x9f\xa5\xe5\x90\x8e\xe5\x8d\x95\xe6\xac\xa1\xe8\xaf\xbb",      "cat /tmp/p/tasks/babc.output",                        False, (False,False,False)),\n      ("\xe8\xb4\x9fiii \xe5\x8f\xaasleep\xe4\xb8\x8d\xe7\xa2\xb0\xe4\xbb\xbb\xe5\x8a\xa1",   "sleep 300; gh pr view 123",                           False, (False,False,False)),\n      ("\xe8\xb4\x9fiii \xe5\x88\x9b\xe5\xbb\xba\xe5\x90\x8e\xe5\x8f\xb0\xe4\xbd\x9c\xe4\xb8\x9a",      "make lean-report > /tmp/p/tasks/b.output",            True,  (False,False,False)),\n    ]\n    bad=0\n    for name,cmd,bg,exp in CASES:\n        got=judge(cmd,bg); ok=(got==exp); bad+=0 if ok else 1\n        print(f"  {\'ok  \' if ok else \'FAIL\'} {name:22s} exp={exp} got={got}")\n    print(f"SELFTEST_{\'PASS\' if not bad else \'FAIL\'} cases={len(CASES)} failed={bad}")\n    sys.exit(1 if bad else 0)\n\ncmds=[]; taskouts=[]\nfor line in open(path):\n    try: d=json.loads(line)\n    except: continue\n    for c in ((d.get(\'message\') or {}).get(\'content\') or []):\n        if not (isinstance(c,dict) and c.get(\'type\')==\'tool_use\'): continue\n        if c.get(\'name\')==\'Bash\':\n            cmds.append((c[\'input\'].get(\'command\',\'\'), c[\'input\'].get(\'run_in_background\',False)))\n        elif c.get(\'name\')==\'TaskOutput\':\n            taskouts.append(c.get(\'input\') or {})\nif n: cmds=cmds[-n:]; taskouts=taskouts[-n:]\n\namp=fg=legal=stack=0\nfor i,(cmd,bg) in enumerate(cmds):\n    if \'selfaudit\' in cmd: continue      # \xe5\x99\xa8\xe4\xb8\x8d\xe5\xae\xa1\xe8\x87\xaa\xe5\xb7\xb1\xe7\x9a\x84\xe8\xb0\x83\xe7\x94\xa8\xe4\xb8\x8e\xe6\xba\x90\xe7\xa0\x81\n    vi,vii,viii=judge(cmd,bg)\n    if vi: amp+=1;  print(f"[i   #{i}] {cmd[:140]}", file=sys.stderr)\n    elif any(re.search(r\'&\\s*$\',ln) for ln in normalize(cmd).split(\'\\n\')): legal+=1\n    if vii: fg+=1;  print(f"[ii  #{i}] {cmd[:140]}", file=sys.stderr)\n    if viii: stack+=1; print(f"[iii #{i}] {cmd[:140]}", file=sys.stderr)\n# (iii-a) \xe5\xae\xbf\xe4\xb8\xbb\xe7\x9a\x84\xe9\x98\xbb\xe5\xa1\x9e\xe5\xbc\x8f\xe4\xbb\xbb\xe5\x8a\xa1\xe8\xaf\xbb\xe5\x8f\x96:\xe4\xb8\x8e sleep \xe8\xbd\xae\xe8\xaf\xa2\xe5\x90\x8c\xe7\xbd\xaa,\xe8\xbd\xbd\xe4\xbd\x93\xe4\xb8\x8d\xe5\x90\x8c\xe6\x95\x85\xe5\x8d\x95\xe7\x8b\xac\xe8\xae\xa1\xe3\x80\x82\nfor i,inp in enumerate(taskouts):\n    if inp.get(\'block\') is True:\n        stack+=1\n        print(f"[iii-a #{i}] TaskOutput block=true", file=sys.stderr)\nprint(f"bash_calls={len(cmds)} viol_i_amp_no_wait={amp} legal_amp_with_wait={legal} "\n      f"viol_ii_foreground_long={fg} viol_iii_extra_wait_channel={stack}")\nPY\n', 'golden': b'{\n  "source": "605980cd15619608683f4926309512c1384cc727",\n  "tag": "transcript-selfaudit-v0.1.0-alpha.1.pr.285",\n  "prior_script": "cef25e4a4eb2c3706f4b5abc0b3e08fa42581757df4395dc0b43b9e29c144b1a",\n  "prior_archive": "aab2097f7189cc32db873d818a719a4185ab9660e1a9d3f06b504bc95fad7ada",\n  "binary": "c5bb862bb7890ea96e42bf2ea74d05cd7ff9706d0503268a7fa3324ed1bdd651",\n  "cases": {\n    "\\u771fii \\u524d\\u53f0\\u957f\\u4efb\\u52a1": {\n      "command": "make lean-report > x.log",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] make lean-report > x.log\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] make lean-report > x.log\\n"\n      }\n    },\n    "\\u771fii \\u524d\\u53f0 dotnet test": {\n      "command": "cd t && dotnet test proj.csproj",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] cd t && dotnet test proj.csproj\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] cd t && dotnet test proj.csproj\\n"\n      }\n    },\n    "\\u771fi  \\u5c3e\\u968f&\\u65e0wait": {\n      "command": "bash seat.sh dispatch a b > x.log &",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=1 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[i   #0] bash seat.sh dispatch a b > x.log &\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=1 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[i   #0] bash seat.sh dispatch a b > x.log &\\n"\n      }\n    },\n    "\\u5408\\u6cd5 &+wait": {\n      "command": "for x in 1 2; do run $x & done; wait",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u540e\\u53f0\\u957f\\u4efb\\u52a1": {\n      "command": "make lean-report > x.log",\n      "background": true,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u5f15\\u53f7\\u5185(grep\\u6a21\\u5f0f)": {\n      "command": "grep -n \'x\\\\|make lean\' ci.yml",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u5f15\\u53f7\\u5185(\\u547d\\u4ee4\\u4f4d\\u7f6e)": {\n      "command": "echo \\"step 1; make lean; step 2\\"",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u771fii \\u524d\\u53f0 oracle \\u63d0\\u95ee": {\n      "command": "python3 tools/scripts/agent/nyx/nyx.py ask b.md a.txt",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 tools/scripts/agent/nyx/nyx.py ask b.md a.txt\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 tools/scripts/agent/nyx/nyx.py ask b.md a.txt\\n"\n      }\n    },\n    "\\u8d1f --help \\u4e0d\\u662f\\u957f\\u4efb\\u52a1": {\n      "command": "python3 tools/scripts/agent/nyx/nyx.py ask --help 2>&1 | head -3",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u771fii \\u524d\\u53f0\\u5386\\u53f2 worker": {\n      "command": "python3 -u /run/run-oracle-worker.py input",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 -u /run/run-oracle-worker.py input\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 -u /run/run-oracle-worker.py input\\n"\n      }\n    },\n    "\\u771fii \\u524d\\u53f0 mise broker": {\n      "command": "cd \\"main checkout\\" && mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask \\"brief file\\" \\"result file\\" > log",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] cd \\"main checkout\\" && mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask \\"brief file\\" \\"result file\\" > log\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u771fii \\u524d\\u53f0 native broker": {\n      "command": "/installed/trureturing-nyx-broker ask brief out",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] /installed/trureturing-nyx-broker ask brief out\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f mise \\u540e\\u53f0\\u4efb\\u52a1": {\n      "command": "mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask b a",\n      "background": true,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f mise broker \\u5e2e\\u52a9": {\n      "command": "mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask \'--help\' 2>&1 | head",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f mise broker pools": {\n      "command": "mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker pools",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f broker \\u53ea\\u662f\\u53c2\\u6570": {\n      "command": "mise --quiet exec http:trureturing-nyx-broker -- echo trureturing-nyx-broker ask b a",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u5386\\u53f2 broker \\u53ea\\u662f\\u53c2\\u6570": {\n      "command": "python3 wrapper.py tools/scripts/agent/nyx/nyx.py ask b a",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 wrapper.py tools/scripts/agent/nyx/nyx.py ask b a\\n"\n      }\n    },\n    "\\u8d1f \\u5f15\\u53f7\\u5185 mise \\u547d\\u4ee4": {\n      "command": "echo \'mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask b a\'",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u5f15\\u53f7\\u5185(py -c\\u4f53)": {\n      "command": "python3 -c \\"x=1; make test\\"",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u771fiii sleep \\u540e\\u8bfb\\u4efb\\u52a1\\u8f93\\u51fa": {\n      "command": "sleep 90; cat /tmp/p/tasks/babc.output",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=1\\n",\n        "stderr": "[iii #0] sleep 90; cat /tmp/p/tasks/babc.output\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=1\\n",\n        "stderr": "[iii #0] sleep 90; cat /tmp/p/tasks/babc.output\\n"\n      }\n    },\n    "\\u771fiii until \\u8f6e\\u8be2\\u4efb\\u52a1\\u8f93\\u51fa": {\n      "command": "until [ -s /tmp/p/tasks/bq.output ]; do sleep 5; done",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=1\\n",\n        "stderr": "[iii #0] until [ -s /tmp/p/tasks/bq.output ]; do sleep 5; done\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=1\\n",\n        "stderr": "[iii #0] until [ -s /tmp/p/tasks/bq.output ]; do sleep 5; done\\n"\n      }\n    },\n    "\\u8d1fiii \\u901a\\u77e5\\u540e\\u5355\\u6b21\\u8bfb": {\n      "command": "cat /tmp/p/tasks/babc.output",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1fiii \\u53easleep\\u4e0d\\u78b0\\u4efb\\u52a1": {\n      "command": "sleep 300; gh pr view 123",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1fiii \\u521b\\u5efa\\u540e\\u53f0\\u4f5c\\u4e1a": {\n      "command": "make lean-report > /tmp/p/tasks/b.output",\n      "background": true,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    }\n  },\n  "different": [\n    "\\u771fii \\u524d\\u53f0 mise broker",\n    "\\u771fii \\u524d\\u53f0 native broker",\n    "\\u8d1f \\u5386\\u53f2 broker \\u53ea\\u662f\\u53c2\\u6570"\n  ],\n  "selftests": {\n    "paired": {\n      "exit": 0,\n      "stdout": "  ok   \\u771fii \\u524d\\u53f0\\u957f\\u4efb\\u52a1              exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fii \\u524d\\u53f0 dotnet test     exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fi  \\u5c3e\\u968f&\\u65e0wait           exp=(True, False, False) got=(True, False, False)\\n  ok   \\u5408\\u6cd5 &+wait              exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u540e\\u53f0\\u957f\\u4efb\\u52a1                exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(grep\\u6a21\\u5f0f)          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(\\u547d\\u4ee4\\u4f4d\\u7f6e)            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fii \\u524d\\u53f0 oracle \\u63d0\\u95ee       exp=(False, True, False) got=(False, True, False)\\n  ok   \\u8d1f --help \\u4e0d\\u662f\\u957f\\u4efb\\u52a1         exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fii \\u524d\\u53f0\\u5386\\u53f2 worker        exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fii \\u524d\\u53f0 mise broker     exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fii \\u524d\\u53f0 native broker   exp=(False, True, False) got=(False, True, False)\\n  ok   \\u8d1f mise \\u540e\\u53f0\\u4efb\\u52a1            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f mise broker \\u5e2e\\u52a9       exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f mise broker pools    exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f broker \\u53ea\\u662f\\u53c2\\u6570          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5386\\u53f2 broker \\u53ea\\u662f\\u53c2\\u6570       exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185 mise \\u547d\\u4ee4          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(py -c\\u4f53)          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fiii sleep \\u540e\\u8bfb\\u4efb\\u52a1\\u8f93\\u51fa      exp=(False, False, True) got=(False, False, True)\\n  ok   \\u771fiii until \\u8f6e\\u8be2\\u4efb\\u52a1\\u8f93\\u51fa      exp=(False, False, True) got=(False, False, True)\\n  ok   \\u8d1fiii \\u901a\\u77e5\\u540e\\u5355\\u6b21\\u8bfb            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1fiii \\u53easleep\\u4e0d\\u78b0\\u4efb\\u52a1        exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1fiii \\u521b\\u5efa\\u540e\\u53f0\\u4f5c\\u4e1a            exp=(False, False, False) got=(False, False, False)\\nSELFTEST_PASS cases=24 failed=0\\n",\n      "stderr": ""\n    },\n    "native": {\n      "exit": 0,\n      "stdout": "  ok   \\u771fii \\u524d\\u53f0\\u957f\\u4efb\\u52a1              exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fii \\u524d\\u53f0 dotnet test     exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fi  \\u5c3e\\u968f&\\u65e0wait           exp=(True, False, False) got=(True, False, False)\\n  ok   \\u5408\\u6cd5 &+wait              exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u540e\\u53f0\\u957f\\u4efb\\u52a1                exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(grep\\u6a21\\u5f0f)          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(\\u547d\\u4ee4\\u4f4d\\u7f6e)            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fii \\u524d\\u53f0 oracle \\u63d0\\u95ee       exp=(False, True, False) got=(False, True, False)\\n  ok   \\u8d1f --help \\u4e0d\\u662f\\u957f\\u4efb\\u52a1         exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(py -c\\u4f53)          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fiii sleep \\u540e\\u8bfb\\u4efb\\u52a1\\u8f93\\u51fa      exp=(False, False, True) got=(False, False, True)\\n  ok   \\u771fiii until \\u8f6e\\u8be2\\u4efb\\u52a1\\u8f93\\u51fa      exp=(False, False, True) got=(False, False, True)\\n  ok   \\u8d1fiii \\u901a\\u77e5\\u540e\\u5355\\u6b21\\u8bfb            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1fiii \\u53easleep\\u4e0d\\u78b0\\u4efb\\u52a1        exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1fiii \\u521b\\u5efa\\u540e\\u53f0\\u4f5c\\u4e1a            exp=(False, False, False) got=(False, False, False)\\nSELFTEST_PASS cases=15 failed=0\\n",\n      "stderr": ""\n    }\n  }\n}\n'}
