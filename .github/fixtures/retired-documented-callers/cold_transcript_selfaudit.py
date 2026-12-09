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

FROZEN_GOLDEN = b'{\n  "source": "605980cd15619608683f4926309512c1384cc727",\n  "tag": "transcript-selfaudit-v0.1.0-alpha.1.pr.285",\n  "prior_script": "cef25e4a4eb2c3706f4b5abc0b3e08fa42581757df4395dc0b43b9e29c144b1a",\n  "prior_archive": "aab2097f7189cc32db873d818a719a4185ab9660e1a9d3f06b504bc95fad7ada",\n  "binary": "c5bb862bb7890ea96e42bf2ea74d05cd7ff9706d0503268a7fa3324ed1bdd651",\n  "cases": {\n    "\\u771fii \\u524d\\u53f0\\u957f\\u4efb\\u52a1": {\n      "command": "make lean-report > x.log",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] make lean-report > x.log\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] make lean-report > x.log\\n"\n      }\n    },\n    "\\u771fii \\u524d\\u53f0 dotnet test": {\n      "command": "cd t && dotnet test proj.csproj",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] cd t && dotnet test proj.csproj\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] cd t && dotnet test proj.csproj\\n"\n      }\n    },\n    "\\u771fi  \\u5c3e\\u968f&\\u65e0wait": {\n      "command": "bash seat.sh dispatch a b > x.log &",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=1 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[i   #0] bash seat.sh dispatch a b > x.log &\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=1 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[i   #0] bash seat.sh dispatch a b > x.log &\\n"\n      }\n    },\n    "\\u5408\\u6cd5 &+wait": {\n      "command": "for x in 1 2; do run $x & done; wait",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u540e\\u53f0\\u957f\\u4efb\\u52a1": {\n      "command": "make lean-report > x.log",\n      "background": true,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u5f15\\u53f7\\u5185(grep\\u6a21\\u5f0f)": {\n      "command": "grep -n \'x\\\\|make lean\' ci.yml",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u5f15\\u53f7\\u5185(\\u547d\\u4ee4\\u4f4d\\u7f6e)": {\n      "command": "echo \\"step 1; make lean; step 2\\"",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u771fii \\u524d\\u53f0 oracle \\u63d0\\u95ee": {\n      "command": "python3 tools/scripts/agent/nyx/nyx.py ask b.md a.txt",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 tools/scripts/agent/nyx/nyx.py ask b.md a.txt\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 tools/scripts/agent/nyx/nyx.py ask b.md a.txt\\n"\n      }\n    },\n    "\\u8d1f --help \\u4e0d\\u662f\\u957f\\u4efb\\u52a1": {\n      "command": "python3 tools/scripts/agent/nyx/nyx.py ask --help 2>&1 | head -3",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u771fii \\u524d\\u53f0\\u5386\\u53f2 worker": {\n      "command": "python3 -u /run/run-oracle-worker.py input",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 -u /run/run-oracle-worker.py input\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 -u /run/run-oracle-worker.py input\\n"\n      }\n    },\n    "\\u771fii \\u524d\\u53f0 mise broker": {\n      "command": "cd \\"main checkout\\" && mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask \\"brief file\\" \\"result file\\" > log",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] cd \\"main checkout\\" && mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask \\"brief file\\" \\"result file\\" > log\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u771fii \\u524d\\u53f0 native broker": {\n      "command": "/installed/trureturing-nyx-broker ask brief out",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] /installed/trureturing-nyx-broker ask brief out\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f mise \\u540e\\u53f0\\u4efb\\u52a1": {\n      "command": "mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask b a",\n      "background": true,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f mise broker \\u5e2e\\u52a9": {\n      "command": "mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask \'--help\' 2>&1 | head",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f mise broker pools": {\n      "command": "mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker pools",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f broker \\u53ea\\u662f\\u53c2\\u6570": {\n      "command": "mise --quiet exec http:trureturing-nyx-broker -- echo trureturing-nyx-broker ask b a",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u5386\\u53f2 broker \\u53ea\\u662f\\u53c2\\u6570": {\n      "command": "python3 wrapper.py tools/scripts/agent/nyx/nyx.py ask b a",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=1 viol_iii_extra_wait_channel=0\\n",\n        "stderr": "[ii  #0] python3 wrapper.py tools/scripts/agent/nyx/nyx.py ask b a\\n"\n      }\n    },\n    "\\u8d1f \\u5f15\\u53f7\\u5185 mise \\u547d\\u4ee4": {\n      "command": "echo \'mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask b a\'",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1f \\u5f15\\u53f7\\u5185(py -c\\u4f53)": {\n      "command": "python3 -c \\"x=1; make test\\"",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u771fiii sleep \\u540e\\u8bfb\\u4efb\\u52a1\\u8f93\\u51fa": {\n      "command": "sleep 90; cat /tmp/p/tasks/babc.output",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=1\\n",\n        "stderr": "[iii #0] sleep 90; cat /tmp/p/tasks/babc.output\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=1\\n",\n        "stderr": "[iii #0] sleep 90; cat /tmp/p/tasks/babc.output\\n"\n      }\n    },\n    "\\u771fiii until \\u8f6e\\u8be2\\u4efb\\u52a1\\u8f93\\u51fa": {\n      "command": "until [ -s /tmp/p/tasks/bq.output ]; do sleep 5; done",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=1\\n",\n        "stderr": "[iii #0] until [ -s /tmp/p/tasks/bq.output ]; do sleep 5; done\\n"\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=1\\n",\n        "stderr": "[iii #0] until [ -s /tmp/p/tasks/bq.output ]; do sleep 5; done\\n"\n      }\n    },\n    "\\u8d1fiii \\u901a\\u77e5\\u540e\\u5355\\u6b21\\u8bfb": {\n      "command": "cat /tmp/p/tasks/babc.output",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1fiii \\u53easleep\\u4e0d\\u78b0\\u4efb\\u52a1": {\n      "command": "sleep 300; gh pr view 123",\n      "background": false,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    },\n    "\\u8d1fiii \\u521b\\u5efa\\u540e\\u53f0\\u4f5c\\u4e1a": {\n      "command": "make lean-report > /tmp/p/tasks/b.output",\n      "background": true,\n      "paired": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      },\n      "native": {\n        "exit": 0,\n        "stdout": "bash_calls=1 viol_i_amp_no_wait=0 legal_amp_with_wait=0 viol_ii_foreground_long=0 viol_iii_extra_wait_channel=0\\n",\n        "stderr": ""\n      }\n    }\n  },\n  "different": [\n    "\\u771fii \\u524d\\u53f0 mise broker",\n    "\\u771fii \\u524d\\u53f0 native broker",\n    "\\u8d1f \\u5386\\u53f2 broker \\u53ea\\u662f\\u53c2\\u6570"\n  ],\n  "selftests": {\n    "paired": {\n      "exit": 0,\n      "stdout": "  ok   \\u771fii \\u524d\\u53f0\\u957f\\u4efb\\u52a1              exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fii \\u524d\\u53f0 dotnet test     exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fi  \\u5c3e\\u968f&\\u65e0wait           exp=(True, False, False) got=(True, False, False)\\n  ok   \\u5408\\u6cd5 &+wait              exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u540e\\u53f0\\u957f\\u4efb\\u52a1                exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(grep\\u6a21\\u5f0f)          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(\\u547d\\u4ee4\\u4f4d\\u7f6e)            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fii \\u524d\\u53f0 oracle \\u63d0\\u95ee       exp=(False, True, False) got=(False, True, False)\\n  ok   \\u8d1f --help \\u4e0d\\u662f\\u957f\\u4efb\\u52a1         exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fii \\u524d\\u53f0\\u5386\\u53f2 worker        exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fii \\u524d\\u53f0 mise broker     exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fii \\u524d\\u53f0 native broker   exp=(False, True, False) got=(False, True, False)\\n  ok   \\u8d1f mise \\u540e\\u53f0\\u4efb\\u52a1            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f mise broker \\u5e2e\\u52a9       exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f mise broker pools    exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f broker \\u53ea\\u662f\\u53c2\\u6570          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5386\\u53f2 broker \\u53ea\\u662f\\u53c2\\u6570       exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185 mise \\u547d\\u4ee4          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(py -c\\u4f53)          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fiii sleep \\u540e\\u8bfb\\u4efb\\u52a1\\u8f93\\u51fa      exp=(False, False, True) got=(False, False, True)\\n  ok   \\u771fiii until \\u8f6e\\u8be2\\u4efb\\u52a1\\u8f93\\u51fa      exp=(False, False, True) got=(False, False, True)\\n  ok   \\u8d1fiii \\u901a\\u77e5\\u540e\\u5355\\u6b21\\u8bfb            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1fiii \\u53easleep\\u4e0d\\u78b0\\u4efb\\u52a1        exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1fiii \\u521b\\u5efa\\u540e\\u53f0\\u4f5c\\u4e1a            exp=(False, False, False) got=(False, False, False)\\nSELFTEST_PASS cases=24 failed=0\\n",\n      "stderr": ""\n    },\n    "native": {\n      "exit": 0,\n      "stdout": "  ok   \\u771fii \\u524d\\u53f0\\u957f\\u4efb\\u52a1              exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fii \\u524d\\u53f0 dotnet test     exp=(False, True, False) got=(False, True, False)\\n  ok   \\u771fi  \\u5c3e\\u968f&\\u65e0wait           exp=(True, False, False) got=(True, False, False)\\n  ok   \\u5408\\u6cd5 &+wait              exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u540e\\u53f0\\u957f\\u4efb\\u52a1                exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(grep\\u6a21\\u5f0f)          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(\\u547d\\u4ee4\\u4f4d\\u7f6e)            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fii \\u524d\\u53f0 oracle \\u63d0\\u95ee       exp=(False, True, False) got=(False, True, False)\\n  ok   \\u8d1f --help \\u4e0d\\u662f\\u957f\\u4efb\\u52a1         exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1f \\u5f15\\u53f7\\u5185(py -c\\u4f53)          exp=(False, False, False) got=(False, False, False)\\n  ok   \\u771fiii sleep \\u540e\\u8bfb\\u4efb\\u52a1\\u8f93\\u51fa      exp=(False, False, True) got=(False, False, True)\\n  ok   \\u771fiii until \\u8f6e\\u8be2\\u4efb\\u52a1\\u8f93\\u51fa      exp=(False, False, True) got=(False, False, True)\\n  ok   \\u8d1fiii \\u901a\\u77e5\\u540e\\u5355\\u6b21\\u8bfb            exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1fiii \\u53easleep\\u4e0d\\u78b0\\u4efb\\u52a1        exp=(False, False, False) got=(False, False, False)\\n  ok   \\u8d1fiii \\u521b\\u5efa\\u540e\\u53f0\\u4f5c\\u4e1a            exp=(False, False, False) got=(False, False, False)\\nSELFTEST_PASS cases=15 failed=0\\n",\n      "stderr": ""\n    }\n  }\n}\n'
