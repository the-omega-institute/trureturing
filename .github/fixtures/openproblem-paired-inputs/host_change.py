"""Select the released Nyx executable and edit the live host documents."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shlex
import tomllib

HERE = Path(__file__).resolve().parent
H = HERE.parent
ROOT = H.parents[2]
CLAUDE = "CLAUDE.md"
SPEC = "docs/develop/spec/golden-ledger-repo-spec.md"
REGISTRY = "Meta/FILEMAP.toml"
LOCK = "Meta/tools-release.json"
INSTALLER = ".github/scripts/install-tools.py"
PROGRAM = "trureturing-nyx-broker"
TOOL = "http:" + PROGRAM
PROFILE = ".config/mise/conf.d/nyx-broker.toml"
LEGACY = "tools/scripts/agent/nyx/nyx.py"
LEGACY_TEST = "tools/scripts/agent/nyx/test_nyx.py"
LEGACY_PATTERN = "tools/scripts/agent/*/**/*.py"
OWNER = "the-omega-institute/trureturing-tools"
LEGACY_ASSET = "trureturing-tools.tar.gz"
PLATFORMS = {"linux-arm64": "linux-aarch64", "linux-x64": "linux-x86_64",
             "macos-arm64": "macos-aarch64"}
PLACEHOLDERS = ("<brief文件>", "<输出文件>")
NATIVE = ("mise", "--quiet", "exec", TOOL, "--", PROGRAM)
OLD = ("python3", LEGACY)
SITES = {CLAUDE: "5.11", SPEC: "11.28"}
ANCHORS = {CLAUDE: "### 5.11 ", SPEC: "### CLAUDE 常用独立脚本"}
COMMANDS = {"ask": shlex.join(NATIVE + ("ask",)) + " " + " ".join(PLACEHOLDERS),
            "pools": shlex.join(NATIVE + ("pools",))}
OLD_COMMANDS = {"ask": shlex.join(OLD + ("ask",)) + " " + " ".join(PLACEHOLDERS),
                "pools": shlex.join(OLD + ("pools",))}
LONG_TASK = "已知类含 " + chr(96) + "seat.sh dispatch" + chr(96) + "、"
LEGACY_LONG_TASK = LONG_TASK + chr(96) + "nyx.py ask" + chr(96)
NATIVE_LONG_TASK = LONG_TASK + chr(96) + shlex.join(NATIVE + ("ask",)) + chr(96)
STATE_ORDER = ("historical", "candidate", "no-lock", "withdrawn", "restored", "bad-digest")


def read(path):
    return json.loads(path.read_bytes())


def digest(data):
    return sha256(data).hexdigest()


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")
    temp.replace(path)


def one(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return text.replace(old, new)


def section(raw, path):
    text = raw.decode()
    start = text.index(ANCHORS[path])
    end = text.find("\n### ", start + len(ANCHORS[path]))
    return text[start:] if end == -1 else text[start:end]


def documented(raw, path, verb, *, historical=False):
    commands = OLD_COMMANDS if historical else COMMANDS
    inline = re.findall(r"\x60([^\x60\n]+)\x60", section(raw, path))
    command, = [line for line in inline if line == commands[verb]]
    argv = tuple(shlex.split(command))
    expected = (OLD if historical else NATIVE) + (verb,)
    assert argv == expected + (PLACEHOLDERS if verb == "ask" else ())
    return argv


def argv_for(raw, path, verb, args, *, historical=False):
    argv = documented(raw, path, verb, historical=historical)
    if verb == "pools":
        assert not args
        return argv
    brief, output = map(str, args)
    return argv[:-2] + (brief, output)


def validate_baseline(show, baseline):
    ref = baseline["host"]
    for path, entries in baseline["callers"].items():
        raw = show(ref, path)
        for row in entries:
            assert raw.decode().splitlines()[row["line"] - 1] == row["entry"]
        for verb in COMMANDS:
            documented(raw, path, verb, historical=True)
            assert raw.decode().count("\x60" + OLD_COMMANDS[verb] + "\x60") == 1
    assert json.loads(show(ref, LOCK)) == baseline["tools_pin"]
    assert LEGACY_PATTERN in show(ref, REGISTRY).decode()
    assert baseline["cases"] == len(baseline["original_names"]) == 26


def profile(release, *, local=False):
    source, tag = release["source"], release["tag"]
    if not re.fullmatch(r"[0-9a-f]{40}", source):
        raise ValueError(f"Release source is not a Git commit: {source}")
    component, separator, version = tag.rpartition("-v")
    if not separator or component not in {"nyx-broker", PROGRAM} or not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+(?:[.+-][0-9A-Za-z.-]+)?", version):
        raise ValueError(f"Unrecognized Nyx release version: {tag}")
    assert release["release"] == f"https://github.com/{OWNER}/releases/tag/{tag}"
    assert set(release["files"]) == set(PLATFORMS.values())
    lines = [f"# Source {source}", f'[tools."{TOOL}"]', f'version = "{version}"', f'bin = "{PROGRAM}"']
    for platform, upstream in PLATFORMS.items():
        asset = release["files"][upstream]
        assert asset["asset"] == f"{PROGRAM}-{upstream}.tar.gz"
        assert re.fullmatch(r"[0-9a-f]{64}", asset["sha256"])
        expected = f'https://github.com/{OWNER}/releases/download/{tag}/{asset["asset"]}'
        url = asset["download"]
        assert (re.fullmatch(r"http://127\.0\.0\.1:\d+/" + re.escape(asset["asset"]), url)
                if local else url == expected)
        lines.extend(["", f'[tools."{TOOL}".platforms.{platform}]',
                      f'url = "{url}"', f'checksum = "sha256:{asset["sha256"]}"'])
    result = ("\n".join(lines) + "\n").encode()
    assert set(tomllib.loads(result.decode())["tools"]) == {TOOL}
    return result


def bad_profile(raw):
    return re.sub(rb'(checksum = "sha256:)[0-9a-f]{64}(")',
                  lambda match: match[1] + b"0" * 64 + match[2], raw)


def registered(raw, path, template):
    text = raw.decode()
    lines = text.splitlines(keepends=True)
    assert f'pattern = "{path}"' not in text
    original, = [line for line in lines if f'pattern = "{template}"' in line]
    position = next(i for i, line in enumerate(lines)
                    if line.startswith('  { pattern = "') and line.split('"', 2)[1] > path)
    lines.insert(position, original.replace(template, path))
    result = "".join(lines).encode()
    tomllib.loads(result.decode())
    return result


def withdrawn_lock(raw):
    lines = raw.splitlines(keepends=True)
    row, = [line for line in lines if f'pattern = "{LOCK}"'.encode() in line]
    return b"".join(line for line in lines if line != row)


def edits(content, release, *, local=False):
    if content(PROFILE) is not None:
        raise ValueError("The selected base already has a Nyx broker profile")
    result = {PROFILE: profile(release, local=local)}
    for path in SITES:
        original = content(path)
        text = original.decode()
        for verb, command in COMMANDS.items():
            documented(original, path, verb, historical=True)
            text = one(text, "\x60" + OLD_COMMANDS[verb] + "\x60", "\x60" + command + "\x60")
        if path == CLAUDE:
            text = one(text, LEGACY_LONG_TASK, NATIVE_LONG_TASK)
        result[path] = text.encode()
    registry = content(REGISTRY)
    assert f'pattern = "{LEGACY_PATTERN}"'.encode() in registry
    result[REGISTRY] = registered(registry, PROFILE, ".config/mise/conf.d/oeis-readings.toml")
    return result


def select(base, lane, release, baseline, show, commit, tree, *, local=False):
    validate_baseline(show, baseline)
    assert show(baseline["retired"], LOCK) is None
    assert show(baseline["retired"], PROFILE) is None
    assert show(baseline["host"], LEGACY) is None
    assert show(baseline["host"], LEGACY_TEST) is None
    historical_pin = baseline["tools_pin"]
    aggregate = json.loads(show(base, LOCK)) if show(base, LOCK) is not None else None
    changes = edits(lambda path: show(base, path), release, local=local)
    candidate = commit(base, changes, "Use the independently pinned Nyx broker commands")
    clean = candidate
    if aggregate is not None:
        clean = commit(candidate, {LOCK: None, REGISTRY: withdrawn_lock(changes[REGISTRY])},
                       "Exercise the documented Nyx commands without the Tools lock")
    rollback = commit(clean, {PROFILE: None}, "Withdraw only the independent Nyx broker profile")
    restored = commit(rollback, {PROFILE: changes[PROFILE]}, "Restore the independent Nyx broker profile")
    corrupt = commit(clean, {PROFILE: bad_profile(changes[PROFILE])}, "Reject an incorrect Nyx archive digest")
    assert tree(clean) == tree(restored)
    states = dict(zip(STATE_ORDER, (baseline["host"], candidate, clean, rollback, restored, corrupt), strict=True))
    return dict(lane=lane, base=base, head=candidate, states=states, release=release,
                legacy_pin=historical_pin, aggregate=aggregate, baseline=baseline, local=local,
                historical_installer_sha256=digest(show(baseline["host"], INSTALLER)))
