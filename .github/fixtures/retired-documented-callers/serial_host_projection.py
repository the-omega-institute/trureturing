"""Project the serial build described by the original implementation brief."""
import hashlib
import json
from pathlib import Path
import re
import tarfile
import tomllib

HERE = Path(__file__).resolve().parent
AREA = HERE.parent
ROOT = AREA.parent
RELEASE = AREA / "release/current.json"
GUIDE = "CLAUDE.md"
NOTE = "docs/implementation-brief.md"
PROFILE = "Meta/serial-lean/mise.toml"
REGISTRY = "Meta/FILEMAP.toml"
LOCK = "Meta/tools-release.json"
OLD_NOTE = "tools/scripts/agent/implementation-brief-note.txt"
OLD_SCRIPT = "tools/scripts/agent/serial-lean.sh"
RUNTIME = "trureturing-compiled-judge-runtime"
TOOL = f"http:{RUNTIME}"
PRODUCER = "the-omega-institute/trureturing-harness-lean"
HOST = "the-omega-institute/trureturing"
PRODUCER_BASE = "92d2825e410d4a77935f74db8c85e4ccff3d3fda"
FIXED_BASE = "702259245db9d3248e974e1b127d275f3ff1230f"
ORDINARY_ANCHOR = "09124e93da72453ffa3a8aeb8f418b3c344cd8f0"
LANES = ("fixed", "ordinary")
RUNNERS = {"ubuntu-24.04-arm": "linux-aarch64", "macos-26": "macos-aarch64"}
PLATFORMS = {"linux-arm64": "linux-aarch64", "linux-x64": "linux-x86_64", "macos-arm64": "macos-aarch64"}
MODES = ("installed", "locked-cold", "retired")
EVENTS = {
    "compiled-lean-judge-runtime-result.json": "build",
    "harness-check-result.json": "registered_harness",
    "harness-setup-result.json": "repository_check",
}
PROTECTED_INPUTS = (
    ".config/mise/conf.d/reg-interface.toml",
    ".config/mise/conf.d/reg-workspace.toml",
    ".github/scripts/install-tools.py",
    "Directory.Build.props",
    "Directory.Packages.props",
    "Makefile",
    "Meta/cache-build-work/mise.toml",
    "Meta/lean-cache-ensure/mise.toml",
    "Reg/lake-manifest.json",
    "Reg/lakefile.toml",
    "global.json",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
)
COMMAND = f'''    test -f "$worktree/{PROFILE}" &&
    FULL_BUILD=1 MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml \\
      MISE_CEILING_PATHS="$worktree/Meta" MISE_ACTIVATE_AGGRESSIVE=1 MISE_AUTO_INSTALL=1 \\
      mise -C "$worktree/Meta/serial-lean" exec {TOOL} -- \\
        {RUNTIME} --host-root "$worktree" serial-build'''
ORIGINAL_COMMAND = "    FULL_BUILD=1 bash tools/scripts/agent/serial-lean.sh <本树绝对路径>"
ROLLBACK = '    FULL_BUILD=1 bash "$worktree/tools/scripts/agent/serial-lean.sh" "$worktree"'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return Path(path).read_bytes()


def load(path):
    return json.loads(read(path))


def save(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def object_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def replace_once(value, before, after):
    require(value.count(before) == 1, f"expected one original occurrence of {before}")
    return value.replace(before, after, 1)


def run_url(number):
    require(type(number) is int and number > 0, "invalid producer run id")
    return f"https://github.com/{PRODUCER}/actions/runs/{number}"


def release_identity(release):
    require(re.fullmatch("[0-9a-f]{40}", release["source"]) and release["source"] != PRODUCER_BASE,
            "invalid serial runtime source")
    pr = load(AREA / "pr.json")
    number = pr["number"]
    require(isinstance(number, int) and number > 0 and pr["url"] == f"https://github.com/{PRODUCER}/pull/{number}"
            and pr["baseRefOid"] == PRODUCER_BASE and pr["headRefOid"] == release["source"]
            and release["pr"] == number and
            re.fullmatch(rf"\d+\.\d+\.\d+-(alpha|beta)\.\d+\.pr\.{number}", release["version"]),
            "issued serial runtime differs from the producer PR, source, or version")
    tag = "compiled-judge-runtime-v" + release["version"]
    require(release["tag"] == tag and release["url"] == f"https://github.com/{PRODUCER}/releases/tag/{tag}",
            "release identity differs")
    require(release["build"] == run_url(release["run"]), "native run identity differs")
    require(set(release["files"]) == set(PLATFORMS.values()), "expected all three issued runtime assets")
    for platform, row in release["files"].items():
        name = f"{RUNTIME}-{platform}.tar.gz"
        require(row["name"] == name
                and row["url"] == f"https://github.com/{PRODUCER}/releases/download/{tag}/{name}"
                and re.fullmatch(re.escape(release["build"]) + r"/job/[1-9]\d*", row["job"])
                and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                and re.fullmatch(r"sha256:[0-9a-f]{64}", row["zip_sha256"])
                and type(row["artifact"]) is int and row["artifact"] > 0, f"invalid issued asset {platform}")


def checked_release(path=RELEASE):
    release = load(path)
    release_identity(release)
    review = load(AREA / "source-review.json")
    require((review["head"], review["base"]) == (release["source"], PRODUCER_BASE)
            and review["policy"] and review["serial_tests"], "serial source attestation differs")
    workflow_heads = set()
    for row in release["files"].values():
        asset = path.parent / row["name"]
        require(sha(read(asset)) == row["sha256"], f"changed issued asset {row['name']}")
        sidecar = load(asset.with_name(asset.name + ".json"))
        require(sidecar == {"source": release["source"], "workflow_sha": row["workflow_sha"],
                            "sha256": row["sha256"], "name": row["name"]}
                and re.fullmatch("[0-9a-f]{40}", sidecar["workflow_sha"]),
                f"wrong native sidecar for {row['name']}")
        workflow_heads.add(sidecar["workflow_sha"])
        with tarfile.open(asset) as package:
            launcher = package.getmember(RUNTIME)
            require(launcher.isfile() and launcher.mode & 0o111
                    and sha(package.extractfile(launcher).read()) == row["launcher"],
                    f"wrong native launcher in {row['name']}")
    require(len(workflow_heads) == 1, "native packages came from different workflow snapshots")
    for filename, field in EVENTS.items():
        event = load(path.parent / filename)
        expected = (release["source"], 1, "success", release[field], release[field])
        actual = (event["head_sha"], event["run_attempt"], event["conclusion"], event["html_url"], run_url(event["id"]))
        require(actual == expected, f"wrong original producer CI event {filename}")
    return release


def profile_bytes(release):
    table = f'tools."{TOOL}"'
    rows = [f"# Source {release['source']}", f"[{table}]", f'version = "{release["version"]}"',
            "strip_components = 0", 'bin_path = "."']
    for platform, architecture in PLATFORMS.items():
        row = release["files"][architecture]
        rows += ["", f"[{table}.platforms.{platform}]", f'url = "{row["url"]}"',
                 f'checksum = "sha256:{row["sha256"]}"']
    return ("\n".join(rows) + "\n").encode()


def original_archive(lock):
    source = json.loads(lock)
    baseline = load(AREA / "historical-originals.json")
    require(set(baseline["editions"]) == {"155", "226", "229"}, "incomplete original replay")
    require(len({row["note_sha256"] for row in baseline["editions"].values()}) == 1
            and len({row["script_sha256"] for row in baseline["editions"].values()}) == 1,
            "original instructions or serial semantics differ")
    matches = [(edition, row) for edition, row in baseline["editions"].items() if row["pin"] == source]
    require(len(matches) == 1, f"no original replay for Tools {source['version']}")
    edition, row = matches[0]
    archive = ROOT / f"pair-after-230/{edition}/release/trureturing-tools.tar.gz"
    require(sha(read(archive)) == source["sha256"], "wrong original Tools archive")
    with tarfile.open(archive) as package:
        note = package.extractfile(OLD_NOTE).read()
        script = package.extractfile(OLD_SCRIPT).read()
        require(package.getmember(OLD_SCRIPT).mode & 0o111 and not package.getmember(OLD_NOTE).mode & 0o111,
                "wrong source modes in original Tools archive")
    require((sha(note), sha(script)) == (row["note_sha256"], row["script_sha256"]), "archive member differs")
    return edition, row, baseline["toolchain"], note


def note_bytes(original):
    setup = ('宿主需有 mise、.NET 10、Python 3.12 或更新版本及本树锁定的 Lean 工具链。'
             '先将 `worktree` 设为本树的绝对路径。可从任意目录运行，首次使用时按 mise 提示'
             f'信任 `$worktree/{PROFILE}`。\n\n')
    budget = ('\n\n可在 `serial-build` 后追加每个目标的整数秒预算，省略时使用 1200 秒。'
              'Linux 使用 GNU `timeout`，macOS 使用 GNU coreutils 的 `gtimeout`。')
    rollback = ('\n\n保留整包锁且已安装对应 Tools 时，可按原入口回滚。'
                '旧脚本在所有平台上都通过 `timeout` 调用 GNU coreutils。请先移开串行 profile。\n\n'
                + ROLLBACK + '\n\n恢复串行 profile 即可重新使用上述 mise 命令。')
    return replace_once(original.decode(), ORIGINAL_COMMAND, setup + COMMAND + budget + rollback).encode()


def register(registry, path, template):
    rows = registry.splitlines(keepends=True)
    prefix = '  { pattern = "'
    entries = [(i, row.split('"')[1]) for i, row in enumerate(rows) if row.startswith(prefix)]
    require(path not in {name for _, name in entries}, f"already registered: {path}")
    (index,) = (i for i, name in entries if name == template)
    following = next(i for i, name in entries if name > path)
    rows.insert(following, rows[index].replace(f'"{template}"', f'"{path}"', 1))
    result = "".join(rows)
    tomllib.loads(result)
    return result


def change(source, release, original):
    guide = replace_once(source(GUIDE).decode(), f'`{OLD_NOTE}`', f'[`{NOTE}`]({NOTE})')
    registry = register(source(REGISTRY).decode(), PROFILE, "Meta/cache-build-work/mise.toml")
    registry = register(registry, NOTE, GUIDE)
    return {GUIDE: guide.encode(), NOTE: note_bytes(original), PROFILE: profile_bytes(release), REGISTRY: registry.encode()}


def projection(base, lane, source, release):
    lock = source(LOCK)
    edition, original, toolchain, note = original_archive(lock)
    changes = change(source, release, note)
    protected = {path: sha(source(path)) for path in PROTECTED_INPUTS}
    candidate = {"lane": lane, "base": base, "edition": edition, "release": release,
                 "toolchain": toolchain, "pin": original["pin"], "guide_sha256": sha(note),
                 "script_sha256": original["script_sha256"], "lock_sha256": sha(lock),
                 "protected_inputs": protected,
                 "inputs": {path: sha(raw) for path, raw in changes.items()}}
    return candidate, changes, original["cases"]
