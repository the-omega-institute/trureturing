"""Inputs and source projection for the documented Admission route."""
import hashlib
import json
import re
import tomllib
from pathlib import Path

MAIN = "the-omega-institute/trureturing"
OWNER = "the-omega-institute/trureturing-harness-ci"
TOOLS = "the-omega-institute/trureturing-tools"
FIXED = "04381babe019ea5fedd5b1f763512b3abfc10ef7"
GUIDE = "agents/CONTEXT.md"
REGISTRY = "Meta/FILEMAP.toml"
PROFILE = "Meta/manifest-route/mise.toml"
ROLLBACK = "Meta/current-admission/mise.toml"
PIN = "Meta/tools-release.json"
WORKFLOW = ".github/workflows/lean-analysis-fixtures.yml"
KEY = "http:trureturing-admission"
BINARY = "trureturing-admission"
OLD = "dotnet run --project tools/StrataLint.Cli/StrataLint.Cli.csproj --configuration Release -- route <manifest>"
NEW = 'mise --quiet -C Meta/manifest-route exec http:trureturing-admission -- /usr/bin/env -C "$PWD" trureturing-admission route <manifest>'
ARCHES = {
    "linux-x64": "linux-x86_64",
    "linux-arm64": "linux-aarch64",
    "macos-arm64": "macos-aarch64",
}
RUNNERS = {
    "ubuntu-24.04-arm": ("Linux", "aarch64", "linux-arm64"),
    "macos-26": ("Darwin", "arm64", "macos-arm64"),
}
ORIGINAL_HOSTS = {
    "155": (FIXED, "v0.1.1-pr.155.349.g2135d2cca4cc", "2135d2cca4cccfeaee8f9901f84974b74722714e", "56754f49fb8c2fcb202b91fa117fa3444d62dcdc3ebca00458f442b512c4930d"),
    "226": ("b332b947917a045a6c5d9906d6e84de445a2043d", "v0.1.1-pr.226.346.g0a658f91eff9", "0a658f91eff9817229c49edb17493205a8c4a109", "52225403dac10bdc180239ddd139fea5f1e82e6efff4ef2bf6fef929096b8a40"),
    "229": ("bf60f05f80caedc58ddd28a2145dc228d46ae2b1", "v0.1.1-pr.229.347.gae0a5e284599", "ae0a5e284599a346f13c5322746dcb4fe832145b", "0e9dee83bcc8a134be601e34d3eb8ad2df94bbf68c206de55a52f442e4205b52"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_json(path):
    return json.loads(Path(path).read_bytes())


def write_json(path, data):
    path = Path(path)
    with path.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, ensure_ascii=False, indent=2, sort_keys=True)
        stream.write("\n")


def asset(platform_key):
    return f"trureturing-admission-route-{ARCHES[platform_key]}.tar.gz"


def release_identity(release):
    source, tag, url, assets = (release[key] for key in ("source", "tag", "url", "assets"))
    require(re.fullmatch("[a-f0-9]{40}", source), "a full release source commit is required")
    require(re.fullmatch("[A-Za-z0-9][A-Za-z0-9._-]*", tag), "invalid release tag")
    require(url == f"https://github.com/{OWNER}/releases/tag/{tag}", "unexpected release owner or tag URL")
    wanted = {asset(key) for key in ARCHES}
    require(wanted <= assets.keys(), "missing one or more platform packages")
    digests = {name: assets[name] for name in sorted(wanted)}
    require(all(re.fullmatch("[a-f0-9]{64}", digest) for digest in digests.values()), "invalid asset SHA-256")
    return {"source": source, "tag": tag, "url": url, "assets": digests}


def profile_bytes(release):
    release = release_identity(release)
    tag = release["tag"]
    version = tag.split("-v", 1)[-1].removeprefix("v")
    lines = [f'# Source {release["source"]}', f'[tools."{KEY}"]', f'version = "{version}"']
    for key in ARCHES:
        name = asset(key)
        url = f"https://github.com/{OWNER}/releases/download/{tag}/{name}"
        lines += ["", f'[tools."{KEY}".platforms.{key}]', f'url = "{url}"',
                  f'checksum = "sha256:{release["assets"][name]}"']
    return ("\n".join(lines) + "\n").encode()


def register(registry, path, neighbor):
    parsed = tomllib.loads(registry.decode())["files"]
    require(not any(row["pattern"] == path for row in parsed), f"path already registered: {path}")
    rows = registry.splitlines(keepends=True)
    prefix = b'  { pattern = "'
    pattern = lambda row: row.split(b'"', 2)[1].decode()
    template, = (row for row in rows if row.startswith(prefix) and pattern(row) == neighbor)
    position = next(i for i, row in enumerate(rows) if row.startswith(prefix) and pattern(row) > path)
    rows.insert(position, template.replace(neighbor.encode(), path.encode(), 1))
    updated = b"".join(rows)
    tomllib.loads(updated.decode())
    return updated


def policy_paths(registry):
    includes = tomllib.loads(registry.decode()).get("include", [])
    require(all(isinstance(path, str) and re.fullmatch(r"FILEMAP\.[^/]+\.toml", path)
                for path in includes), "unexpected FILEMAP policy include")
    return (GUIDE, REGISTRY, ROLLBACK, PIN, "Meta/domains.yaml", *(f"Meta/{path}" for path in includes))


def project(read, release):
    guide, registry = read(GUIDE), read(REGISTRY)
    old = f"`{OLD}`".encode()
    new = f"`{NEW}` from the repository root (use `-` in place of `<manifest>` to read stdin)".encode()
    require(guide.count(old) == 1 and NEW.encode() not in guide, "guide route anchor differs")
    return {
        GUIDE: guide.replace(old, new, 1),
        REGISTRY: register(registry, PROFILE, "Meta/admission-compile-proof/mise.toml"),
        PROFILE: profile_bytes(release),
    }


def guide_command(data, command):
    matches = [part for part in data.decode().split("`") if part == command]
    require(len(matches) == 1, f"expected one documented command: {command}")
    return matches[0].removesuffix(" <manifest>")
