"""Shared identities and byte checks for the compile-layer delivery."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

REPO = "the-omega-institute/trureturing"
PRODUCER = REPO + "-harness-lean"
FIXED = "0400a316c14cdef6b9efd756f2ddab9d91cbbd1e"
HISTORICAL = "85077f7ae7f1ce894fbe5478822b5617b1626804"
PRIVATE_ORDINARY = "94adb593cac308ad41076ac1c23b515502ad10e1"
# #208's first revision and the root-owned workflow-only correction on the same PR.
NATIVE = {
    47508586757: ("c15391065a80ea3fb217a131a0529ebff98b147d", "9caed3238da93ed620c8d5cefeb917fd917c071b"),
    47509100992: ("86d82ff657f17330fc9f766404fdbb79d3138293", "1ebbb3009a0ff97a5a2241c78df1e8ce54c7637e"),
}
PACKAGE = "trureturing-compiled-judge-runtime"
TOOL = "http:" + PACKAGE
PREFIX = "compiled-judge-runtime-v"
OLD_TAG = PREFIX + "0.1.0-beta.1.pr.205"
NEW_TAG = PREFIX + "0.1.0-beta.2.pr.208"
PLATFORMS = {"linux-arm64": "linux-aarch64", "macos-arm64": "macos-aarch64", "linux-x64": "linux-x86_64"}
LAYER = ".github/actions/lean-compile-layer"
SEED = ".github/actions/lean-cache-release-seed"
PROFILE = "Meta/compile-layer-verify/mise.toml"
HELPER = LAYER + "/verify.sh"
FILEMAP = "Meta/FILEMAP.toml"
CALLERS = {
    LAYER + "/action.yml": "Verify the recovered shared imports",
    SEED + "/action.yml": "Check all recovered compile targets without rebuilding",
}
REPLAY_WORKFLOW = ".github/workflows/lean-analysis-fixtures.yml"
FULL_WORKFLOW = ".github/workflows/ci-publication-verify.yml"
CI_WORKFLOW = ".github/workflows/ci-current.yml"
NATIVE_WORKFLOW = ".github/workflows/compiled-judge-runtime.yml"
DATA = ".github/fixtures/compiler-layer-host"
ANALYSIS_PROFILE = "Meta/analysis-toolchain/mise.toml"
AGGREGATE_PIN = "Meta/tools-release.json"
INSTALLER = ".github/scripts/install-tools.py"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def cmd(*args, **kwargs):
    return subprocess.check_output(list(map(str, args)), **kwargs)


def api(repo, endpoint):
    return json.loads(cmd("gh", "api", f"repos/{repo}/{endpoint}"))


def save(path, value):
    data = json.dumps(value, indent=2, sort_keys=True) + "\n"
    if path.exists():
        require(path.read_text() == data, f"receipt differs on retry: {path}")
        return
    temp = path.with_suffix(".tmp")
    temp.write_text(data)
    temp.replace(path)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def profile_pin(profile, release):
    entry = tomllib.loads(profile)["tools"][TOOL]
    tag = release["tag"]
    require(entry["version"] == tag.removeprefix(PREFIX)
            and entry["strip_components"] == 0 and entry["bin_path"] == ".",
            f"unexpected install settings for {tag}")
    require(f'# Source {release["source"]}' in profile.splitlines(), f"source pin missing for {tag}")
    if tag == NEW_TAG:
        require(f'# Workflow {release["workflow_sha"]}' in profile.splitlines(), "candidate workflow pin missing")
    require(set(entry["platforms"]) == set(PLATFORMS), f"unexpected profile platforms for {tag}")
    for platform, target in PLATFORMS.items():
        row = release["files"][target]
        asset = f"{PACKAGE}-{target}.tar.gz"
        url = f"https://github.com/{PRODUCER}/releases/download/{tag}/{asset}"
        require(row["name"] == asset and row["url"] == url and re.fullmatch("[a-f0-9]{64}", row["sha256"]),
                f"invalid release asset identity for {target}")
        require(entry["platforms"][platform] == {"url": url, "checksum": "sha256:" + row["sha256"]},
                f"profile asset differs from release receipt for {target}")
    return entry


def action_shell(text, name):
    lines = text.splitlines()
    found = [index for index, line in enumerate(lines) if line.strip() == f"name: {name}"]
    require(len(found) == 1, f"ambiguous action step: {name}")
    step = []
    for line in lines[found[0] + 1:]:
        if line.startswith("    - "):
            break
        step.append(line)
    require("      shell: bash" in step, f"shell changed for {name}")
    run, = [index for index, line in enumerate(step) if line.startswith("      run: ")]
    if step[run] == "      run: |":
        return "\n".join(line[8:] for line in step[run + 1:]) + "\n"
    return step[run].removeprefix("      run: ") + "\n"
