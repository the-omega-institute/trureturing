"""Final report seed pins, source paths and receipt primitives."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
REPO = "the-omega-institute/trureturing"
PRODUCER = "the-omega-institute/trureturing-harness-lean"
ORIGIN = f"https://github.com/{REPO}.git"
RELEASES = f"https://github.com/{PRODUCER}/releases"
WORKFLOW = ".github/workflows/ci-lean-generation-compile.yml"
DISPATCH = ".github/workflows/lean-analysis-fixtures.yml"
FIXTURE = ".github/fixtures/protected-source-transport"
SUITE = "protected-source-transport"
PROFILE = "Meta/final-report-seed/mise.toml"
READER_PROFILE = "Meta/lean-cache-ensure/mise.toml"
PIN = "Meta/tools-release.json"
INSTALLER = ".github/scripts/install-tools.py"
GATE = ".github/workflows/ci-current.yml"
REGISTRY = "Meta/FILEMAP.toml"
ENTRY = ".github/scripts/test-final-report-seed-entry.py"
ENTRY_CI = ".github/workflows/ci-final-report-seed.yml"
HELPERS = (
    ".github/scripts/seed-final-reports.py",
    ".github/scripts/restore_report_progress.py",
    ".github/scripts/report_backlog.py",
    ".github/actions/lean-cache-shards/pin-source.py",
)
TEST_SUPPORT = tuple(f".github/scripts/{name}.py" for name in (
    "report_cache_facts", "report_progress_units", "report_progress", "report_compiler_units", "report_progress_reuse"))
FILES = (WORKFLOW, GATE, READER_PROFILE, PIN, INSTALLER, "Makefile", "lean-toolchain",
         "lake-manifest.json", *HELPERS, *TEST_SUPPORT)
TOOL = "trureturing-final-report-seed"
READER = "trureturing-compiled-judge-runtime"
READER_VERSION = "0.1.0-alpha.8.pr.164"
RUNNERS = {"ubuntu-24.04-arm": ("Linux", "aarch64", "linux-arm64"),
           "macos-26": ("Darwin", "arm64", "macos-arm64")}
PLATFORMS = {"linux-arm64": "linux-aarch64", "linux-x64": "linux-x86_64", "macos-arm64": "macos-aarch64"}
DELTAS = {WORKFLOW, PROFILE, REGISTRY, ENTRY, ENTRY_CI}
LABEL = "Seed this report lane from verified batches at the pinned source"
READER_FILES = tuple("tools/scripts/worktree/" + name for name in (
    "lean_artifact_inventory.py", "lean_generation_index.py", "lean_generation_facets.py", "lean_module_cache.py"))


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def oid(value, size=40):
    return isinstance(value, str) and re.fullmatch(f"[0-9a-f]{{{size}}}", value) is not None


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=path.name + ".", suffix=".tmp", dir=path.parent)
    with os.fdopen(fd, "w") as handle:
        json.dump(value, handle, indent=2, sort_keys=True, allow_nan=False)
        handle.write("\n")
    os.replace(tmp, path)


def cmd(*args, **options):
    return subprocess.check_output(tuple(map(str, args)), **options)


def step(data):
    match, = re.finditer(r"(?ms)^      - name: " + re.escape(LABEL) + r"\n.*?(?=^      - )", data)
    return match[0]


def shell(data):
    return "\n".join(line[10:] for line in step(data).split("        run: |\n")[1].splitlines()) + "\n"


def asset(platform):
    return f"{TOOL}-{PLATFORMS[platform]}.tar.gz"


def profile(release, reader, rollback=False):
    tag = release["tag"]
    version = tag.removeprefix("final-report-seed-v")
    pins = [f'# Final report seed source {release["source"]}\n[tools."http:{TOOL}"]',
            f'version = "{READER_VERSION if rollback else version}"', 'strip_components = 0', 'bin_path = "."']
    for key in PLATFORMS:
        if rollback:
            row = pin_rows(reader, key)[READER]
            url, digest = row["url"], row["checksum"]
        else:
            url = f"{RELEASES}/download/{tag}/{asset(key)}"
            digest = "sha256:" + release["files"][asset(key)]
        pins.extend(["", f'[tools."http:{TOOL}".platforms.{key}]', f'url = "{url}"', f'checksum = "{digest}"'])
    return ("\n".join(pins) + "\n\n").encode() + reader


def pin_rows(data, platform):
    return {
        key.removeprefix("http:"): {"version": value["version"], **value["platforms"][platform]}
        for key, value in tomllib.loads(data.decode())["tools"].items()
    }


def tests(gate):
    # Select the registered source tests for the seed caller and its two reader helpers.
    block, = re.findall(r"(?ms)^      - name: Verify the changed generation transport\n(.*?)(?=^      - |\Z)", gate)
    lines = block.split("          fi\n", 1)[0].splitlines()
    commands = [line.strip().split() for line in lines if line.startswith(("            python3 -B ", "            node --test "))]
    required = {f".github/scripts/test-{name}.py" for name in ("seed-final-reports", "restore-report-progress", "report-backlog")}
    require(required <= {test[-1] for test in commands}, "registered final report source tests changed")
    return [test for test in commands if test[-1] in required]
