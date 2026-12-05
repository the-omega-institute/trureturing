"""Shared immutable inputs and Git object plumbing for the host adoption."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
HOST = ROOT / "emit-outer-host"
PREVIOUS = HERE.parent / "work/host.git"
STORE = HERE / "adoption.git"
PR = HERE.parent / "pr.json"
PUBLICATION = HERE.parent / "publication/current.json"
PRECURSOR = HERE.parent.parent / "legacy-seed/publication/current.json"
REPO = "the-omega-institute/trureturing"
LEAN = "the-omega-institute/trureturing-harness-lean"
FIXED = "91a688cde7de6c384ed25d1b45f9962ce8cabe17"
INITIAL_SOURCE = "0560a178458c824fc800701e00a733092ae04bc5"
PARENT = "8cbc1948b2f5190f436b3d27c767b0770c04cd4f"
PROFILE = "Meta/staged-compiler-check/mise.toml"
SHARED = ".config/mise/conf.d/trureturing-compiler-cache.toml"
REGISTRY = "Meta/FILEMAP.toml"
PIN = "Meta/tools-release.json"
ACTION = ".github/actions/lean-publication-plan/action.yml"
WRITER = ".github/workflows/ci-compiler-release-writer.yml"
MODULE_WORKFLOW = ".github/workflows/ci-lean-module-publication.yml"
CURRENT = ".github/workflows/ci-current.yml"
CHECK = ".github/scripts/check-staged-compiler.py"
TEST = ".github/scripts/test-check-staged-compiler.py"
TOOL = "http:trureturing-compiler-cache"
PLATFORMS = {"linux-arm64": "linux-aarch64", "macos-arm64": "macos-aarch64", "linux-x64": "linux-x86_64"}
ASSET = "trureturing-compiler-cache-{}.tar.gz"
OLD_ASSET = "trureturing-tools.tar.gz"
RELEASE_PREFIX = f"https://github.com/{LEAN}/releases"
FIXTURE_WORKFLOW = ".github/workflows/lean-analysis-fixtures.yml"
SUITE = "protected-source-transport"
RUNNERS = {"ubuntu-24.04-arm": ["Linux", "aarch64", "linux-arm64"], "macos-26": ["Darwin", "arm64", "macos-arm64"]}
WIRING = {ACTION, WRITER, MODULE_WORKFLOW, PROFILE, REGISTRY}
RETIRE = {CHECK, TEST, CURRENT, REGISTRY}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def digest(data):
    return sha256(data).hexdigest()


def cmd(*args, **kwargs):
    return subprocess.check_output(list(map(str, args)), timeout=120, **kwargs)


def git(*args, **kwargs):
    return cmd("git", "--git-dir", STORE, *args, **kwargs)


def show(ref, path):
    return git("show", f"{ref}:{path}")


def paths(base, head):
    return set(git("diff", "--name-only", base, head).decode().splitlines())


def initialize():
    if STORE.is_dir():
        return
    cmd("git", "init", "--bare", STORE)
    host_objects = cmd("git", "-C", HOST, "rev-parse", "--path-format=absolute", "--git-path", "objects")
    (STORE / "objects/info/alternates").write_bytes(host_objects + os.fsencode(PREVIOUS / "objects") + b"\n")
    git("config", "remote.origin.url", f"https://github.com/{REPO}.git")
    git("config", "remote.origin.promisor", "true")
    git("config", "remote.origin.partialclonefilter", "blob:none")
    git("config", "gc.auto", "0")
    git("config", "user.name", "Codex")
    git("config", "user.email", "codex@users.noreply.github.com")


def commit(base, changes, title):
    with tempfile.TemporaryDirectory(dir=HERE) as temp:
        env = os.environ | {"GIT_INDEX_FILE": str(Path(temp) / "index")}
        git("read-tree", base, env=env)
        for path, data in changes.items():
            if data is None:
                git("update-index", "--index-info", input=f"0 {'0' * 40}\t{path}\n".encode(), env=env)
            else:
                oid = git("hash-object", "-w", "--stdin", input=data).decode().strip()
                git("update-index", "--add", "--cacheinfo", f"100644,{oid},{path}", env=env)
        tree = git("write-tree", env=env).decode().strip()
    git("diff", "--check", base, tree)
    return git("commit-tree", tree, "-p", base, "-m", title).decode().strip()


def exact_sha(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{40}", value)


def release():
    pr = read(PR)
    require(pr["pr"] == 201 and pr["url"] == f"https://github.com/{LEAN}/pull/201"
            and exact_sha(pr["source"]) and exact_sha(pr["base"])
            and pr.get("initial_source", pr["source"]) == INITIAL_SOURCE, "unexpected upstream PR")
    producer = HERE.parent / "work/producer.git"
    for older, newer in ((PARENT, pr["base"]), (pr["base"], pr["source"]), (INITIAL_SOURCE, pr["source"])):
        cmd("git", "--git-dir", producer, "merge-base", "--is-ancestor", older, newer)
    value = read(PUBLICATION)
    check_release(value, pr["source"], 201)
    return value


def check_release(value, source, pr):
    tag = value["tag"]
    require(value["source"] == source, "unexpected release source")
    require(re.fullmatch(rf"compiler-cache-v[\d.]+-alpha\.\d+\.pr\.{pr}", tag), "unexpected release tag")
    require(value["url"] == f"{RELEASE_PREFIX}/tag/{tag}", "unexpected release URL")
    require(re.fullmatch(rf"https://github.com/{LEAN}/actions/runs/\d+", value["run"]), "unexpected upstream run")
    expected = {ASSET.format(label) for label in PLATFORMS.values()}
    require(set(value["files"]) == expected, "incomplete compiler-cache asset manifest")
    require(all(re.fullmatch("[a-f0-9]{64}", sha) for sha in value["files"].values()), "invalid release digest")
    require(set(value["jobs"]) == set(PLATFORMS.values()), "incomplete upstream job manifest")
    for platform, job in value["jobs"].items():
        require(re.fullmatch(re.escape(value["run"]) + r"/job/\d+", job["url"]), f"unexpected upstream job for {platform}")
        require(job["proof"] is (platform != "linux-aarch64"), f"unexpected proof scope for {platform}")


def profile(release):
    tag = release["tag"]
    lines = [f'# Source {release["source"]}', f'[tools."{TOOL}"]',
             f'version = "{tag.removeprefix("compiler-cache-v")}"', "strip_components = 1", 'bin_path = "bin"']
    for platform, label in PLATFORMS.items():
        key = ASSET.format(label)
        lines.extend(["", f'[tools."{TOOL}".platforms.{platform}]',
                      f'url = "{RELEASE_PREFIX}/download/{tag}/{key}"',
                      f'checksum = "sha256:{release["files"][key]}"'])
    return ("\n".join(lines) + "\n").encode()


def pin_row(pin, platform):
    config = tomllib.loads(pin.decode())
    require(set(config) == {"tools"} and set(config["tools"]) == {TOOL}, "profile must select exactly one tool")
    tool = config["tools"][TOOL]
    return tool["version"], tool["platforms"][platform]


def gh(endpoint):
    return json.loads(cmd("gh", "api", endpoint))


def confirm_release(manifest):
    run = gh(f"repos/{LEAN}/actions/runs/{manifest['run'].rsplit('/', 1)[1]}")
    source = manifest["source"]
    require(run["head_sha"] == source and run["status"] == "completed" and run["conclusion"] == "success"
            and run["path"].split("@")[0] == ".github/workflows/compiler-cache.yml", "upstream run did not qualify the staged component")
    labels = {"linux-x86_64": "ubuntu-24.04", "linux-aarch64": "ubuntu-24.04-arm", "macos-aarch64": "macos-15"}
    for platform, job in manifest["jobs"].items():
        result = gh(f"repos/{LEAN}/actions/jobs/{job['url'].rsplit('/', 1)[1]}")
        require(result["run_id"] == run["id"] and result["head_sha"] == source
                and result["conclusion"] == "success" and labels[platform] in result["labels"],
                f"upstream job mismatch for {platform}")
        steps = {step["name"]: step["conclusion"] for step in result["steps"]}
        require(steps["Package the installed fetch command and admission inputs"] == "success"
                and steps["Verify the production compiler and report entry points"] == ("success" if job["proof"] else "skipped"),
                "upstream package or proof step mismatch")
    tag = manifest["tag"]
    tagged = gh(f"repos/{LEAN}/git/ref/tags/{tag}")["object"]
    if tagged["type"] == "tag":
        tagged = gh(f"repos/{LEAN}/git/tags/{tagged['sha']}")["object"]
    require(tagged["type"] == "commit" and tagged["sha"] == source, "release tag points to another commit")
    published = gh(f"repos/{LEAN}/releases/tags/{tag}")
    require(published["html_url"] == manifest["url"] and not published["draft"], "release is not published")
    assets = {asset["name"]: asset for asset in published["assets"]}
    for name, sha in manifest["files"].items():
        asset = assets[name]
        require(asset["digest"] == f"sha256:{sha}" and asset["state"] == "uploaded" and 0 < asset["size"] <= 8_000_000,
                f"unqualified upstream asset {name}")


def verify_config(cfg):
    base, head = cfg["base"], cfg["head"]
    wired, final = cfg["commits"]
    refs, cold = cfg["refs"], cfg["cold"]
    require(head == final and set(refs) == set(cold) == {"original", "candidate", "rollback"}
            and refs["original"] == base and refs["candidate"] == head, "comparison revision mismatch")
    for child, parent, changed in ((wired, base, WIRING), (head, wired, RETIRE), (refs["rollback"], head, {PROFILE}),
                                    *((cold[name], ref, {PIN}) for name, ref in refs.items())):
        require(exact_sha(child) and exact_sha(parent)
                and git("rev-list", "--parents", "-n", "1", child).decode().split() == [child, parent]
                and paths(parent, child) == changed, "comparison revision or changed paths differ")
    manifest = release()
    prior = read(PRECURSOR)
    check_release(prior, PARENT, 198)
    require(cfg["release"] == manifest and cfg["prior"] == prior, "release manifest changed")
    for ref, pin, sha in ((head, profile(manifest), cfg["profile_sha256"]),
                          (refs["rollback"], profile(prior), cfg["rollback_profile_sha256"])):
        require(show(ref, PROFILE) == pin and digest(pin) == sha, "component pin does not match the release")
    require(show(base, PIN) == show(head, PIN) and json.loads(show(base, PIN)) == cfg["aggregate"]
            and show(base, SHARED) == show(head, SHARED), "aggregate or shared compiler pin differs")
