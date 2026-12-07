"""Render and stage the two protected active-publisher calls."""
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = HERE.parent
PEER = ROOT / "compiler-parent-producer-admission/host/adoption"
ALTERNATE = PEER / "objects.git"
REPO = "the-omega-institute/trureturing"
UPSTREAM = "chrono-harness/chrono-harness-ci"
REMOTE = f"https://github.com/{REPO}.git"
WORKFLOW = ".github/workflows/ci-lean-generation-compile.yml"
COORDINATOR = ".github/scripts/compiler-release-coordinator.py"
TEST = ".github/scripts/test-compiler-release-coordinator.py"
FILEMAP = "Meta/FILEMAP.toml"
PROFILE = "Meta/compiler-active-publisher/mise.toml"
TOOL = "http:chrono-ci-publisher"
SCOPED = {WORKFLOW, COORDINATOR, TEST, FILEMAP, PROFILE}
FIXTURE = ".github/fixtures/compiler-parent-run"
SOURCE_PATH = HERE / "source.json" if (HERE / "source.json").is_file() else PARENT / "source.json"
SOURCE = json.loads(SOURCE_PATH.read_bytes())
FIXED_BASE = "f32f178518e7f139f3104954a00dde68cc062c0a"
FIXED_PEER = "0ba06379d707ccae8055db12c906fe52163c2832"
EARLY = "Verify the dispatching compiler publisher"
LATE = "Confirm the parent attempt before writing checkpoints"
CHECKOUT = "Check out the protected compiler publisher verifier pin"
INSTALL = "Install the pinned compiler publisher verifier"
BIND = "Preserve the protected compiler publisher verifier"
MISE = "2026.11.12"
PLATFORMS = {"linux-arm64": "linux-aarch64", "linux-x64": "linux-x86_64", "macos-arm64": "macos-aarch64"}
ASSETS = {f"chrono-ci-{suffix}" for suffix in PLATFORMS.values()}
POLICY = {
    "workflow": ".github/workflows/cache-release-publish.yml",
    "default_branch": "dev",
    "automatic_events": ["push", "schedule"],
    "manual_actor": "loning",
}
WORKING = "compiler-publisher-workflow/Meta/compiler-active-publisher"
GIT_ENV = os.environ | {"GIT_NO_LAZY_FETCH": "1"}
INSTALLER = "jdx/mise-action@924e7c586e33d7d4bae9c14e26c5d22e2beb6e78"
WITHDRAWAL = {
    "tag": "v0.1.21",
    "source": "20eb4cb6328d318ac4487eb786fffd3addf353c4",
    "run": 47687618209,
    "checksum_manifest": "c549eb69a2507589587a46a0a5a045fa9ad2f887a44fa1fae7eded0dfba7541e",
    "assets": {
        "chrono-ci-linux-aarch64": "fa292e2129e546bf258f0a4da472567b75370ec39c42e200b118ac23822cda59",
        "chrono-ci-linux-x86_64": "55e6794adffe09f72db1ce19c5665667f2306c5915bab8010b0498c90bde29b1",
        "chrono-ci-macos-aarch64": "449a98d43c9413f7d271f5e01d43a202798851f12e9fca223f3021a49db26ff0",
    },
}


def require(value, detail):
    if not value:
        raise ValueError(detail)


def call(*argv, **options):
    return subprocess.run(argv, check=True, stdout=subprocess.PIPE, **options).stdout


def git(repo, *argv, env=None, **options):
    return call("git", "-C", repo, *argv, env=GIT_ENV if env is None else env, **options)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def seal(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        out.write((json.dumps(value, indent=2, sort_keys=True) + "\n").encode())
    Path(out.name).replace(path)


def api(repo, route):
    return json.loads(call("gh", "api", f"repos/{repo}/{route}"))


def objects():
    repo = HERE / "objects.git"
    if not repo.exists():
        git(HERE, "init", "--bare", "--quiet", repo)
        common = Path(git(ALTERNATE, "rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip())
        (repo / "objects/info/alternates").write_text(str(common / "objects") + "\n")
    return repo


def has(repo, obj):
    return subprocess.run(["git", "-C", repo, "cat-file", "-e", obj], env=GIT_ENV,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0


def ensure(repo, revision, paths=()):
    require(re.fullmatch("[0-9a-f]{40}", revision), "Supply an exact commit")
    missing = []
    if not has(repo, f"{revision}^{{commit}}"):
        git(repo, "fetch", "--no-tags", "--no-write-fetch-head", "--depth=1",
            "--filter=blob:none", REMOTE, revision)
    for name in paths:
        obj = git(repo, "rev-parse", f"{revision}:{name}").decode().strip()
        if not has(repo, obj):
            missing.append(obj)
    if missing:
        git(repo, "fetch", "--no-tags", "--no-write-fetch-head", REMOTE, *sorted(set(missing)))
    require(all(has(repo, f"{revision}:{name}") for name in paths), f"Missing exact inputs for {revision}")


def show(repo, rev, path):
    return git(repo, "show", f"{rev}:{path}")


def replace(data, before, after):
    require(data.count(before) == 1, f"Expected one occurrence of {before[:100]!r}")
    return data.replace(before, after, 1)


def step_span(text, label):
    start = text.index(f"      - name: {label}\n")
    next_step = re.search(r"^      - ", text[start + 1:], re.M)
    return start, start + 1 + next_step.start() if next_step else len(text)


def checkout_setup():
    return f"""      - name: {CHECKOUT}
        if: inputs.kind != 'report'
        uses: actions/checkout@v5
        with:
          ref: ${{{{ github.workflow_sha }}}}
          path: compiler-publisher-workflow
          filter: blob:none
          sparse-checkout-cone-mode: false
          sparse-checkout: /{PROFILE}
          persist-credentials: false
      - name: {INSTALL}
        if: inputs.kind != 'report'
        uses: {INSTALLER}
        env:
          MISE_CEILING_PATHS: ${{{{ github.workspace }}}}/compiler-publisher-workflow
          MISE_DATA_DIR: ${{{{ runner.temp }}}}/compiler-publisher-mise
        with:
          version: {MISE}
          working_directory: {WORKING}
          install_args: {TOOL}
          cache: false
          env: false
          export_path: false
      - name: {BIND}
        if: inputs.kind != 'report'
        working-directory: {WORKING}
        env:
          MISE_CEILING_PATHS: ${{{{ github.workspace }}}}/compiler-publisher-workflow
          MISE_DATA_DIR: ${{{{ runner.temp }}}}/compiler-publisher-mise
        run: |
          set -euo pipefail
          verifier=$(mise which --tool {TOOL} chrono-ci)
          test -x "$verifier"
          mkdir -p "$RUNNER_TEMP/compiler-publisher"
          install -m 0555 "$verifier" "$RUNNER_TEMP/compiler-publisher/chrono-ci"
"""


def gate(label):
    return f"""      - name: {label}
        if: inputs.kind != 'report'
        env:
          GH_TOKEN: ${{{{ github.token }}}}
          CHRONO_PUBLISHER_POLICY: >-
            {json.dumps(POLICY)}
        run: |
          exec "$RUNNER_TEMP/compiler-publisher/chrono-ci" verify-active-publisher \\
            "$COMPILER_PARENT_RUN" "$COMPILER_PARENT_ATTEMPT" "$COMPILER_SOURCE" "$COMPILER_BATCH"
"""


def render(workflow, original):
    text = workflow.decode()
    for label, prefix in ((EARLY, checkout_setup()), (LATE, "")):
        old_start, old_end = step_span(original, label)
        begin, end = step_span(text, label)
        require(text[begin:end] == original[old_start:old_end], f"Original {label} step differs on this base")
        text = text[:begin] + prefix + gate(label) + text[end:]
    return text.encode()


def coordinator(data):
    text = data.decode()
    first = text.index("def verify_parent():\n")
    last = text.index("def main():\n", first)
    text = text[:first] + text[last:]
    text = replace(text, '    mode = parser.add_mutually_exclusive_group(required=True)\n'
                   '    mode.add_argument("--plan", type=Path)\n'
                   '    mode.add_argument("--verify-parent", action="store_true")\n',
                   '    parser.add_argument("--plan", type=Path, required=True)\n')
    text = replace(text, "    if args.verify_parent:\n        verify_parent()\n        return\n", "")
    text = replace(text, "pages=False, deadline=None, page_cache=None", "pages=False, page_cache=None")
    text = replace(text, """            timeout = 120 if deadline is None else min(120, deadline - time.monotonic())
            if timeout <= 0:
                raise TimeoutError(f"deadline for GitHub {endpoint}")
""", "")
    text = replace(text, "capture_output=True, timeout=timeout)", "capture_output=True, timeout=120)")
    text = replace(text, " or (deadline is not None and time.monotonic() + delay >= deadline)", "")
    text = replace(text, "self.api(endpoint, deadline=deadline, page_cache=page_cache,",
                   "self.api(endpoint, page_cache=page_cache,")
    return replace(text, """            if deadline is not None and time.monotonic() + delay >= deadline:
                raise TimeoutError(f"GitHub {endpoint} requires a retry after the parent check deadline: {diagnostic}")
""", "").encode()


def coordinator_tests(data):
    text = data.decode()
    before = text.index("class ParentVerificationTests")
    after = text.index("class ApiTests", before)
    retain = re.search(r"    def test_ordinary_get_.*?(?=\n    def )", text[before:after], re.S)
    require(retain, "Missing generic GET regression test")
    setup = text[before:text.index("    def parent(", before)]
    setup = re.sub(r"        environment = .*?self.enterContext\(patch.dict\(controller.os.environ, environment\)\)\n",
                   "", setup, flags=re.S)
    control = """    def test_permission_denial_is_immediate(self):
        self.run.return_value = self.rejected(403, "X-RateLimit-Remaining: 900\\r\\n")
        with self.assertRaisesRegex(RuntimeError, "HTTP 403"):
            controller.GitHubAPI("owner/repo").api("actions/artifacts/91/zip")
        self.sleep.assert_not_called()
"""
    helper = text[text.index("    def rejected(", before):text.index("    def test_refetches_parent", before)]
    keep = setup.replace("ParentVerificationTests", "GitHubTransportTests") + helper + retain.group() + "\n" + control
    return (text[:before] + keep + "\n\n" + text[after:]).encode()


def registration(data):
    text = data.decode()
    existing, = [line for line in text.splitlines(True) if 'pattern = "Meta/compiler-producer/mise.toml"' in line]
    amended = replace(text, existing, existing.replace("Meta/compiler-producer/mise.toml", PROFILE) + existing)
    tomllib.loads(amended)
    return amended.encode()


def release_fields(row):
    require(set(row) == {"tag", "source", "run", "checksum_manifest", "assets"},
            "Release receipt needs tag, source, run, checksum_manifest and assets")
    require(re.fullmatch(r"v\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?", row["tag"]), "Invalid release tag")
    require(re.fullmatch("[0-9a-f]{40}", row["source"]), "Invalid release source")
    require(type(row["run"]) is int and row["run"] > 0, "Invalid first-attempt release run")
    require(set(row["assets"]) == ASSETS and all(re.fullmatch("[0-9a-f]{64}", value)
            for value in [row["checksum_manifest"], *row["assets"].values()]), "Invalid release asset inventory")
    return row


def profile(release, urls=None):
    tag = release["tag"]
    lines = [f'# Source {release["source"]}', f'[tools."{TOOL}"]',
             f'version = "{tag[1:]}"', 'bin = "chrono-ci"', 'headers = { "Cache-Control" = "no-cache" }']
    for platform, suffix in PLATFORMS.items():
        asset = f"chrono-ci-{suffix}"
        url = (urls[asset] if urls else
               f"https://github.com/{UPSTREAM}/releases/download/{tag}/{asset}?download="
               + "{{ now() | date(format='%s') }}")
        lines.extend(["", f'[tools."{TOOL}".platforms.{platform}]', f'url = "{url}"',
                      f'checksum = "sha256:{release["assets"][asset]}"'])
    return ("\n".join(lines) + "\n").encode()


def production(repo, base, candidate_profile):
    ensure(repo, base, SCOPED - {PROFILE})
    require(not has(repo, f"{base}:{PROFILE}"), "Base already has a publisher verifier profile")
    captured = (PARENT / (SOURCE["blobs"][SOURCE["original_workflow"]][WORKFLOW] + ".yml")).read_text()
    return {WORKFLOW: render(show(repo, base, WORKFLOW), captured),
            COORDINATOR: coordinator(show(repo, base, COORDINATOR)),
            TEST: coordinator_tests(show(repo, base, TEST)),
            FILEMAP: registration(show(repo, base, FILEMAP)),
            PROFILE: candidate_profile}


def commit(repo, parent, files, message):
    time = git(repo, "show", "-s", "--format=%cI", parent).decode().strip()
    env = GIT_ENV | {
        "GIT_AUTHOR_NAME": "Codex", "GIT_AUTHOR_EMAIL": "codex@users.noreply.github.com",
        "GIT_COMMITTER_NAME": "Codex", "GIT_COMMITTER_EMAIL": "codex@users.noreply.github.com",
        "GIT_AUTHOR_DATE": time, "GIT_COMMITTER_DATE": time,
    }
    with tempfile.TemporaryDirectory(dir=HERE) as folder:
        env["GIT_INDEX_FILE"] = str(Path(folder) / "index")
        git(repo, "read-tree", parent, env=env)
        for path, data in sorted(files.items()):
            blob = git(repo, "hash-object", "-w", "--stdin", input=data).decode().strip()
            git(repo, "update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", env=env)
        tree = git(repo, "write-tree", env=env).decode().strip()
        return git(repo, "commit-tree", tree, "-p", parent, "-m", message, env=env).decode().strip()


def changed(repo, before, after):
    return set(git(repo, "diff-tree", "--no-commit-id", "--name-only", "-r", before, after).decode().splitlines())


def captured(repo):
    original = SOURCE["original_workflow"]
    ensure(repo, original, (WORKFLOW, COORDINATOR))
    ensure(repo, SOURCE["source_checked_out"])
    ensure(repo, SOURCE["current_dev"], (WORKFLOW, COORDINATOR))
    result = {}
    for path, extension in ((WORKFLOW, "yml"), (COORDINATOR, "py")):
        blob = SOURCE["blobs"][original][path]
        local = (PARENT / f"{blob}.{extension}").read_bytes()
        for revision in (original, SOURCE["current_dev"]):
            require(git(repo, "rev-parse", f"{revision}:{path}").decode().strip() == blob
                    and show(repo, revision, path) == local, f"Capture failed for {revision}:{path}")
        result[extension] = local.decode()
    files = ("original-job.json", "parent-original.json", "parent-completed.json", "original-transient-controls.json")
    for name in files:
        result[name] = json.loads((PARENT / name).read_bytes())
    sha_fields = {name: sha((PARENT / name).read_bytes()) for name in files}
    observation = result["parent-original.json"]
    require(sha_fields["original-job.json"] == observation["original_job_sha256"], "Original job digest differs")
    log = gzip.decompress((ROOT / SOURCE["log"]).read_bytes())
    require(sha(log) == SOURCE["log_sha256"] == observation["original_log_sha256_uncompressed"],
            "Original job log differs")
    checkpoint = (HERE / "inputs/checkpoint.zip").read_bytes()
    checkpoint_digest = sha(checkpoint)
    require(all(chunk in log for chunk in (b'--verify-parent', b'compiler-checkpoint-',
                SOURCE["source_checked_out"].encode(), checkpoint_digest.encode(), b'Artifact ID is 16087289596')),
            "Original job did not record the captured checkpoint")
    result["checkpoint.zip"] = base64.b64encode(checkpoint).decode()
    result["capture_sha256"] = sha_fields | {"job-log-uncompressed": sha(log), "checkpoint.zip": checkpoint_digest}
    return result
