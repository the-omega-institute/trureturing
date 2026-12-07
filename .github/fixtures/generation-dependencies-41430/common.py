"""Git identities and shell extraction shared by staging and replay."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import textwrap

WORKFLOW = ".github/workflows/ci-lean-generation-compile.yml"
CI = ".github/workflows/ci-current.yml"
FIXTURE = ".github/fixtures/generation-dependencies-41430"
PIN = "Meta/publication-dependency-cache/mise.toml"
LOCK = "Meta/tools-release.json"
INSTALLER = ".github/scripts/install-tools.py"
WRAPPER = ".github/scripts/install-report-tools.sh"
PREPARE = ".github/actions/lean-compile-layer/prepare-dependencies.sh"
REG = ".config/mise/conf.d/reg-interface.toml"
LEGACY = "tools/scripts/worktree/lean_actions.py"
INSTALL = "      - name: Install the source's pinned tools"
PREP = "      - name: Prepare the pinned mathlib dependencies"
KEYS = "      - id: keys"
NARROW = "inputs.kind == 'report' || steps.assignment.outputs.assemble_only == 'true' || hashFiles('Meta/tools-release.json') != ''"
COMPLETE = "hashFiles('Meta/tools-release.json') != ''"
HISTORICAL = "${{ inputs.source != github.workflow_sha && hashFiles('Meta/publication-dependency-cache/mise.toml') == '' }}"
REPO = "the-omega-institute/trureturing"
REMOTE = f"https://github.com/{REPO}.git"
LEAN_REPO = "the-omega-institute/trureturing-harness-lean"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(*args, **kwargs):
    return subprocess.check_output([str(arg) for arg in args], **kwargs)


def git(repo, *args, **kwargs):
    return run("git", "-C", repo, *args, **kwargs)


def show(repo, revision, path):
    return git(repo, "show", f"{revision}:{path}")


def entries(repo, revision, *paths):
    return dict((path, header.split()[2]) for header, path in
                (line.split("\t", 1) for line in git(repo, "ls-tree", "-r", revision, "--", *paths).decode().splitlines()))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def seal(path, value):
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=path.name + ".", suffix=".tmp", delete=False) as fout:
        fout.write(json_bytes(value))
        fout.flush()
        os.fsync(fout.fileno())
    Path(fout.name).replace(path)


def api(route, repo=REPO):
    return json.loads(run("gh", "api", "--method", "GET", f"repos/{repo}/{route}"))


def oid(value):
    require(re.fullmatch(r"[0-9a-f]{40}", value), f"Expected a full commit SHA: {value!r}")
    return value


def changed(repo, old, new):
    return git(repo, "diff-tree", "-r", "--no-commit-id", "--name-only", old, new, "--").decode().splitlines()


def step(workflow, name):
    marker = name + "\n"
    require(workflow.count(marker) == 1, f"Expected exactly one workflow step: {name}")
    return workflow.split(marker, 1)[1].split("\n      - ", 1)[0]


def script(workflow, name):
    return textwrap.dedent(step(workflow, name).split("        run: |\n", 1)[1]) + "\n"


def guard(workflow):
    conditions = [line.removeprefix("        if: ") for line in step(workflow, INSTALL).splitlines()
                  if line.startswith("        if: ")]
    require(conditions in ([], [NARROW], [COMPLETE]), f"Unknown source installer guard: {conditions}")
    return conditions[0] if conditions else None
