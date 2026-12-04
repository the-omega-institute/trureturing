"""Compare the four actual consumer checkout commands with its pinned historical script."""
from pathlib import Path
import hashlib
import json
import os
import re
import platform
import subprocess
import tarfile
import tempfile
import tomllib

hosted = os.environ.get("CHECKOUT_COMPARISON_HOSTED") == "1"
stage = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay" if hosted else Path(__file__).resolve().parent
stage.mkdir(parents=True, exist_ok=True)
host = Path.cwd() if hosted else stage.parents[1] / "next-entry/host"
asset_platform = "linux-arm64" if hosted else "macos-arm64"
if hosted:
    assert platform.system() == "Linux" and platform.machine() == "aarch64"

dev = "5b715c0d09a69df0fa6ea537214c1de9a08a7a5f"
if hosted:
    subprocess.run(["git","fetch","--no-tags","--no-write-fetch-head","origin",dev],cwd=host,check=True)
pin = json.loads(subprocess.check_output(["git", "show", f"{dev}:Meta/tools-release.json"], cwd=host))
archive = stage.parent / "release/trureturing-tools.tar.gz"
if hosted:
    archive = stage / "inputs/trureturing-tools.tar.gz"
    archive.parent.mkdir(exist_ok=True)
    subprocess.run(["gh","release","download",pin["version"],"-R","the-omega-institute/trureturing-tools",
                    "--pattern",archive.name,"--dir",archive.parent],check=True)
assert hashlib.sha256(archive.read_bytes()).hexdigest() == pin["sha256"]
binaries = {}
sources = {}
for role, config_name in dict(selected="selected", optional="publication", required="required", detected="detected").items():
    config_path = f"Meta/{config_name}-job-checkout/mise.toml"
    source = subprocess.check_output(["git", "show", f"{dev}:{config_path}"], cwd=host, text=True)
    config = tomllib.loads(source)["tools"]["http:chrono-ci"]
    binary = Path.home() / ".local/share/mise/installs/http-chrono-ci" / config["version"] / "chrono-ci"
    if hosted:
        binary = stage / "inputs" / ("chrono-ci-"+role)
        asset = config["platforms"][asset_platform]["url"].rsplit("/",1)[1]
        subprocess.run(["gh","release","download","v"+config["version"],"-R","chrono-harness/chrono-harness-ci",
                        "--pattern",asset,"--output",binary],check=True)
        binary.chmod(0o755)
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    assert config["platforms"][asset_platform]["checksum"] == f"sha256:{digest}"
    binaries[role] = binary
    sources[role] = dict(version=config["version"], source=re.search(r"^# Source ([0-9a-f]{40})", source)[1], platform=asset_platform, sha256=digest)

git_env = dict(os.environ, GIT_AUTHOR_NAME="fixture", GIT_COMMITTER_NAME="fixture",
               GIT_AUTHOR_EMAIL="fixture@invalid", GIT_COMMITTER_EMAIL="fixture@invalid",
               GIT_AUTHOR_DATE="2026-01-01T01:00:00Z", GIT_COMMITTER_DATE="2026-01-01T01:00:00Z")

def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root, env=git_env, text=True).strip()

def observe(folder, role, runtime, case, seed, commits, linked=False):
    repo = folder / "work"
    git(folder, "clone", "-q", "--no-local", str(seed), str(repo))
    checkout, event, candidate, revision, expected, paths, _, _ = case
    git(repo, "checkout", "-q", "--detach", commits[checkout])
    if linked:
        git(repo, "worktree", "add", "-q", "--detach", str(folder / "sibling"), commits["base"])
    if runtime == "chrono":
        for entry in ("ci-entry.sh", "ci_contract.py", "ci_detect.py"):
            (repo / "tools/scripts/workflow" / entry).unlink()
    git(repo, "remote", "set-url", "origin", str(folder / "absent"))
    git(repo, "update-ref", "refs/remotes/stale/legacy", commits["base"])
    manifest = folder / "changed"
    output = folder / "output"
    event_json = folder / "event.json"
    candidate_sha = commits.get(candidate, candidate)
    before_sha = commits.get(revision, revision)
    expected_sha = commits.get(expected, expected)
    if event == "new-branch":
        event = "push"
        event_json.write_text(json.dumps(dict(ref="refs/heads/integration-test", created=True, deleted=False,
            before=before_sha, after=candidate_sha, compare=f"https://github.com/example/repo/commit/{candidate_sha}",
            commits=[{"id":candidate_sha}])))
    output.write_bytes(b"")
    env = {**git_env, "GITHUB_EVENT_NAME":event, "GITHUB_SHA":candidate_sha, "GITHUB_OUTPUT":str(output),
           "GITHUB_EVENT_PATH":str(event_json), "GITHUB_REF":"refs/heads/integration-test", "GITHUB_SERVER_URL":"https://github.com",
           "GITHUB_REPOSITORY":"example/repo"}
    if runtime == "archive":
        env["CI_HIT_PATHS"] = paths
        if event == "pull_request":
            env["CI_PR_HEAD"] = before_sha
        elif event == "push":
            env["CI_PUSH_BEFORE"] = before_sha
        if role == "detected":
            env["CI_EXPECTED_BASE"] = expected_sha
        if role in {"detected", "required"}:
            env["CI_CHANGED_PATHS_FILE"] = str(manifest)
        else:
            env["CI_PUSH_RANGE"] = "candidate" if role == "selected" else "optional"
        command = ["bash", "tools/scripts/workflow/ci-entry.sh"]
    else:
        args = {"selected":[], "optional":[paths], "required":[str(manifest)], "detected":[expected_sha, str(manifest)]}
        command = [binaries[role], f"isolate-{role}-job", event, candidate_sha, before_sha, *args[role]]
    result = subprocess.run(command, cwd=repo, env=env, capture_output=True)
    registered = output.read_bytes() if runtime == "archive" else result.stdout
    return dict(exit=result.returncode, output=registered.decode(), manifest=manifest.read_bytes().hex() if manifest.exists() else None,
                remotes=git(repo, "remote").splitlines(), refs=git(repo, "for-each-ref", "--format=%(refname)", "refs/remotes").splitlines(),
                diagnostic=result.stderr.decode(errors="replace").strip())

zero = "0" * 40
# Each row sets actual checkout, event, advertised candidate and before/head,
# detected base, path scope, expected exit, and expected hit on success.
cases = {
    "required": [
        ("push","push","push","base","","*",0,True),
        ("merge","pull_request","merge","topic","","*",0,True),
        ("push","new-branch","push",zero,"","*",0,True),
        ("push","push","base","base","","*",2,None),
        ("merge","pull_request","merge","base","","*",2,None),
        ("push","push","push","a"*40,"","*",2,None),
    ],
    "detected": [
        ("push","push","push","base","base","*",0,True),
        ("merge","pull_request","merge","topic","base","*",0,True),
        ("push","push","push",zero,"base","*",0,True),
        ("push","push","push","base","push","*",2,None),
        ("merge","pull_request","merge","topic","push","*",2,None),
    ],
    "selected": [
        ("push","push","push",zero,"","*",0,True),
        ("push","push","push","base","","*",0,True),
        ("merge","pull_request","merge","topic","","*",0,True),
        ("push","workflow_dispatch","push","","","*",0,True),
        ("push","push","base","base","","*",2,None),
    ],
    "optional": [
        ("push","push","push","base","","docs/*",0,True),
        ("push","push","push","base","","lib/*",0,False),
        ("push","push","push","base","","*\n!docs/*",0,False),
        ("push","push","push",zero,"","docs/*",0,True),
        ("push","push","push","a"*40,"","lib/*",0,True),
        ("push","workflow_dispatch","push","","","docs/*",0,True),
        ("push","push","base","base","","*",2,None),
    ],
}

with tempfile.TemporaryDirectory(dir=stage) as temp:
    work = Path(temp)
    seed = work / "seed"
    seed.mkdir()
    git(seed, "init", "-q", "-b", "main")
    with tarfile.open(archive) as release:
        for name in ("ci-entry.sh", "ci_contract.py", "ci_detect.py"):
            path = "tools/scripts/workflow/" + name
            dest = seed / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(release.extractfile(path).read())
    git(seed, "add", ".")
    git(seed, "commit", "-qm", "Archive source")
    commits = {"base": git(seed,"rev-parse","HEAD")}
    (seed/"docs").mkdir()
    (seed/"docs/change.txt").write_text("push\n")
    git(seed, "add", ".")
    git(seed, "commit", "-qm", "Push")
    commits["push"] = git(seed,"rev-parse","HEAD")
    git(seed, "switch", "-qc", "topic", commits["base"])
    (seed/"topic.txt").write_text("topic\n")
    git(seed, "add", ".")
    git(seed, "commit", "-qm", "Topic")
    commits["topic"]=git(seed,"rev-parse","HEAD")
    commits["merge"]=git(seed,"commit-tree", "HEAD^{tree}", "-p", commits["base"], "-p", commits["topic"], "-m", "Merge")
    git(seed,"update-ref","refs/heads/merge",commits["merge"])
    rows=[]
    for role, group in cases.items():
        for index, case in enumerate(group):
            observations = {}
            for runtime in ("archive", "chrono"):
                with tempfile.TemporaryDirectory(dir=work) as case_dir:
                    observations[runtime] = observe(Path(case_dir), role, runtime, case, seed, commits)
            old, new = observations.values()
            check = ["exit","output","manifest","remotes","refs"]
            equal = all(old[key] == new[key] for key in check)
            expected = old["exit"] == case[-2]
            if case[-1] is not None:
                expected = expected and f"hit={str(case[-1]).lower()}\n" in old["output"] and not old["remotes"] and not old["refs"]
            rows.append(dict(role=role,index=index,case=case,observations=observations,equal=equal,expected=expected))
            print(role,index,old["exit"],new["exit"],equal,expected,flush=True)
    linked = {}
    for runtime in ("archive", "chrono"):
        with tempfile.TemporaryDirectory(dir=work) as case_dir:
            linked[runtime] = observe(Path(case_dir),"selected",runtime,cases["selected"][1],seed,commits,linked=True)
    assert linked["archive"]["exit"] == 0 and not linked["archive"]["remotes"]
    assert linked["chrono"]["exit"] == 2 and linked["chrono"]["remotes"] == ["origin"]
    assert "linked worktrees" in linked["chrono"]["diagnostic"]
    report=dict(dev=dev,pin=pin,chrono=sources,commits=commits,rows=rows,linked_checkout_control=linked)
    (stage/"checkout-observations.json").write_text(json.dumps(report,indent=2)+"\n")
    if hosted:
        for asset in (stage / "inputs").iterdir():
            asset.unlink()
        (stage / "inputs").rmdir()
    assert all(row["equal"] and row["expected"] for row in rows), [(r["role"],r["index"]) for r in rows if not r["equal"] or not r["expected"]]
