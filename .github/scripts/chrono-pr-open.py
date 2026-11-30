"""Open or reuse a PR and dispatch its existing waiting entry."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
GH = ROOT / ".github/scripts/chrono-pr-gh.py"
POLICY = ROOT / ".github/scripts/chrono-pr-open-policy.rs"
PIN = ROOT / ".config/mise/conf.d/chrono-pr.toml"
HEAD_QUERY = """query($owner:String!,$repo:String!,$ref:String!){
  repository(owner:$owner,name:$repo){nameWithOwner ref(qualifiedName:$ref){target{... on Commit{oid}}}}}"""


def positive(value):
    if not re.fullmatch("[1-9][0-9]*", value):
        raise ValueError("expected a positive timeout in seconds")
    return int(value)


def executable(stage):
    pins = tomllib.loads(PIN.read_text())["tools"]["http:chrono-pr"]["platforms"]
    key = {("Darwin", "arm64"): "macos-arm64", ("Linux", "x86_64"): "linux-x64"}[
        platform.system(), platform.machine()]
    subprocess.run(["mise", "install", "http:chrono-pr"], check=True, cwd=ROOT, stdout=sys.stderr)
    source = subprocess.check_output(["mise", "which", "chrono-pr"], text=True, cwd=ROOT).strip()
    target = stage / "chrono-pr"
    shutil.copyfile(source, target)
    with target.open("rb") as stream:
        if "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest() != pins[key]["checksum"]:
            raise ValueError("installed chrono-pr differs from the repository pin")
    target.chmod(0o700)
    return target


def main():
    env = os.environ
    head = env["OPEN_HEAD"]
    message = Path(env["OPEN_MESSAGE"]).read_bytes()
    title, _, body = message.partition(b"\n")
    if not title.strip() or not head:
        raise ValueError("expected a head branch and a message with a title")
    title = title.decode()
    body.decode()
    config = json.loads((ROOT / ".chrono-harness/pr.json").read_text())
    repo = env.get("PR_OPEN_REPO") or config["repository"]
    base = env.get("PR_OPEN_BASE") or config["base"]
    draft = env["OPEN_DRAFT"] == "1"
    auto = env["OPEN_AUTO_MERGE"] == "1"
    timeout = positive(env.get("PR_OPEN_TIMEOUT_SECONDS") or "60")
    watch = positive(env.get("OPEN_WATCH_TIMEOUT") or "4200")
    interval = positive(env.get("OPEN_WATCH_INTERVAL") or "10")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
        raise ValueError("invalid target repository")
    owner, name = repo.split("/")
    if ":" in head:
        owner, branch = head.split(":", 1)
    else:
        branch = head
    result = subprocess.check_output([GH, "api", "graphql", "-f", "query=" + HEAD_QUERY,
                                      "-f", "owner=" + owner, "-f", "repo=" + name,
                                      "-f", "ref=refs/heads/" + branch], timeout=timeout)
    reply = json.loads(result)
    remote = reply["data"]["repository"]
    if reply.get("errors") or remote["nameWithOwner"] != owner + "/" + name:
        raise ValueError("could not resolve the requested head repository")
    sha = remote["ref"]["target"]["oid"]
    if not re.fullmatch("[0-9a-f]{40}", sha):
        raise ValueError("invalid remote branch SHA")

    build = ROOT / "build/chrono-pr-open"
    build.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as temporary:
        stage = Path(temporary)
        binary = executable(stage)
        config.update(repository=repo, base=base, gh=str(GH), api_timeout_seconds=timeout)
        (stage / "config.json").write_text(json.dumps(config))
        (stage / "body").write_bytes(body)
        policy = stage / "open-policy"
        subprocess.run(["rustc", "+1.95.0", "--edition=2021", POLICY, "-o", policy], check=True)
        args = [binary, "pr-open", "--host-root", ROOT, "--config", (stage / "config.json").relative_to(ROOT),
                "--head", head, "--head-sha", sha, "--title", title, "--body-file", stage / "body"]
        if draft:
            args.append("--draft")
        run = subprocess.run(args, stdout=subprocess.PIPE)
        receipt = json.loads(run.stdout)
        if run.returncode:
            print(receipt.get("error") or receipt.get("outcome"), file=sys.stderr)
            return run.returncode
        number = receipt["pr"]
        if (receipt.get("schema") != "chrono-pr-result/v3" or receipt.get("command") != "pr-open"
                or receipt.get("repository") != repo or receipt.get("base") != base
                or receipt.get("expected_head") != sha or receipt.get("observed_head") != sha
                or receipt.get("pr_state") != "OPEN" or receipt.get("outcome") not in {"opened", "existing"}
                or type(number) is not int or number < 1 or type(receipt.get("draft")) is not bool):
            raise ValueError("invalid chrono-pr creation receipt")
        flags = (True, auto, draft, receipt["draft"])
        action = subprocess.check_output([policy, *[str(int(flag)) for flag in flags]], text=True).strip()
        if action == "merge":
            subprocess.run([GH, "pr", "merge", str(number), "--repo", repo, "--auto", "--merge",
                            "--match-head-commit", sha], check=True, timeout=timeout)
        elif action != "skip":
            raise ValueError("unrecognized auto-merge decision")
        print(number, flush=True)
        if draft:
            return 0
    return subprocess.run(["make", "--no-print-directory", "pr-watch", "PR=" + str(number), "HEAD_SHA=" + sha,
                           "WATCH_TIMEOUT_SECONDS=" + str(watch), "WATCH_INTERVAL_SECONDS=" + str(interval)],
                          cwd=ROOT).returncode


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, TypeError, KeyError, OSError, subprocess.SubprocessError) as error:
        print(f"pr-open: {error}", file=sys.stderr)
        sys.exit(2)
