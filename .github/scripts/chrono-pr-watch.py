"""Consume an already-subscribed GitHub JSONL stream through the repository's chrono-pr pin."""
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
import time
import tomllib
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]
PIN = ROOT / ".config/mise/conf.d/chrono-pr.toml"
POLICY = ROOT / ".github/scripts/chrono-pr-watch-policy.rs"


def required_checks(branch, base):
    if branch.get("name") != base or branch.get("protected") is not True:
        raise ValueError("branch protection not established")
    policy = branch["protection"]["required_status_checks"]
    contexts, checks = policy["contexts"], policy["checks"]
    if not isinstance(contexts, list) or not isinstance(checks, list):
        raise ValueError("missing check lists")
    names = contexts + [row["context"] for row in checks]
    if not names or not all(isinstance(x, str) and x.strip() and x.isprintable() for x in names):
        raise ValueError("empty or malformed required check set")
    return sorted(set(names))


def install_component():
    config = tomllib.loads(PIN.read_text())["tools"]["http:chrono-pr"]
    asset = {("Darwin", "arm64"): "macos-arm64", ("Linux", "x86_64"): "linux-x64"}
    pin = config["platforms"][asset[(platform.system(), platform.machine())]]
    subprocess.run(["mise", "install", "http:chrono-pr"], cwd=ROOT, check=True, stdout=sys.stderr)
    binary = Path(subprocess.check_output(["mise", "which", "chrono-pr"], cwd=ROOT, text=True).strip())
    with binary.open("rb") as stream:
        if "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest() != pin["checksum"]:
            raise ValueError("installed chrono-pr differs from the repository pin")
    return binary


def decide(policy, result, rc, repository, base, number, head, required):
    expected = ["chrono-pr-result/v3", "pr-watch", repository, base, number, head, rc]
    actual = [result.get(key) for key in ("schema", "command", "repository", "base", "pr",
                                          "expected_head", "command_exit_code")]
    rows = sorted((row["name"], row["state"]) for row in result["checks"])
    if any(not isinstance(s, str) or not s.isprintable() for row in rows for s in row):
        raise ValueError("invalid check observation")
    observed_names = [name for name, _ in rows]
    expected_rows = [(name, "SUCCESS") for name in required]
    fields = [result.get("outcome") or "", str(rc), result.get("pr_state") or "",
              result.get("mergeable") or "", json.dumps(result.get("notification_deadline_reached")),
              json.dumps(expected), json.dumps(actual), head, result.get("observed_head") or "",
              json.dumps(required), json.dumps(observed_names), json.dumps(expected_rows), json.dumps(rows),
              *(s for row in rows for s in row)]
    if any(not isinstance(s, str) or "\0" in s for s in fields):
        raise ValueError("invalid observation field")
    run = subprocess.run([policy], input="\0".join(fields), text=True, stdout=subprocess.PIPE)
    if run.returncode not in {0, 1, 4, 69, 124} or not run.stdout.startswith("outcome="):
        raise ValueError("watch decision program failed")
    return run.returncode, run.stdout.rstrip("\n")


def watch(number, head, timeout, api_timeout):
    config = json.loads((ROOT / ".chrono-harness/pr.json").read_text())
    repo = os.environ.get("PR_OPEN_REPO") or config["repository"]
    base = os.environ.get("PR_OPEN_BASE") or config["base"]
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo, re.ASCII) or not base:
        raise ValueError("invalid repository or base")
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build, prefix="pr-watch-") as directory:
        directory = Path(directory)
        policy = directory / "policy"
        subprocess.run(["rustc", "+1.95.0", "--edition=2021", "--crate-name", "chrono_pr_watch",
                        POLICY, "-o", policy], check=True, stdout=sys.stderr)
        binary = install_component()
        end = time.monotonic() + timeout

        def requirements():
            path = f"repos/{repo}/branches/{quote(base, safe='')}"
            remaining = end - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("branch protection read exceeded watch deadline")
            response = subprocess.check_output([config["gh"], "api", path], timeout=min(api_timeout, remaining))
            return required_checks(json.loads(response), base)

        try:
            required = requirements()
        except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError):
            return 69, "outcome=query-unavailable step=required-set attempts=1"
        remaining = math.ceil(end - time.monotonic())
        if remaining <= 0:
            return 69, "outcome=query-unavailable step=snapshot attempts=0"
        config.update(repository=repo, base=base, required_checks=required, api_timeout_seconds=api_timeout,
                      watch_timeout_seconds=remaining)
        config_path = directory / "pr.json"
        config_path.write_text(json.dumps(config))
        proc = subprocess.run([binary, "pr-watch", "--host-root", ROOT, "--config", config_path.relative_to(ROOT),
                               "--pr", str(number), "--head-sha", head, "--until-terminal"],
                              cwd=ROOT, stdout=subprocess.PIPE)
        result = json.loads(proc.stdout)
        if result.get("outcome") == "passed":
            try:
                if requirements() != required or time.monotonic() >= end:
                    raise ValueError("branch protection changed")
            except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError):
                return 69, "outcome=query-unavailable step=required-set attempts=1"
        return decide(policy, result, proc.returncode, repo, base, number, head, required)


def main():
    if len(sys.argv) != 5:
        return 2
    pr, head, timeout, interval = sys.argv[1:]
    api = os.environ.get("PR_OPEN_TIMEOUT_SECONDS") or "60"
    if (not all(re.fullmatch(r"[1-9][0-9]*", s) for s in (pr, timeout, interval, api))
            or not re.fullmatch(r"[0-9a-f]{40}", head) or int(timeout) > 86400 or int(api) > 3600):
        return 2
    try:
        code, receipt = watch(int(pr), head, int(timeout), int(api))
    except (ValueError, OSError, TypeError, KeyError, AttributeError, subprocess.SubprocessError) as error:
        print(f"chrono-pr watch unavailable: {error}", file=sys.stderr)
        code, receipt = 69, "outcome=query-unavailable step=adapter"
    print(f"PR_WATCH_RESULT pr={pr} {receipt} head_sha={head}")
    return code


if __name__ == "__main__":
    sys.exit(main())
