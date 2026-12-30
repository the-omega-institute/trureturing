"""Read protected Report history and check archives."""

import atexit
from functools import cache
import json
import os
from pathlib import Path
import re
import subprocess
from threading import Lock
import time
import tomllib


PREFIX = "lean-modules-"


def first_parents(tip, marker, *, api, deadline):
    """Pass the caller's comparison and remaining read budget to the pinned reader."""
    reader = os.environ.get("TRURETURING_REPORT_COMPILER", "")
    if not os.path.isabs(reader):
        raise ValueError("Report history requires an absolute TRURETURING_REPORT_COMPILER path")

    def remaining_ms():
        millis = int((deadline - time.monotonic()) * 1000)
        if millis <= 0:
            raise TimeoutError("Report history deadline exhausted")
        return millis

    comparison = None
    if marker is not None and marker != tip:
        remaining_ms()
        comparison = api(f"compare/{marker}...{tip}?per_page=1")
    payload = json.dumps(comparison)
    command = [reader, "report-history", tip, str(remaining_ms())]
    if marker is not None:
        command.append(marker)
    # The reader owns Git's process group and must reap it on timeout.
    result = subprocess.run(command, input=payload, text=True, capture_output=True)
    if result.returncode:
        reason = result.stderr.strip() or f"exit {result.returncode}"
        raise ValueError(f"report-history failed for {tip}: {reason}")
    history = json.loads(result.stdout)
    if not isinstance(history, list) or not all(isinstance(item, str) for item in history):
        raise ValueError("report-history expected a JSON array of strings")
    if time.monotonic() >= deadline:
        raise TimeoutError("Report history deadline exhausted")
    return history


@cache
def _standalone_facts_reader():
    # The seed can already have a different build of this executable on PATH.
    profile = Path(__file__).resolve().parents[2] / "Meta/report-publisher-facts"
    tool = "trureturing-compiled-judge-runtime"
    package = "http:" + tool
    with (profile / "mise.toml").open("rb") as config:
        version = tomllib.load(config)["tools"][package]["version"]
    if not isinstance(version, str) or not version.strip():
        raise ValueError("missing Report publisher facts version")
    env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
               MISE_CEILING_PATHS=str(profile.parent), MISE_TRUSTED_CONFIG_PATHS=str(profile))
    runtime = subprocess.check_output(["mise", "-q", "-C", profile, "exec", package, "--",
                                       "mise", "-q", "which", tool, "--tool", f"{package}@{version}"],
                                      env=env, text=True).strip()
    if not os.path.isabs(runtime):
        raise ValueError("expected an absolute Report publisher facts path")
    return runtime


@cache
def _archive_checks(runtime):
    # Reuse one reader per worker, including large restores with many tiny archives.
    child = subprocess.Popen([runtime, "report-archive-checks"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, text=True, encoding="utf-8")
    lock = Lock()

    @atexit.register
    def close():
        child.stdin.close()
        child.stdout.close()
        child.wait()

    def check(operation, request):
        with lock:
            print(json.dumps([operation, request], separators=(",", ":")), file=child.stdin, flush=True)
            return json.loads(child.stdout.readline())
    return check


REPORT_TAG = re.compile(r"lean-modules-([0-9a-f]{40})-report")
OWNER_LAYOUT = "report-compiler-owners-v1.json"
