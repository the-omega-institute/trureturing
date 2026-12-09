"""Replay both installed search tracks against recorded issue titles and the broker's test transport."""
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
import tempfile


controls = Path(__file__).resolve().parent
contract = json.loads((controls / "contract.json").read_bytes())
host = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "search-pipeline-evidence"
out.mkdir()
work = Path(tempfile.mkdtemp(dir=out.parent))
pipeline = host / "tools/scripts/agent/openproblem/pipeline/gptpro-search.sh"
wrapper = pipeline.parent.parent / "render-search-brief.sh"
renderer = host / ".config/mise/conf.d/search-brief.toml"
broker = host / ".config/mise/conf.d/nyx-broker.toml"
pin = host / "Meta/tools-release.json"
environment = os.environ | dict(MISE_DATA_DIR=str(work / "mise-data"), MISE_CACHE_DIR=str(work / "mise-cache"),
    MISE_STATE_DIR=str(work / "mise-state"), MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_CEILING_PATHS=str(host.parent),
    MISE_YES="1", PYTHONDONTWRITEBYTECODE="1")
digest = lambda data: hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=host)


def put(path, data, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    path.chmod(mode)


def install(label, revision, release, entry=pipeline):
    git("checkout", "--detach", "-q", revision)
    assert json.loads(pin.read_bytes()) == release
    step = subprocess.run(["make", "install-tools"], env=environment, capture_output=True, timeout=1200)
    for stream in ("stdout", "stderr"):
        (out / f"{label}-install.{stream}").write_bytes(getattr(step, stream))
    assert step.returncode == 0, step.stderr[-1200:]
    assert (host / "tools/.release-sha256").read_text().strip() == release["sha256"]
    archive = host / "build/tools-releases" / (release["sha256"] + ".tar.gz")
    with archive.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == release["sha256"]
    return dict(head=revision, archive=release["sha256"], script=digest(entry.read_bytes()))


def tracks(label, expected=0):
    run = work / label
    run.mkdir()
    scratch = run / "scratch"
    briefs = scratch / "briefs"
    put(briefs / "search-selection-block.md", "selection Ω\n".encode())
    put(briefs / "search-exclusions-compact.md", "excluded Ω\n".encode())
    fixture = runpy.run_path(str(host / "tools/scripts/agent/nyx/test_nyx.py"))
    transport = run / "transport"
    put(transport / "nyxid", fixture["FAKE_NYXID"].encode(), 0o755)
    put(transport / "listing.json", fixture["listing"](("selected", True, 6)).encode())
    put(transport / "stream.sse", fixture["GOOD_STREAM"].encode())
    env = environment | dict(PATH=str(work / "shims") + os.pathsep + environment["PATH"],
        SYSTEM_GH=shutil.which("gh"),
        OP_STATE=str(run / "state"), OP_SCRATCH=str(scratch), OP_NAME_PREFIX="paired-", SSHX_HOME=str(run / "sshx"),
        OP_LOCK_ROUNDS="1", OP_POLL_SECONDS="0", NYX_CLI=str(transport / "nyxid"), FAKE_DIR=str(transport),
        NYX_RECONNECT_ATTEMPTS="0", BRIEF_QUERIES=str(controls),
        GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="url." + str(host) + ".insteadOf", GIT_CONFIG_VALUE_0=origin)
    results = {}
    for track, options in (("deep", []), ("quick", ["2611-2612"])):
        calls = transport / "calls.jsonl"
        calls.unlink(missing_ok=True)
        step = subprocess.run(["bash", pipeline, track, track, *options], env=env, cwd=work,
                              capture_output=True, timeout=300)
        for stream in ("stdout", "stderr"):
            (out / f"{label}-{track}.{stream}").write_bytes(getattr(step, stream))
        assert step.returncode == expected, (label, track, step.returncode, step.stderr[-1200:])
        brief = briefs / f"gptpro-search-{track}.md"
        if expected:
            assert b"PIPELINE_INPUT_MISSING" in step.stderr and not brief.exists() and not calls.exists()
            results[track] = dict(exit=expected)
            continue
        raw = brief.read_bytes()
        assert b"NYX_OK" in step.stdout and raw.endswith("\nselection Ω\n\nexcluded Ω\n\n".encode())
        requests = [json.loads(line)["argv"] for line in calls.read_text().splitlines()]
        assert len(requests) == 2 and requests[0] == fixture["POOLS_ROUTE"] and requests[1][:-1] == fixture["CHAT_ROUTE"]
        assert json.loads((transport / "request.seen").read_bytes())["messages"][0]["content"].encode() == raw
        answer = scratch / "results" / f"gptpro-search-{track}.out"
        assert answer.read_text() == "Hello, world." and json.loads(answer.with_suffix(".out.status.json").read_bytes())["status"] == "COMPLETE"
        (out / f"{label}-{track}.md").write_bytes(raw)
        results[track] = dict(exit=0, bytes=len(raw), markdown=digest(raw))
    return results


def compare():
    global origin
    base, head = contract["base"], contract["head"]
    assert platform.machine() in ("arm64", "aarch64") and git("rev-parse", "HEAD").decode().strip() == head
    assert git("diff", "--name-only", base, head).decode().splitlines() == ["Meta/tools-release.json"]
    # Both renderers fetch origin/dev. Serve them the same original public commit during replay.
    origin = git("remote", "get-url", "origin").decode().strip()
    put(work / "shims/gh", (controls / "recorded_issues.py").read_bytes(), 0o755)
    put(work / "shims/ps", b"#!/bin/sh\nprintf '1 0 init\\n'\n", 0o755)
    git("update-ref", "refs/heads/dev", base)
    git("update-ref", "refs/remotes/origin/dev", base)
    installs, states = {}, {}
    installs["original"] = install("original", base, contract["previous"])
    states["original"] = tracks("original")
    legacy = wrapper.read_bytes()
    wrapper.unlink()
    states["original-withdrawn"] = tracks("original-withdrawn", 11)
    put(wrapper, legacy, 0o755)
    installs["selected"] = install("selected", head, contract["new"])
    assert installs["selected"]["script"] != installs["original"]["script"] and wrapper.read_bytes() == legacy
    profile = renderer.read_bytes()
    broker_digest = digest(broker.read_bytes())
    wrapper.unlink()
    states["selected"] = tracks("selected")
    put(wrapper, legacy, 0o755)
    renderer.unlink()
    states["rollback"] = tracks("rollback")
    put(renderer, profile)
    wrapper.unlink()
    states["restored"] = tracks("restored")
    put(wrapper, legacy, 0o755)
    assert digest(broker.read_bytes()) == broker_digest and not git("status", "--porcelain")
    assert all(states[label] == states["original"] for label in ("selected", "rollback", "restored"))
    assert states["original"]["deep"]["markdown"] != states["original"]["quick"]["markdown"]
    report = dict(contract=contract, controller=os.environ["GITHUB_SHA"], platform=platform.machine(),
                  renderer=digest(profile), broker=broker_digest, installs=installs, states=states)
    (out / "result.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    compare()
