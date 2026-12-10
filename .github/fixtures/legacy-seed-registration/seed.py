"""Replay the original converter tests and the current shard Action's seed contract."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ACTION = ".github/actions/lean-cache-shards/run.mjs"
TEST = ".github/actions/lean-cache-shards/test-generation.mjs"
SURVIVING = "Lake seeds require PR opt-in and admit the Omega plan’s pinned compiler version"
REMOVED = ("latest-seed", "restore-seed", "migrate-seed")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def invoke(directory, output, label, command, env):
    result = subprocess.run(command, cwd=directory, capture_output=True, env=env, timeout=300)
    for stream in ("stdout", "stderr"):
        (output/f"{label}.{stream}").write_bytes(getattr(result, stream))
    return result


def historical(root, output, env, config):
    fixtures = config["seed"]["tests"]
    assert all(digest(HERE/name) == sha for name, sha in fixtures.items())
    env = env | {"PYTHONPATH": str(HERE), "PYTHONDONTWRITEBYTECODE": "1"}
    cmd = [sys.executable, "-B", "-m", "unittest", "-v", "test_lean_generation_seed"]
    result = invoke(root, output, "legacy", cmd, env)
    assert result.returncode == 0 and b"Ran 9 tests" in result.stderr and result.stderr.rstrip().endswith(b"OK"), result.stderr[-1800:]
    held = output/"held-converter"
    source = root/config["pattern"]
    source.rename(held)
    try:
        broken = invoke(root, output, "withdrawn-converter", cmd, env)
        assert broken.returncode == 1 and b"No module named 'lean_generation_seed'" in broken.stderr
    finally:
        held.rename(source)
    restored = invoke(root, output, "restored-converter", cmd, env)
    assert restored.returncode == 0 and b"Ran 9 tests" in restored.stderr and restored.stderr.rstrip().endswith(b"OK")
    (output/"historical-seed.json").write_text(json.dumps(dict(cases=9, exits=[0, 1, 0], converter=digest(source)))+"\n")


def retired(root, output, config):
    output.mkdir()
    action = root/ACTION
    assert digest(action) == config["seed"]["action"] and digest(root/TEST) == config["seed"]["suite"]
    env = os.environ | {"GITHUB_WORKSPACE":str(root), "PYTHONDONTWRITEBYTECODE":"1"}
    exits = {}
    for operation in REMOVED:
        result = invoke(root, output, operation, ["node", action, operation], env)
        assert result.returncode == 1 and result.stderr.splitlines() == [b"LEAN_ACTIONS_SHARDS invalid Actions shard operation or state"], (operation,result.stderr)
        exits[operation] = result.returncode
    case = invoke(root, output, "surviving", ["node", "--test", "--test-reporter=tap", "--test-name-pattern", SURVIVING, TEST], env)
    assert case.returncode == 0 and SURVIVING.encode() in case.stdout and b"# pass 1" in case.stdout, (case.stdout[-2500:],case.stderr)
    observed = dict(exits=exits, action=digest(action), suite=digest(root/TEST), surviving=SURVIVING)
    (output/"current-seed.json").write_text(json.dumps(observed)+"\n")


def verify_evidence(receipt, output, bound):
    assert receipt == dict(exits=dict.fromkeys(REMOVED,1), action=bound["action"], suite=bound["suite"], surviving=SURVIVING)
    assert all((output/(op+".stderr")).read_bytes().splitlines() == [b"LEAN_ACTIONS_SHARDS invalid Actions shard operation or state"] for op in REMOVED)
    assert SURVIVING.encode() in (output/"surviving.stdout").read_bytes()


def historical_check(archive, config, runner):
    assert json.loads(archive.read("historical-seed.json")) == dict(cases=9, exits=[0,1,0], converter=config["legacy_sha256"])
    for label in ("legacy","restored-converter"):
        report=archive.read(label+".stderr")
        assert b"Ran 9 tests" in report and report.rstrip().endswith(b"OK")
    assert b"No module named 'lean_generation_seed'" in archive.read("withdrawn-converter.stderr")
