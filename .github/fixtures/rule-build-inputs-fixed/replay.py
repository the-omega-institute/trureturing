"""Replay the repository's public gate against present and absent rule build inputs."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

if sys.platform == "darwin" and sys.version_info < (3, 11):
    python = shutil.which("python3.14")
    if python is None:
        raise RuntimeError("The host install-tools recipe uses Python 3.11+ hashlib.file_digest")
    env = os.environ | {"PATH":str(Path(python).parent) + os.pathsep + os.environ["PATH"]}
    os.execve(python, [python, __file__, *sys.argv[1:]], env)
if len(sys.argv) == 1:
    host = Path.cwd()
    out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
    revisions = [os.environ[name] for name in ("TEST_HOST_BASE", "TEST_HOST_CANDIDATE", "TEST_HOST_ROLLBACK")]
else:
    host, out = map(Path, sys.argv[1:3])
    revisions = sys.argv[3:6]
out.mkdir(parents=True, exist_ok=True)
env = os.environ | {
    "MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(host.parent),
    "SCRIBE_DOTNET": str(Path(shutil.which("dotnet")).resolve()),
    "GIT_AUTHOR_NAME": "Gate fixture", "GIT_AUTHOR_EMAIL": "fixture@localhost",
    "GIT_COMMITTER_NAME": "Gate fixture", "GIT_COMMITTER_EMAIL": "fixture@localhost",
    "MSBUILDDISABLENODEREUSE": "1", "DOTNET_CLI_USE_MSBUILD_SERVER": "0", "UseSharedCompilation": "false",
}
env.pop("TRURETURING_RULE_BUILD_INPUTS", None)
for key, name in [("MISE_DATA_DIR","mise-data"), ("MISE_CACHE_DIR","mise-cache"), ("MISE_STATE_DIR","mise-state")]:
    env[key] = str(out.parent / name)

def git(*args, data=None, index=False):
    e = env | {"GIT_INDEX_FILE": str(out / "fixture.index")} if index else env
    return subprocess.check_output(["git", *args], cwd=host, input=data, env=e)

def oid(*args, **kw):
    return git(*args, **kw).decode().strip()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def save(path, record):
    tmp = path.with_suffix(".part")
    tmp.write_text(json.dumps(record, indent=2) + "\n")
    tmp.replace(path)

def missing_fixture(revision):
    path = "Meta/engineering-projects.json"
    doc = json.loads(git("show", revision + ":" + path))
    assert absent not in doc["rule_build_inputs"] and not (host / absent).exists()
    doc["rule_build_inputs"].insert(0, absent)
    new_input = (json.dumps(doc, indent=2, ensure_ascii=False) + "\n").encode()
    marker = out / (revision + "-missing.json")
    if marker.exists():
        result = json.loads(marker.read_bytes())["commit"]
    else:
        oid("read-tree", revision, index=True)
        blob = oid("hash-object", "-w", "--stdin", data=new_input)
        oid("update-index", "--cacheinfo", "100644," + blob + "," + path, index=True)
        tree = oid("write-tree", index=True)
        result = oid("commit-tree", tree, "-p", revision, "-m", "Replay an absent registered source input")
        save(marker, {"commit":result})
    assert oid("rev-parse", result + "^") == revision and git("show", result + ":" + path) == new_input
    return result

def prefixed(lines, marker):
    return [json.loads(line[len(marker):]) for line in lines if line.startswith(marker)]

def replay(label, mode, revision):
    commit = missing_fixture(revision) if label == "absent" else revision
    assert not oid("status", "--porcelain")
    git("switch", "--quiet", "--detach", commit)
    raw = git("show", commit + ":" + changed)
    assert path.read_bytes() == raw
    prefix = out / (mode + "-" + label)
    record = prefix.with_suffix(".json")
    if record.exists():
        row = json.loads(record.read_bytes())
        assert row["commit"] == commit and row["input"] == digest(raw + b"\n")
        return row
    try:
        path.write_bytes(raw + b"\n")
        with prefix.with_suffix(".stdout").open("wb") as stdout, prefix.with_suffix(".stderr").open("wb") as stderr:
            p = subprocess.run(["make", "gate", "BASE=" + commit, "PURPOSE=pull-request"], env=env, cwd=host, stdout=stdout, stderr=stderr)
    finally:
        assert path.read_bytes() == raw + b"\n"
        path.write_bytes(raw)
    lines = prefix.with_suffix(".stdout").read_bytes().splitlines()
    plan, = prefixed(lines, b"CI_LOCAL ")
    assert plan["base"] == commit and plan["source-delta"] and not plan["hits"]["omega-consumer"], plan
    checks = prefixed(lines, b"CI_CHECK ")
    commands = prefixed(lines, b"CI_COMMAND ")
    source_cmd, = [c for c in commands if c["check"] == "source"]
    assert source_cmd["argv"][-4:] == ["check-source", "--current", "--protected-base", commit]
    source, = [c for c in checks if c["check"] == "source"]
    judgments = [line for line in lines if line.startswith(b'{"executed":')]
    errors = [line.decode() for line in prefix.with_suffix(".stderr").read_bytes().splitlines() if line.startswith(b"INFRASTRUCTURE_FAILURE")]
    if label == "present":
        assert source["status"] == "success" and judgments, (source,errors)
        assert {"SL-003","SL-015"}.issubset(json.loads(judgments[0])["executed"])
    else:
        assert source["raw_exit"] == 2 and p.returncode == 2, (source,p.returncode,errors)
        assert any("registered rule build input is absent: " + absent in e for e in errors), errors
    row = dict(mode=mode, revision=revision, commit=commit, case=label, input=digest(raw + b"\n"),
               exit=p.returncode, plan={k:v for k,v in plan.items() if k not in ("base","candidate")},
               checks=checks, judgments=[{"bytes":len(j),"sha256":digest(j),"findings":len(json.loads(j)["diagnostics"])} for j in judgments],
               errors=errors, lean=[l.decode() for l in lines if l.startswith(b"CI_PR_LEAN ")])
    save(record,row)
    print(mode, label, source, row["exit"], row["judgments"], flush=True)
    return row

changed = "Meta/ci-checks.json"
absent = "Meta/missing-registered-gate-input.txt"
path = host / changed
if len(revisions) == 1:
    assert not oid("status", "--porcelain") and oid("rev-parse","HEAD") == revisions[0]
    try:
        replay("absent","original",revisions[0])
    finally:
        assert not oid("status", "--porcelain")
        git("switch","--quiet","--detach",revisions[0])
    sys.exit(0)
for before, after in zip(revisions, revisions[1:]):
    assert oid("rev-parse", after + "^") == before
assert oid("diff", "--name-only", *revisions[1:]) == "Makefile"
rows = []
for mode, revision in zip(("original", "candidate", "rollback"), revisions, strict=True):
    for label in ("present", "absent"):
        rows.append(replay(label, mode, revision))
assert not oid("status", "--porcelain")
git("switch", "--quiet", "--detach", revisions[0])
for label in ("present", "absent"):
    group = [{k:v for k,v in row.items() if k not in ("mode","revision","commit")} for row in rows if row["case"] == label]
    assert group[0] == group[1] == group[2], group
save(out / "results.json", rows)
