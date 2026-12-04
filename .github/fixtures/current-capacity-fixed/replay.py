"""Replay the actual committed capacity thresholds through make test at all three revisions."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

if len(sys.argv) == 1:
    host = Path.cwd()
    out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
    base, head, rollback = (os.environ[key] for key in ("TEST_HOST_BASE", "TEST_HOST_CANDIDATE", "TEST_HOST_ROLLBACK"))
else:
    host = Path(sys.argv[1]).resolve()
    out = Path(sys.argv[2]).resolve()
    base, head, rollback = sys.argv[3:6]
out.mkdir(parents=True, exist_ok=True)
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(host.parent),
                    "SCRIBE_DOTNET": str(Path(shutil.which("dotnet")).resolve()),
                    "MSBUILDDISABLENODEREUSE": "1", "DOTNET_CLI_USE_MSBUILD_SERVER": "0",
                    "GIT_AUTHOR_NAME": "Capacity fixture", "GIT_AUTHOR_EMAIL": "fixture@localhost",
                    "GIT_COMMITTER_NAME": "Capacity fixture", "GIT_COMMITTER_EMAIL": "fixture@localhost"}
for key, subdir in [("MISE_CACHE_DIR", "cache"), ("MISE_DATA_DIR", "data"), ("MISE_STATE_DIR", "state")]:
    env[key] = str(out.parent / ("mise-" + subdir))

def git(*args, data=None, index=None):
    bound = env if index is None else env | {"GIT_INDEX_FILE": str(index)}
    return subprocess.check_output(["git", *args], cwd=host, env=bound, input=data)

def oid(*args, **kwargs):
    return git(*args, **kwargs).decode().strip()

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def record(path, obj):
    part = path.with_suffix(".part")
    part.write_text(json.dumps(obj, indent=2) + "\n")
    part.replace(path)

assert oid("rev-parse", head + "^") == base
assert oid("diff", "--name-only", head, rollback) == "Makefile"
original = git("show", base + ":.editorconfig")
assert original.endswith(b"\n") and original.count(b"\n") < 800
rows = []
for mode, revision in [("original", base), ("candidate", head), ("rollback", rollback)]:
    assert git("show", revision + ":.editorconfig") == original
    manifest = json.loads(git("show", revision + ":Meta/ci-checks.json"))
    rule, = [rule for rule in manifest["checks"] if rule["id"] == "SL-003"]
    assert ".editorconfig" in rule["materials"]
    for lines in [800, 801, 1000, 1001]:
        prefix = out / (mode + "-" + str(lines))
        source = original + b"# retained capacity fixture\n" * (lines - original.count(b"\n"))
        marker = prefix.with_suffix(".commit")
        if marker.exists():
            candidate = marker.read_text().strip()
        else:
            index = out / "case.index"
            oid("read-tree", revision, index=index)
            blob = oid("hash-object", "-w", "--stdin", data=source)
            oid("update-index", "--cacheinfo", "100644," + blob + ",.editorconfig", index=index)
            tree = oid("write-tree", index=index)
            candidate = oid("commit-tree", tree, "-p", revision, "-m", "Exercise a committed capacity input")
            marker.write_text(candidate + "\n")
        assert oid("rev-parse", candidate + "^") == revision and git("show", candidate + ":.editorconfig") == source
        saved = prefix.with_suffix(".json")
        if saved.exists():
            row = json.loads(saved.read_bytes())
            assert row["commit"] == candidate and row["input"] == sha(source)
            rows.append(row)
            continue
        assert not git("status", "--porcelain")
        git("switch", "--quiet", "--detach", candidate)
        assert oid("diff", "--name-only", revision, candidate) == ".editorconfig"
        assert not git("status", "--porcelain") and (host / ".editorconfig").read_bytes() == source
        with prefix.with_suffix(".stdout").open("wb") as stdout, prefix.with_suffix(".stderr").open("wb") as stderr:
            proc = subprocess.run(["make", "test", "BASE=HEAD"], cwd=host, env=env, stdout=stdout, stderr=stderr)
        data = prefix.with_suffix(".stdout").read_bytes().splitlines()
        docs = [json.loads(line) for line in data if line.startswith(b'{"executed"')]
        if len(docs) != 1:
            print(prefix.with_suffix(".stderr").read_text(errors="replace")[-3000:], flush=True)
            raise ValueError((mode, lines, proc.returncode, "missing full admission report"))
        doc, = docs
        assert "SL-003" in doc["executed"] and proc.returncode == (2 if lines > 1000 else 0)
        relevant = [v for v in doc["diagnostics"] if v["RuleId"]["Value"] == "SL-003" and v["Path"] == ".editorconfig"]
        assert len(relevant) == (0 if lines <= 800 else 1)
        if relevant:
            finding, = relevant
            assert finding["AdmissionEffect"] == (0 if lines <= 1000 else 1)
        result = sha(json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode())
        row = dict(mode=mode, revision=revision, commit=candidate, lines=lines, input=sha(source),
                   exit=proc.returncode, current=result, finding=relevant,
                   plans=[l.decode() for l in data if l.startswith(b"CI_PR_LEAN ")])
        record(saved, row)
        print(mode, lines, row["exit"], result, flush=True)
        rows.append(row)
for lines in [800, 801, 1000, 1001]:
    group = [{k: v for k, v in row.items() if k not in ("mode", "revision", "commit")} for row in rows if row["lines"] == lines]
    assert len(group) == 3 and group[0] == group[1] == group[2], (lines, group)
assert not git("status", "--porcelain")
git("switch", "--quiet", "--detach", base)
record(out / "results.json", rows)
