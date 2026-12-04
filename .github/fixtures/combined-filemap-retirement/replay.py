"""Run the public FILEMAP check on each clean retirement checkout."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import os
import subprocess
import tempfile

out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
out.mkdir(exist_ok=True)
revisions = json.loads(os.environ["AUTHORITY_REFS"])

def git(*args, cwd=None):
    return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()

results = {}
diagnostics = {}
with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as tmp:
    host = Path(tmp) / "host"
    env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(host)}
    for name, revision in revisions.items():
        git("worktree", "add", "--quiet", "--detach", host, revision)
        assert git("diff", "--name-status", "HEAD^", "HEAD", cwd=host) == "D\tMeta/tools-release.json"
        assert not git("status", "--porcelain", cwd=host)
        tracked = ["Meta/tools-release.json", "tools", "build/tools-releases"]
        assert not any((host / p).exists() for p in tracked)
        run = subprocess.run(["make", "filemap-conform"], cwd=host, env=env, capture_output=True)
        for stream in ("stdout", "stderr"):
            (out / f"{name}.{stream}").write_bytes(getattr(run, stream))
        lines = [s for s in (run.stdout + b"\n" + run.stderr).splitlines(keepends=True) if s.startswith(b"FILEMAP-")]
        data = b"".join(lines)
        (out / f"{name}.diagnostics").write_bytes(data)
        diagnostics[name] = lines
        results[name] = dict(revision=revision, exit=run.returncode, lines=len(lines),
                             counts=dict(Counter(s.split()[0].decode() for s in lines)),
                             sha256=hashlib.sha256(data).hexdigest(),
                             historical_files=[p for p in tracked if (host / p).exists()])
        print(name, results[name], flush=True)
        (out / "results.json").write_text(json.dumps(results, indent=2) + "\n")
        git("worktree", "remove", "--force", host)

base = diagnostics["original"]
authority = diagnostics["authority"]
declaration = diagnostics["declaration"]
golden = b" Golden/gate-authority-roots.toml:"
report = b"FILEMAP-LEAN-REPORT-INPUTS "
checks = dict(
    observed_four_runs=all(row["exit"] == 2 and row["lines"] > 0 and not row["historical_files"]
                           for row in results.values()),
    authority_removed_three=sum(golden in s for s in base) == 3 and
                            authority == [s for s in base if golden not in s],
    declaration_removed_one=sum(s.startswith(report) for s in authority) == 1 and
                            declaration == [s for s in authority if not s.startswith(report)],
    program_binding_preserves_diagnostics=declaration == diagnostics["programs"],
)
(out / "comparison.json").write_text(json.dumps(checks, indent=2) + "\n")
assert all(checks.values()), checks
