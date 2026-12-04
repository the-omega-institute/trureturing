"""Exercise the historical public Lake targets on the same Linux ARM checkout."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
out.mkdir(exist_ok=True)
module = "D5.S3.Quantum.AURICOmega.RationalBlochTetrahedron"
analysis = "regInspector/LeanInformationAuditRegAnalysis"
base = os.environ["TEST_HOST_BASE"]
head = os.environ["TEST_HOST_CANDIDATE"]
rollback = os.environ["TEST_HOST_ROLLBACK"]

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def digest(path):
    with path.open("rb") as contents:
        return hashlib.file_digest(contents, "sha256").hexdigest()

def exercise(mode, goal, target, expected_status, output=None):
    observation = out / f"{mode}-{goal}-{target.split('/')[-1] or 'unconfirmed'}.jsonl"
    env = os.environ | {"STRATALINT_INSPECTOR_PHASES": str(observation)}
    std = observation.with_suffix(".stdout")
    err = observation.with_suffix(".stderr")
    if output:
        output.unlink(missing_ok=True)
    with std.open("wb") as stdout, err.open("wb") as stderr:
        p = subprocess.run(["make", goal, "LEAN_TARGETS=" + target, "FULL_BUILD=0"], env=env, stdout=stdout, stderr=stderr)
    if p.returncode != expected_status:
        print(err.read_text(errors="replace")[-3500:], flush=True)
        raise RuntimeError((mode, goal, target, p.returncode))
    records = [json.loads(line) for line in observation.read_text().splitlines()] if observation.exists() else []
    calls = [r for r in records if r["phase"] == "cache-child" and r["boundary"] == "finish" and
             Path(r["command"] or "").name == "lake" and "--log-level=error" in r["arguments"]]
    if target:
        call, = calls
        expected_args = ["--log-level=error"]
        if target == analysis:
            expected_args += ["-d", str(root / "tools/lean-inspector-reg")]
        expected_args += ["build", target]
        assert call["cwd"] == str(root) and call["arguments"] == expected_args, call
        assert (call["raw_exit"] == 0) == (expected_status == 0), call
        if output:
            assert output.stat().st_size > 0, output
            subprocess.run(["lake", "--no-build", *expected_args[1:]], check=True)
    else:
        assert not calls and "full build requires explicit FULL_BUILD=1" in err.read_text()
    return dict(goal=goal, target=target, exit=p.returncode, children=[[r["arguments"], r["raw_exit"]] for r in calls],
                product=output.relative_to(root).as_posix() if output else None, sha256=digest(output) if output else None)

def main():
    if sys.argv[1] == "select":
        assert git("rev-parse", "HEAD") == head and git("rev-parse", "HEAD^") == base
        (out / "cache-targets.txt").write_text(module + "\n")
        return
    assert sys.argv[1] == "exercise"
    rows = []
    for mode, revision in [("original", base), ("candidate", head), ("rollback", rollback)]:
        subprocess.run(["git", "switch", "--quiet", "--detach", revision], check=True)
        assert git("rev-parse", "HEAD") == revision and not git("status", "--porcelain")
        subprocess.run(["make", "install-tools"], check=True)
        subprocess.run(["make", "-C", "tools", "dotnet", "DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj"], check=True)
        plan = subprocess.check_output(["make", "-n", "lean", "LEAN_TARGETS=" + analysis], text=True)
        binding = "TRURETURING_LAKE_BUILD_PLAN=trureturing-lake-build-plan" in plan
        assert binding == (mode == "candidate")
        root_output = root / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
        downstream_output = root / ".lake/build/lean-inspector/reg/lib/lean/LeanInformationAuditRegAnalysis/OutputSyntax.olean"
        cases = [exercise(mode, "build", module, 0, root_output),
                 exercise(mode, "lean", analysis, 0, downstream_output),
                 exercise(mode, "lean", "D5.NonexistentLakePlannerFixture", 2),
                 exercise(mode, "build", "", 2)]
        assert not git("status", "--porcelain")
        row = dict(mode=mode, revision=revision, cases=cases, planner_bound=binding)
        rows.append(row)
        (out / (mode + ".json")).write_text(json.dumps(row, indent=2) + "\n")
        print(mode, cases, flush=True)
    assert rows[0]["cases"] == rows[1]["cases"] == rows[2]["cases"]
    (out / "results.json").write_text(json.dumps(rows, indent=2) + "\n")

if __name__ == "__main__":
    main()
