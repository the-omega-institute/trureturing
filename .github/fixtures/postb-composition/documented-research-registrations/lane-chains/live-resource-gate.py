"""Check three live released review workers against the original same-worktree gate."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

area = Path(__file__).resolve().parent
root = area.parents[1]
sys.path.insert(0, str(root / "documented-seat-runner"))
from observe import install, released, test_tools

roles = ("architecture", "quality", "tests")
historical = area / "ordinary.tar.gz"
sha = lambda raw: hashlib.sha256(raw).hexdigest()
assert sha(historical.read_bytes()) == "30b86d02beb3b9efadadae303a9b0b51784840c5d1b67019ff229ad2715ad381"
upstream = released("58")
batch = upstream / "skills/sshx/scripts/run-codex-worker-batch.sh"
prefix = "tools/scripts/agent/openproblem/"
with tempfile.TemporaryDirectory(dir=area) as directory:
    tmp = Path(directory).resolve()
    with tarfile.open(historical) as tar:
        for path in ("pipeline/common.sh", "briefgen/common.py", "templates/blocks/process-safety-block.md"):
            item = tar.extractfile(prefix + path)
            install(tmp / prefix / path, item.read())
    gate = tmp / prefix / "pipeline/common.sh"
    safety = (tmp / prefix / "templates/blocks/process-safety-block.md").read_bytes()
    worktree = Path(os.environ["LIVE_REVIEW_TREE"]) if "LIVE_REVIEW_TREE" in os.environ else tmp / "one historical worktree"
    other = tmp / "another worktree"
    worktree.mkdir(exist_ok=True)
    other.mkdir()
    tools = tmp / "test-bin"
    test_tools(tools)
    tools.joinpath("codex").rename(tools / "carrier-wrapper")
    install(tools / "codex", """#!/bin/bash
printf 'started\\n' > "$GATE_STARTED"
IFS= read -r _ < "$GATE_RELEASE" || exit 96
exec "$(dirname "$0")/carrier-wrapper" "$@"
""", True)
    scratch = tmp / "scratch"
    (scratch/"waiters").mkdir(parents=True)
    env = os.environ | dict(
        PATH=str(tools) + os.pathsep + os.environ["PATH"],
        SSHX_HOME=str(tmp / "flights"), OP_SCRATCH=str(scratch),
        FAKE_MODE="success", FAKE_VERDICT="approve",
    )
    def check(role, tree, cap, expected):
        snapshot = subprocess.check_output(["ps", "-axo", "pid=,ppid=,command="])
        command = ['bash', '-c', '. "$1"; op_data gate "$2" "$3" "$4" 0', 'gate', gate, 'review-op-fuluo-'+role+'-r1', tree, str(cap)]
        got = subprocess.run(command, input=snapshot, env=env, capture_output=True, check=False)
        answer = got.stdout.decode().strip()
        assert (got.returncode, answer) == expected, (got.returncode, answer, got.stderr)
        return answer
    results = []
    for index, role in enumerate(roles,1):
        # No other real workers in this host may be assumed idle.
        check(role, worktree, 10000, (0,"seats=0 prio=0"))
        run = tmp / role
        run.mkdir()
        flight = f"{index:024x}"
        input_dir = Path(os.environ.get("LIVE_REVIEW_BRIEFS",root / "documented-postb-readiness/local-issued/guide"))
        original = input_dir / f"review-op-fuluo-{role}-r1.md"
        brief = run / "prepared-review.md"
        brief.write_bytes(original.read_bytes() + b"\n" + safety.replace(b"__FLIGHT__",flight.encode()))
        manifest = run / "manifest.json"
        manifest.write_text(json.dumps(dict(schema_version=1,workers=[dict(flight_id=flight,attempt=1,stage="review",work_target=str(worktree),brief_ref=str(brief))])))
        report = run / "report.json"
        started = run / "started"; release = run / "release"
        os.mkfifo(started); os.mkfifo(release)
        with (run / "log").open("w") as log:
            runner = subprocess.Popen(["bash",batch,"--manifest",manifest,"--report",report],
                env=env|dict(GATE_STARTED=str(started),GATE_RELEASE=str(release)),stdout=log, stderr=log)
            with started.open() as fp: assert fp.readline().rstrip()=="started"
            try:
                occupied=check(role,worktree,16,(1,"worktree-busy"))
                full=check(role,other,1,(1,"seat-cap"))
                free=check(role,other,2,(0,"seats=1 prio=0"))
            finally:
                with release.open("w") as fp: fp.write("continue\n")
            assert runner.wait(timeout=30)==0, (run/"log").read_text()
        outcome=json.loads(report.read_bytes())
        worker,=outcome["workers"]
        assert outcome["all_workers_waited"] and not outcome["interrupted"] and worker["runner_exit_code"]==0
        d=Path(worker["run_dir"])
        assert json.loads((d/"status.json").read_bytes())["reason_code"]=="COMPLETE"
        assert (d/"completion.sentinel").is_file() and json.loads((d/"result.json").read_bytes())["conclusion"]["verdict"]=="approve"
        assert (d/"brief.md").read_bytes().startswith(brief.read_bytes())
        after=check(role,worktree,1,(0,"seats=0 prio=0"))
        results.append(dict(role=role,flight=flight,brief_sha256=sha(original.read_bytes()),dispatched_sha256=sha(brief.read_bytes()),same_target=occupied,other_target_at_cap=full,other_target_with_capacity=free,after_worker_exit=after,joined=True,terminal="COMPLETE"))
    Path(os.environ.get("LIVE_REVIEW_EVIDENCE",area/"live-resource-gate.json")).write_text(json.dumps(dict(runner_batch=sha(batch.read_bytes()),historical_gate=sha(gate.read_bytes()),readings=results,carrier="Upstream FAKE_CODEX, held with two blocking FIFOs. The archived gate reads actual ps output."),indent=2)+"\n")
    print("verified",len(results),"live joined workers, same-target and capacity verdicts")

