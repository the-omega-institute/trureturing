"""Replay the two installed research launchers with the actual release runner and its test carrier."""
import ast
import hashlib
import json
import os
import sys
from pathlib import Path
import subprocess
import tempfile
import time

from runner_profile import component, profile, releases
from select_runner import path as resolver_path, select

area = Path(__file__).resolve().parent
root = area.parent
store = root / "documented-seat-brief/tools-source"
dev = "a342b6e0877118085b9b9e3a9a6a9684a7d79e03"
source = "df78500cb7a36e40b40eae6c09ad25d1a66f8306"
dispatch = "tools/scripts/agent/seat/dispatch.sh"
resume = "tools/scripts/agent/openproblem/op-resume-seat.sh"

def install(path, data, executable=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data.encode() if isinstance(data, str) else data)
    if executable:
        path.chmod(0o755)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def released(version):
    return next(area.glob("ChronoAIProject-consensus-rnd-" + releases[version][0][:7]))

def sourced(path):
    return subprocess.check_output(["git", "-C", store, "show", source + ":" + path])

def test_tools(tools, upstream_root=None):
    install(tools / "python3",
            "#!" + sys.executable + "\nimport os, sys\n"
            "if sys.argv[1:] == ['-c', 'import secrets;print(secrets.token_hex(12))'] and os.environ.get('SEAT_REPLAY_ID'):\n"
            "    print(os.environ['SEAT_REPLAY_ID'])\n"
            "else:\n    os.execv(sys.executable, [sys.executable, *sys.argv[1:]])\n", True)

    test_module = ast.parse(((upstream_root or released("58")) / "skills/sshx/tests/test_run_codex_worker.py").read_text())
    fixture, = [ast.literal_eval(n.value) for n in test_module.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "FAKE_CODEX" for t in n.targets)]
    install(tools / "carrier", fixture, True)
    install(tools / "codex", '''#!/bin/bash
if [ "$*" = "exec --skip-git-repo-check --sandbox read-only" ]; then cat >/dev/null; echo OK; exit 0; fi
exec "$(dirname "$0")/carrier" "$@"
''', True)
    # The initial host snapshot is deterministic. A second snapshot would exercise timing outside this provider.
    for name, body in {
        "top": "echo 'CPU usage: 1.00% user, 1.00% sys, 98.00% idle'",
        "pgrep": "exit 1",
        
        "ps": """if [ -n "${SEAT_REPLAY_ID:-}" ] && [ "$*" = "-axo pid=,ppid=,command=" ]; then
  echo "17 1 bash /other/run-codex-worker.sh --flight-id $SEAT_REPLAY_ID --work-target /some/other-tree"
else
  echo '17 1 /bin/bash'
fi""",
        "curl": '''case " $* " in *" application/json "*|*" content-type: application/json "*) printf '401';; *) exec /usr/bin/curl "$@";; esac''',
        "sleep": 'echo unexpected-sleep >&2; exit 88',
        "date": 'if [ "$*" = "-u +%FT%TZ" ]; then echo "2026-12-10T08:00:00Z"; else exec /bin/date "$@"; fi',
    }.items():
        install(tools / name, "#!/bin/bash\n" + body + "\n", True)

def capture(host, work, files, phase, env, runner_sha):
    env = env.copy()
    run_root = work / ("runs-" + phase)
    run_root.mkdir()
    old_flight = run_root / ("f" * 24)
    unfinished = run_root / ("e" * 24)
    install(old_flight / "attempt-1/status.json", '{"status":"COMPLETE"}')
    (unfinished / "attempt-1").mkdir(parents=True)
    stamp = time.time() - 172800
    for path in [*old_flight.rglob("*"), old_flight, *unfinished.rglob("*"), unfinished]:
        os.utime(path, (stamp, stamp))
    history = {}
    for index, (name, command, mode, expected) in enumerate([
        ("dispatch-approved", dispatch, "success", "COMPLETE"),
        ("dispatch-missing-sentinel", dispatch, "missing_sentinel", "SENTINEL_MISSING"),
        ("dispatch-carrier-failed", dispatch, "nonzero_with_artifacts", "CARRIER_EXIT_NONZERO"),
        ("resume-first", resume, "success", "COMPLETE"),
        ("resume-second", resume, "success", "COMPLETE"),
        ("resume-incomplete", resume, "nothing", "RESULT_MISSING"),
    ]):
        flight = f"{index+1:024x}"
        attempt = "2" if name == "resume-second" else "1"
        brief = files[index % len(files)]
        env.update(SSHX_HOME=str(run_root), FAKE_MODE=mode, FAKE_VERDICT="approve")
        proc = subprocess.run(["bash", host / command, flight, attempt, brief, work / "actual worktree", "review", "0", "16"],
                              cwd=host, env=env, capture_output=True, timeout=25)
        folder = run_root / flight / ("attempt-" + attempt)
        status = json.loads((folder / "status.json").read_bytes()) if (folder / "status.json").is_file() else None
        assert proc.returncode == 0 and status and status["reason_code"] == expected, (phase, name, proc.returncode, proc.stdout[-1400:], proc.stderr[-1000:], status)
        assert status["stage"] == "review" and status["work_target"] == str(work / "actual worktree")
        rc = 0 if expected == "COMPLETE" else 1
        assert proc.stdout.splitlines()[-1] == f"RUNNER_EXIT={rc}".encode()
        output = (folder / "brief.md").read_bytes().partition(b"\n## Runner-owned artifact contract")[0]
        generated = brief.with_name(brief.stem + ".a" + attempt + ".md") if command == resume else brief
        assert output == generated.read_bytes() + b"\n" or output == generated.read_bytes(), (name, len(output), len(generated.read_bytes()))
        if attempt == "2":
            assert b"ATTEMPT 2" in output and brief.read_bytes() in output
        if command == dispatch:
            resolver = next(x for x in proc.stdout.splitlines() if x.startswith(b"RUNNER ")).decode()[7:]
            assert digest(Path(resolver).read_bytes()) == runner_sha
        history[name] = dict(exit=proc.returncode,runner_exit=rc,reason=status["reason_code"],terminal=status["status"],
                             carrier_exit=status["carrier_exit"],result=(folder / "result.json").is_file(),
                             sentinel=(folder / "completion.sentinel").is_file(),bytes_at_runner=len(output),input_sha256=digest(output))
    for name, command in [("dispatch-bad-stage", dispatch), ("resume-missing-brief", resume)]:
        args = ["0"*24, "1", files[0] if command == dispatch else work / "absent.md",
                work / "actual worktree", "invalid" if command == dispatch else "review"]
        proc = subprocess.run(["bash", host / command, *args], cwd=host, env=env, capture_output=True, timeout=10)
        assert proc.returncode == 3
        history[name] = dict(exit=proc.returncode, message=proc.stdout.decode().split()[1],
                             run_absent=not (run_root / ("0"*24)).exists())
    for name, mode, code in [("waiter-complete","success",0),("waiter-no-sentinel","missing_sentinel",1)]:
        flight = ("a" if code == 0 else "b") * 24
        scratch = work / (phase + "-" + name)
        entry = "tools/scripts/agent/openproblem/pipeline/seat-wait.sh"
        safety = (host / "tools/scripts/agent/openproblem/templates/blocks/process-safety-block.md").read_bytes()
        install(scratch / "briefs/process-safety-block.md", safety)
        opts = env | dict(OP_SCRATCH=str(scratch),OP_STATE=str(scratch / "state"),SEAT_REPLAY_ID=flight,
                          FAKE_MODE=mode, FAKE_VERDICT="propose", OP_GATE_ROUNDS="1", OP_LOCK_ROUNDS="1")
        proc = subprocess.run(["bash",host / entry,name,files[0],work / "actual worktree","thinking","0"],
                              cwd=host,env=opts,capture_output=True,timeout=25)
        log = proc.stdout.decode()
        folder = run_root / flight / "attempt-1"
        assert proc.returncode == code and f"RUNNER_EXIT={code}" in log and f"DISPATCH_EXIT={code}" in log, (name, log[-1400:],proc.stderr[-700:])
        assert "GATE_WAIT" not in log and "unexpected-sleep" not in log + proc.stderr.decode()
        preamble = (scratch / ("briefs/.dispatched-" + flight + ".md")).read_bytes()
        assert preamble == files[0].read_bytes() + bytes([10]) + safety.replace(b"__FLIGHT__",flight.encode())
        assert (folder / "brief.md").read_bytes().startswith(preamble)
        status = json.loads((folder / "status.json").read_bytes())
        assert status["reason_code"] == ("SENTINEL_MISSING" if code else "COMPLETE")
        history[name] = dict(exit=code, runner_exit=code, reason=status["reason_code"],input_sha256=digest(preamble),bytes_at_runner=len(preamble))
    assert unfinished.is_dir()
    return history, old_flight.exists()

def main():
    profile_rel = Path("Meta/research-seat-runner/mise.toml")
    with tempfile.TemporaryDirectory(dir=area) as tmp:
        work = Path(tmp).resolve()
        host = work / "host"; tools = work / "test-bin"
        (work / "actual worktree").mkdir()
        subprocess.run(["git", "init", "-q", work / "actual worktree"], check=True)
        for path in [dispatch, resume, resolver_path, *["tools/scripts/agent/openproblem/" + suffix for suffix in
                         ("pipeline/seat-wait.sh", "pipeline/common.sh", "briefgen/common.py", "templates/blocks/process-safety-block.md")]]:
            install(host / path, sourced(path), True)
        files = []
        for name in ("architecture", "quality", "tests"):
            p = root / f"documented-postb-readiness/local-issued/guide/review-op-fuluo-{name}-r1.md"
            path = work / "inputs" / p.name
            install(path, p.read_bytes());files.append(path)
        test_tools(tools)
        env = os.environ | dict(PATH=str(tools) + os.pathsep + os.environ["PATH"], MISE_DATA_DIR=str(area / "probe-data"),
                 MISE_STATE_DIR=str(area / "probe-state"), MISE_CACHE_DIR=str(area / "probe-cache"),
                 MISE_CEILING_PATHS=str(work), MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_QUIET="1",
                 TMPDIR=str(work), DISPATCH_GATE_ROUNDS="1", DISPATCH_GATE_SLEEP="0", NO_COLOR="1")
        env.pop("SSHX_RUNNER", None); env.pop("SSHX_PLUGIN_ROOT", None)
        plugins = work / "plugins"; plugins.mkdir()
        for version in releases:
            (plugins / ("1.0.0-beta." + version)).symlink_to(released(version), target_is_directory=True)
        readings = {}
        for phase, version in [("original", "58"), ("selected", "58"), ("rollback", "57"), ("restored", "58")]:
            if phase != "original":
                install(host / resolver_path, select(sourced(resolver_path).decode()))
                install(host / profile_rel, profile(version))
            runner = "skills/sshx/scripts/run-codex-worker.sh"
            h = digest((released(version) / runner).read_bytes())
            results, previous_flight_remains = capture(host, work, files, phase, env | ({"SSHX_PLUGIN_ROOT": str(plugins)} if phase == "original" else {}), h)
            readings[phase] = dict(version=version, runner_sha256=h, cases=results, old_completed_retained=previous_flight_remains)
            assert previous_flight_remains == (version == "57")
            if phase != "original":
                assert results == readings["original"]["cases"], phase
            print(phase, version, len(results), flush=True)
        # A broken selected profile does not fall back to the cached local plugin. An explicit override still works.
        bad = profile("58").replace('version = "1.0.0-beta.58"', 'version = "invalid-checksum"').replace(releases["58"][1], "0"*64)
        install(host / profile_rel, bad)
        for command in (dispatch, resume):
            proc = subprocess.run(["bash", host / command, "0"*24, "1", files[0], work / "actual worktree", "review"],
                                  cwd=host, env=env, capture_output=True, timeout=30)
            assert proc.returncode == 3 and b"runner-unresolved" in proc.stdout, (proc.stdout[-700:],proc.stderr[-700:])
        readings["invalid_pin"] = dict(dispatch=3,resume=3)
        result = dict(host=dev, aggregate=source, source_ref=releases, inputs={p.name:digest(p.read_bytes()) for p in files},
                      carrier="upstream success and refusal fixture; actual released runner; deterministic first capacity/health snapshot",readings=readings)
        (area / "source-comparison.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__ == "__main__":
    main()
