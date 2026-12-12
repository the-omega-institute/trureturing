"""Observe the gate actually selected by the installed chain's waiter."""
from pathlib import Path
import hashlib
import json
import os
import shlex
import shutil
import subprocess


def bind_gate(env, host):
    area = Path(__file__).resolve().parent
    phase = os.environ["SEAT_GATE_PHASE"]
    selected = phase in ("selected", "restored")
    profile = host / "Meta/research-seat-gate/mise.toml"
    assert not profile.exists()
    if selected:
        profile.parent.mkdir(parents=True)
        profile.write_bytes((area/"gate.mise.toml").read_bytes())
        install_env = env | {"MISE_TRUSTED_CONFIG_PATHS":str(host)}
        binary = subprocess.check_output(["mise","-C",profile.parent,"which","trureturing-seat-gate"],env=install_env,text=True).strip()
        digest = hashlib.sha256(Path(binary).read_bytes()).hexdigest()
        assert digest == json.loads((area/"gate-platforms.json").read_bytes())[os.environ["PLATFORM_KEY"]]["binary"]
    work = host.parent
    env["GATE_TRACE"] = str(work/"gate-calls")
    env["MISE_TRUSTED_CONFIG_PATHS"] = str(host)
    actual = shutil.which("mise")
    assert actual
    shell = work/"bin/mise"
    shell.write_text("#!/bin/sh\n" + 'case " $* " in *" exec http:trureturing-seat-gate -- trureturing-seat-gate "*) printf "%s\\n" "$*" >> "$GATE_TRACE" ;; esac\n' + "exec " + shlex.quote(actual) + ' "$@"\n')
    shell.chmod(0o755)


def verify_gate(work):
    phase = os.environ["SEAT_GATE_PHASE"]
    trace = work/"gate-calls"
    rows = trace.read_text().splitlines() if trace.exists() else []
    if phase in ("selected","restored"):
        assert rows and all("review-sample-" in row and "http:trureturing-seat-gate" in row for row in rows), (phase,rows)
    else:
        assert not rows,(phase,rows)
    with (Path(__file__).resolve().parent/"gate-observations.jsonl").open("a") as out:
        print(json.dumps({"phase":phase,"calls":len(rows)}),file=out)
