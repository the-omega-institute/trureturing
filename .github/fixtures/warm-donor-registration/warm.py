"""Run the retired donor Make entry and verify the release actually selected."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tomllib

profile = Path("Meta/warm-donor/mise.toml")
tool = "http:trureturing-lean-warm-donor"
skip = {"status": "skipped", "phase": "precondition", "reason": "branch is not dev"}


def run_donor(command, output, env):
    skipped = subprocess.run(command, env=env | {"FULL_BUILD": "1"}, capture_output=True, timeout=120)
    declined = subprocess.run(command, env=env | {"FULL_BUILD": "0"}, capture_output=True, timeout=120)
    for name, process in (("skip", skipped), ("declined", declined)):
        for stream in ("stdout", "stderr"):
            (output / f"{name}.{stream}").write_bytes(getattr(process, stream))
    receipts = [json.loads(line.split(b" ", 1)[1]) for line in skipped.stdout.splitlines() if line.startswith(b"LEAN_DONOR_WARM ")]
    assert receipts == [skip] and skipped.returncode == 0, (receipts, skipped.stderr[-1500:])
    assert declined.returncode == 2 and b"full build requires explicit FULL_BUILD=1" in declined.stderr
    return {"skip": receipts[0], "exits": [skipped.returncode, declined.returncode]}


def retired(root, output, selection):
    out = Path(output)
    out.mkdir()
    selected = profile.read_text()
    ref = selection["warm"]
    assert selected == ref["selected"]
    env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(root), "MISE_CEILING_PATHS": str(root.parent),
                        "MISE_ACTIVATE_AGGRESSIVE": "1"}
    platform_key = {"Linux": "linux-arm64", "Darwin": "macos-arm64"}[platform.system()]
    outcomes = {}
    try:
        for name, data in (("selected", selected), ("rollback", ref["rollback"]), ("restored", selected)):
            trial = out / name
            trial.mkdir()
            profile.write_text(data)
            run = run_donor(["make", "warm-donor"], trial, env | {"TRURETURING_MAINTENANCE_LOG_DIR": str(trial / "maintenance")})
            config = tomllib.loads(data)["tools"][tool]
            install = subprocess.check_output(["mise", "--quiet", "-C", str(profile.parent), "where", tool], env=env, text=True).strip()
            binary = Path(install) / config["bin"]
            expected = config["platforms"][platform_key]["checksum"]
            actual = "sha256:" + hashlib.sha256(binary.read_bytes()).hexdigest()
            assert expected == actual
            outcomes[name] = dict(run=run, binary=actual, version=config["version"])
    finally:
        profile.write_text(selected)
    receipt = dict(revision=selection["binding"]["retired"], platform=platform_key, outcomes=outcomes)
    (out / "warm.json").write_text(json.dumps(receipt, indent=2) + "\n")


def verify_evidence(receipt, output, reference):
    assert receipt["revision"] == reference["head"]
    outcomes = receipt["outcomes"]
    assert outcomes["selected"] == outcomes["restored"] and outcomes["selected"]["version"] != outcomes["rollback"]["version"]
    for name, result in outcomes.items():
        config = tomllib.loads(reference["rollback" if name == "rollback" else "selected"])["tools"][tool]
        assert config["version"] == result["version"] and result["binary"] == config["platforms"][receipt["platform"]]["checksum"]
        assert result["run"] == {"skip": skip, "exits": [0, 2]}
        assert b"full build requires explicit FULL_BUILD=1" in (output / name / "declined.stderr").read_bytes()
