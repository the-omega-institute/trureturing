import hashlib
import json
import os
import subprocess
from pathlib import Path

out = Path(__file__).resolve().parent
attempt = Path("/Users/macstudio/.sshx/6b0310c74b08a98d972ecfa2/attempt-1")
worktree = Path("/Users/macstudio/omega/trureturing-01a1d964")
manifest = out / "evidence.sha256"


def read_json(path):
    return json.loads(path.read_bytes())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def reference(path):
    return {"path": str(path), "sha256": digest(path)}


def publish(name, data):
    final = attempt / name
    tmp = attempt / (name + ".tmp")
    assert not final.exists()
    with tmp.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    tmp.replace(final)


evidence = out / "verification.json"
verification = read_json(evidence)
logs = out / "logs"
exits = {p.stem: int(p.read_text()) for p in sorted(logs.glob("*.exit"))}
required = {
    "build-cli", "build-scribe", "environment", "scoped-lean", "report-prepare",
    "report-ledger", "ledger-align-d5", "report-repair", "report-pr",
    "scribe-inputs", "report-scribe", "scribe-emit", "scribe-emit-values", "content-check", "filemap", "diff-check",
    "verify-final", "patch-forward", "patch-reverse", "check-current", "check-delta-repair",
}
assert all(exits[name] == 0 for name in required), exits
assert exits["check-source"] == 0, exits
pr_delta = exits["check-delta-pr"]
assert pr_delta in (0, 3), exits
pr_diagnostics = []
for line in (logs / "check-delta-pr.log").read_text().splitlines():
    if line.startswith('{"executed":'):
        pr_diagnostics.extend(json.loads(line)["diagnostics"])
blocking = [d for d in pr_diagnostics if d["AdmissionEffect"]]
if pr_delta == 3:
    assert blocking and all(d["RuleId"]["Value"] == "SL-022" for d in blocking), blocking
else:
    assert not blocking, blocking

manifest.write_text("".join(
    f"{digest(path)}  {path.relative_to(out)}\n"
    for path in sorted(out.rglob("*")) if path.is_file() and path != manifest
))
subprocess.run(["shasum", "-a", "256", "-c", manifest.name], cwd=out,
               check=True, stdout=subprocess.DEVNULL)
patch = out / "tangent-log-clock-repair.patch"
assert digest(patch) == verification["patch_sha256"]
reviews = {}
for seat in ("architecture", "quality", "tests"):
    receipt = out.parent / f"tangent-log-clock-review-{seat}-terminal/result.json"
    result = read_json(receipt)["conclusion"]
    reviews[seat] = {**reference(receipt), "verdict": result["verdict"]}

result = {
    "stage": "implementation",
    "verdict": "no-verdict-required",
    "status": "repaired_and_verified_locally",
    "pr": verification["pr"],
    "head": verification["head"],
    "pr_base": verification["pr_base"],
    "worktree": str(worktree),
    "git_common_dir": "/Users/macstudio/omega/trureturing/.git",
    "review_receipts": reviews,
    "repair": {
        "change": "Exposed the existing IntegerInfimumSecondOrder.log_pow_over_sqrt_H in place and used it directly in both bounds of offset_tendsto.",
        "visibility_migration": verification["visibility_migration"],
        "theorem": verification["theorem"],
        "registration": verification["registration"],
        "frozen_pins": verification["frozen_pins"],
        "changed_paths": verification["changed_paths"],
    },
    "verification": {
        "exit_codes": exits,
        "report_scope": verification["affected_dependency_targets"],
        "reports": verification["reports"],
        "pr_delta_blocking_diagnostics": blocking,
        "pr_delta_scope": "PR merge base 2520029d0b353702c0ddcf01a7c8630a0f54b0ef",
        "repair_delta_scope": "Approved PR head fc24aecd8b3188b87f44a4d40362d353417ab4d2",
        "ledger_recovery": "The initial report included Reg roots outside the ledger selector closure. The canonical writer succeeded with a D5-only scoped report.",
        "scribe_recovery": "The scoped emitter required paths before the scoped flag, then required the report limited to the three Scribe-selected roots. Content-check used the broader final report.",
    },
    "artifacts": {
        "directory": str(out),
        "patch": reference(patch),
        "exact_statement": reference(out / "exact-statement.txt"),
        "verification": reference(evidence),
        "sha256_manifest": reference(manifest),
        "terminal_logs": str(logs),
        "canonical_ledger_report": reference(out / "ledger.report.json"),
        "final_report": reference(out / "final.report.json"),
        "scribe_generation_report": reference(out / "scribe.report.json"),
    },
    "publication": {"commits": 0, "pushes": 0, "extra_worktrees": 0, "controller_owned": True},
}
log_path = attempt / "worker.stdout.log"
assert log_path.is_file()
envelope = {"conclusion": result, "log_ref": str(log_path)}
assert set(envelope) == {"conclusion", "log_ref"}
assert not (attempt / "completion.sentinel").exists()
publish("result.json", (json.dumps(envelope, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode())
assert read_json(attempt / "result.json") == envelope
publish("completion.sentinel", b"complete\n")
assert (attempt / "completion.sentinel").read_bytes() == b"complete\n"
print(f"Published {attempt / 'result.json'} and completion.sentinel")
