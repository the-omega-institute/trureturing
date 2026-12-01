from pathlib import Path
import hashlib
import json
import subprocess

terminal = Path(__file__).resolve().parent
logs = terminal / "logs"
attempt = Path("/Users/macstudio/.sshx/6b04219cd0ac4ea50d6d1db7/attempt-1")
root = Path("/Users/macstudio/omega/trureturing-01a1d964")
native = terminal.parent / "native-bootstrap-terminal"
review = terminal.parent / "native-bootstrap-review" / "result.json"
files = json.loads((terminal / "candidate-files.json").read_text())
exits = {path.stem: int(path.read_text()) for path in sorted(logs.glob("*.exit"))}
for stage in ("header-mertens", "header-window", "emit", "freeze-mertens", "freeze-window",
              "build-reg-final", "exact-final", "final-gate-plan", "gate-final", "capture-candidate"):
    assert exits[stage] == 0, stage
gate_log = logs / "gate-final.log"
gate_text = gate_log.read_text()
checks = [json.loads(line.removeprefix("CI_CHECK ")) for line in gate_text.splitlines()
          if line.startswith("CI_CHECK ")]
assert any(check["check"] == "local-gate" and check["raw_exit"] == 0 for check in checks)
assert all(check["raw_exit"] == 0 for check in checks if check["status"] == "success")
assert not any(check["status"] in {"failed", "failure"} for check in checks)
exact = logs / "exact-final.log"
edges = [line.split("PROOF_USES ", 1)[1] for line in exact.read_text().splitlines()
         if "PROOF_USES " in line]
assert len(edges) == 8, edges

mertens = json.loads((terminal / "mertens.report.json").read_text())
window = json.loads((terminal / "window.report.json").read_text())
original = json.loads((native / "result.json").read_text())["conclusion"]
admitted = {
    decl["name"]: {key: decl[key] for key in ("name", "statement_id", "type_sha256", "axioms")}
    for blob in [mertens, window]
    for module in blob["modules"]
    for decl in module["declarations"]
    if decl["include_in_statement"]
}
claims = [{**claim, **admitted[claim["declaration"]]} for claim in original["claims"]]
for claim in claims:
    assert sorted(claim["axioms"]) == ["Classical.choice", "Quot.sound", "propext"], claim
states = {path: json.loads((root / path).read_text())["statement_id"] for path in files["files"]
          if path.startswith("Golden/Frozen/state/")}
assert len(states) == 2
for path, record in files["files"].items():
    assert hashlib.sha256((root / path).read_bytes()).hexdigest() == record["sha256"], path

observes = [line for line in gate_text.splitlines() if "DTR-" in line
            and any(module in line for module in ("ZeroFreeStripMertensEnvelope", "ZeroFreeStripRobinWindow"))]
proof_custody = json.loads(review.read_text())["conclusion"]
assert proof_custody["verdict"] == "approve" and proof_custody["reviewed_commit"] == files["checkpoint"]
df = subprocess.check_output(["df", "-h", "."], cwd=root, text=True)
result = {
    "conclusion": {
        "stage": "implementation",
        "status": "local_admission_checks_passed",
        "worktree": str(root),
        "branch": files["branch"],
        "base_commit": files["base"],
        "source_checkpoint": files["checkpoint"],
        "native_d5_sources_byte_identical": True,
        "committed": False,
        "published": False,
        "worktree_retained_for_caller": True,
        "candidate_patch": files["patch"],
        "candidate_patch_sha256": files["patch_sha256"],
        "candidate_files": str(terminal / "candidate-files.json"),
        "file_hashes": files["files"],
        "frozen_module_statements": states,
        "claims": claims,
        "exact_lean_log": str(exact),
        "compiled_proof_edges": edges,
        "native_verification": original["verification"],
        "independent_math_review": str(review),
        "registrations": {
            "ZeroFreeStripRobinWindow": "The kernel checked the endpoint law bridge and proved a rejected endpoint family exists exactly when there is a positive actual uniform seed strip. The source-dependent four-slot audit remains an observation.",
            "ZeroFreeStripMertensEnvelope": "The existing Reg file was retained and rebuilt against the final source. The terminal-defect estimate is conditional on the actual seed strip.",
        },
        "registration_gate_observes": observes,
        "goal_artifact": {
            "iteration_answer": "The endpoint decay, strip improvement, and finite iteration to RH have current compiled statements and both module pins. The RH implication requires a positive actual seed strip and arbitrarily late subpower interior weighted mass for every positive exponent at one fixed b > 1.",
            "open_mathematics": "The seed strip, the weighted-mass premise and a bridge from a scalar window estimate to that mass premise remain unproved here.",
        },
        "exit_codes": exits,
        "required_local_checks": checks,
        "gate_plan": str(logs / "final-gate-plan.log"),
        "disk": df.strip(),
    },
    "log_ref": str(gate_log),
}
payload = json.dumps(result, ensure_ascii=False, allow_nan=False, indent=2) + "\n"

def atomic_write(directory, filename, data):
    target = directory / filename
    temporary = directory / (filename + ".tmp")
    temporary.write_text(data, encoding="utf-8")
    temporary.replace(target)

atomic_write(terminal, "result.json", payload)
atomic_write(attempt, "result.json", payload)
atomic_write(attempt, "completion.sentinel", "complete\n")
