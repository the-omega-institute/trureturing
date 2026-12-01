from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess

evidence = Path(__file__).resolve().parent
logs = evidence / "logs"
attempt = Path("/Users/macstudio/.sshx/6b0410aa03fd3c1f925c0e92/attempt-1")
artifact = json.loads((evidence / "candidate-files.json").read_text())
statement = json.loads((evidence / "exact-theorem-audit.json").read_text())
registrations = json.loads((evidence / "registration-receipts.json").read_text())
base = "282a89ee173afa58f1169849f16791aa643d3ec3"
branch = "lane/math/rh-robin-window-mass-01a1d964"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def exit_code(stage):
    return int((logs / (stage + ".exit")).read_text())

stages = ("prepare-d5", "build-reg-final", "build-robin-binding", "exact-final",
          "deposit-report-retry", "weighted-deposit-report", "deposit-robin-header",
          "deposit-weighted-header", "emit-fixed", "emit-values", "freeze-robin",
          "freeze-weighted", "frozen-readback", "candidate-patch-final",
          "final-statement-evidence", "collect-final-registrations", "gate-final")
exits = {stage: exit_code(stage) for stage in stages}
assert all(x == 0 for x in exits.values()), exits
gate = (logs / "gate-final.log").read_text()
assert "markdown: judged=2 formula(s)=5 red=0" in gate
checks = [json.loads(line.removeprefix("CI_CHECK ")) for line in gate.splitlines()
          if line.startswith("CI_CHECK ")]
assert all(x["exit"] == 0 for x in checks), checks
assert {"source", "pr-lean", "filemap", "local-gate"} <= {x["check"] for x in checks}
assert git("rev-parse", "HEAD") == base
assert git("branch", "--show-current") == branch
assert not git("diff", "HEAD", "--name-only")
assert git("rev-parse", "--git-common-dir") == "/Users/macstudio/omega/trureturing/.git"
assert set(git("ls-files", "--others", "--exclude-standard").splitlines()) == set(artifact["files"])
for path, metadata in artifact["files"].items():
    assert sha256(Path(path).read_bytes()).hexdigest() == metadata["sha256"]
assert sha256((evidence / "candidate.patch").read_bytes()).hexdigest() == artifact["candidate_patch_sha256"]
reported = {
    record["key"]["theorem"]: record["state"]
    for module in registrations.values()
    for record in module["binding_records"]
}
assert len(reported) == 4 and set(reported.values()) == {"declared_validated"}
observes = sorted({
    diagnostic["Message"]
    for line in gate.splitlines() if line.startswith('{"executed":')
    for diagnostic in json.loads(line)["diagnostics"]
    if "DTR-Unregistered" in diagnostic["Message"]
    and ("WeightedTailWindowMass" in diagnostic["Path"] or "RobinWindowMass" in diagnostic["Path"])
})
assert len(observes) == 3, observes

conclusion = {
    "stage": "implementation",
    "status": "local_admission_checks_passed",
    "worktree": str(Path.cwd()),
    "branch": branch,
    "base_commit": base,
    "committed": False,
    "published": False,
    "remote_pr_verified": False,
    "native_d5_sources_byte_identical": statement["native_snapshot_matches"],
    "candidate_patch": str(evidence / "candidate.patch"),
    "candidate_patch_sha256": artifact["candidate_patch_sha256"],
    "candidate_files": str(evidence / "candidate-files.json"),
    "added_files": sorted(artifact["files"]),
    "mathematical_result": {
        "transport": "The exact majorant transport pays the local integral, the triangular integral with weight 2*(sqrt(min(t,X))-sqrt(Y))*v(t), and 2*(sqrt(X)-sqrt(Y))*c.",
        "budget": "M(Y,Y^b) + sqrt(Y)*max(-E(Y^b),0) for the actual Chebyshev kernel.",
        "lower_bound": "If zeta(z)=0 and 1/2<Re(z)<1, then for each b>1 and ε>0 every sufficiently large Y satisfies Y^(Re(z)-1/2-ε) ≤ robinBudget(Y,b).",
        "rh_criterion": "For a fixed b>1, if for each η>0 arbitrarily large Y satisfy robinBudget(Y,b) ≤ Y^η, then RH holds.",
        "assumed_rh": False,
        "imported_alpoge_theorem": False,
        "proof_shape_review": {
            "disposition": "passed",
            "weighted_tail": "The exact triangular integral changes integration order. Its local and nonlocal terms feed the general budget inequality.",
            "robin": "The inner-power bound tracks the square-root loss. The lower bound chooses one inner exponent and proves a positive exponent gap after absorbing the logarithmic term.",
            "consumed_auxiliaries": {
                "weightedNegativeMass_nonneg": "prime_mass_le_power",
                "prime_mass_le": "prime_mass_le_power",
            },
        },
    },
    "exact_evidence": str(evidence / "exact-theorem-audit.json"),
    "exact_lean_log": str(logs / "exact-final.log"),
    "registrations": reported,
    "binding_receipts": str(evidence / "registration-receipts.json"),
    "remaining_unregistered_observes": observes,
    "audit_limits": [
        "The elementary nonnegativity lemma is a consumed helper outside the selected bindings.",
        "Varying only the budget in the lower bound with all zero premises fixed would require an actual right-half-strip zero.",
        "Varying only the budget in the RH criterion with the conclusion fixed would require a proof of ¬RH.",
    ],
    "scribe": {"renders_verified": 2, "formulas_verified": 5, "red": 0},
    "checks": checks,
    "exit_codes": exits,
    "affected_report_sha256": re.findall(r"SCOPED_LEAN_REPORT .*? sha256=([0-9a-f]{64})", gate)[-1],
    "affected_lean_plan": str(evidence / "affected-lean-plan.json"),
    "durable_evidence": str(evidence),
    "worktree_and_warm_cache_retained_for_publication": True,
    "patch_whitespace_note": "The exact native WeightedTailWindowMass source has one final blank line. The strict Git whitespace diagnostic flags that line.",
    "completed_utc": datetime.now(timezone.utc).isoformat(),
}
envelope = {"conclusion": conclusion, "log_ref": str(logs / "gate-final.log")}
payload = json.dumps(envelope, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
assert set(json.loads(payload)) == {"conclusion", "log_ref"}

def publish(path, content):
    tmp = path.with_name(path.name + ".tmp")
    with tmp.open("x", encoding="utf-8") as file:
        file.write(content)
        file.flush()
        import os
        os.fsync(file.fileno())
    tmp.replace(path)

assert not (attempt / "result.json").exists()
assert not (attempt / "completion.sentinel").exists()
(evidence / "result.json").write_text(payload)
publish(attempt / "result.json", payload)
publish(attempt / "completion.sentinel", "complete\n")
