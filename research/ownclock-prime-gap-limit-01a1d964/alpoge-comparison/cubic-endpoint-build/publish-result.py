import hashlib
import json
import os
from pathlib import Path
import subprocess

out = Path(__file__).resolve().parent
worktree = Path("/Users/macstudio/omega/trureturing-01a1d964")
attempt = Path("/Users/macstudio/.sshx/6b03493b580e2809d67e52a2/attempt-1")
base = "e07f5a954451d65dab713ace31449c3ce3d785f7"
area = "D5/S3/Weil/Mertens/IntegratedExplicit"
path = f"{area}/ActualCubicEndpoint.lean"
reg_path = f"Reg/{path}"
module = path.removesuffix(".lean").replace("/", ".")
ordinary = {"Classical.choice", "Quot.sound", "propext"}


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def artifact(path):
    return {"path": str(path), "sha256": sha(path)}


def check(name):
    logs = out / "logs"
    log, command, status = (logs / f"{name}.{suffix}" for suffix in ("log", "command", "exit"))
    return {"raw_exit": int(status.read_text()), "log": artifact(log),
            "exit_receipt": artifact(status), **({"command": artifact(command)} if command.exists() else {})}


def atomic(path, data):
    temp = path.with_name(path.name + ".tmp")
    with temp.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    temp.replace(path)


def report_bundle(report):
    result = {"report": artifact(report)}
    digest = result["report"]["sha256"]
    for suffix, label in ((".input.attestation", "attestation"),
                          (".provenance.json", "provenance"),
                          (".materials.zip", "materials"), (".sha256", "checksum")):
        result[label] = artifact(Path(str(report) + suffix))
    assert Path(result["checksum"]["path"]).read_text().split() == [digest, report.name]
    assert read(Path(result["provenance"]["path"]))["report_sha256"] == digest
    assert f"report_sha256={digest}" in Path(result["attestation"]["path"]).read_text().splitlines()
    result["modules"] = len(read(report)["modules"])
    return result


assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worktree, text=True).strip() == base
changed = sorted(set((out / "changed.nul").read_text().split("\0")) - {""})
assert changed
patch = out / "delivery.patch"
subprocess.run(["git", "apply", "--check", "--reverse", str(patch)], cwd=worktree, check=True)

stages = ("donor-seed", "lean-success", "affected-plan", "report-prepare-retry", "deposit-report",
          "emit", "deposit-header", "ledger-align", "ledger-frozen-ActualCubicEndpoint",
          "ledger-frozen-CountableResolvent", "ledger-frozen-ActualSignedGaussianEndpoint",
          "final-plan", "report-scoped", "content-check", "check-current", "check-delta")
checks = {name: check(name) for name in stages}
assert all(checks[name]["raw_exit"] == 0 for name in stages if name != "check-delta"), checks
delta_log = Path(checks["check-delta"]["log"]["path"])
delta_rows = next(row["diagnostics"] for line in delta_log.read_text().splitlines()
                  if line.startswith("{") and "diagnostics" in (row := json.loads(line)))
protected = [r["Path"] for r in delta_rows if r["RuleId"]["Value"] == "SL-022"]
assert checks["check-delta"]["raw_exit"] == 0 or (
    checks["check-delta"]["raw_exit"] == 3 and protected)
assert not [r for r in delta_rows if r["AdmissionEffect"] != 0 and r["RuleId"]["Value"] != "SL-022"]
records = {row["module"]: row for row in read(out / "final.report.json")["modules"]}


def named(owner, name):
    record, = [row for row in records[owner]["declarations"] if row["name"] == name]
    return record


theorems = {}
for theorem, audit, witness, scope in [
    ("resolventMode_norm_le", "Mode",
     "On s>0 the norm of (1-z) is bounded by that of (s+1-z), "
     "and splitting the complex exponential gives the exact endpoint decay.",
     "All complex z with Re(z) ≤ 1 and 1-z ≠ 0, for every real b > 0."),
    ("actual_spectral_tail_bound", "Tail",
     "The actual coefficient and sharp mode give cubic ordinate decay; reciprocal-square "
     "summability makes the closed low-height set finite and majorizes the high cubic "
     "sum by its own reciprocal-square mass divided by T.",
     "All real b,T > 0 under Re(ρ)=1/2 on every actual occurrence with |Im(ρ)|≤T. "
     "Both signs and every analytic multiplicity are retained."),
]:
    name = f"{module}.{theorem}"
    decl = named(module, name)
    assert decl["kind"] == "theorem" and decl["include_in_statement"]
    assert set(decl["axioms"]) == ordinary, decl
    reg = f"Reg.{module}"
    audit_axioms = {key: named(reg, f"{reg}.{audit}.{key}")["axioms"]
                    for key in ("evidence", "audit")}
    assert all(set(value) == ordinary for value in audit_axioms.values()), audit_axioms
    record, = [r for r in records[reg]["information_templates"]["records"]
               if r["key"]["theorem"] == name]
    assert record["state"] == "declared_validated", record
    assert record["bridge_kind"] == "source-equivalence" and record["escape_from"]
    assert record["escape_continues"]["kind"] == "open"
    assert any(r["Message"].startswith("DTR-Declared ") and name in r["Message"] for r in delta_rows)
    theorems[name] = {
        "scope": scope, "statement_id": decl["statement_id"], "axioms": decl["axioms"],
        "proof_shape": "content", "admission_basis": "escape-witness", "escape_witness": witness,
        "registration": record, "registration_axioms": audit_axioms,
    }

occurrence, = [d for d in records[module]["declarations"]
               if d["name"].endswith(".actual_mode_norm_le")]
assert set(occurrence["axioms"]) == ordinary

frozen = {}
for file in changed:
    if file.startswith("Golden/Frozen/state/"):
        frozen[file] = {**artifact(worktree / file), "statement_id": read(worktree / file)["statement_id"]}
assert len(frozen) == 3
for file in changed:
    if file.endswith(".lean"):
        record = records[file.removesuffix(".lean").replace("/", ".")]
        assert record["source_sha256"] == "sha256:" + sha(worktree / file)

seed = next(json.loads(line.removeprefix("LEAN_CACHE "))
            for line in (out / "logs/donor-seed.log").read_text().splitlines()
            if line.startswith("LEAN_CACHE "))
assert seed["status"] == "seeded" and seed["method"] == "clonefile"
assert seed["mathlib_olean_state"] == seed["project_olean_state"] == "warm"
roots = (out / "targets.txt").read_text().split()
visibility = [r["Message"] for r in delta_rows
              if r["Message"].startswith("DTR-Unregistered ") and r["Path"] != path]

conclusion = {
    "status": "implemented-and-verified",
    "worktree": str(worktree),
    "protected_base": base,
    "theorems": theorems,
    "actual_occurrence_bound": {
        "declaration": occurrence["name"],
        "axioms": occurrence["axioms"],
        "statement_id": occurrence["statement_id"],
        "bound": "For every natural occurrence k and b>0, the norm of actualCoeff k times "
        "resolventMode (actualZero k) b is at most W(b)*exp((Re(actualZero k)-1)*b)/|Im(actualZero k)|^3.",
        "consumer": f"{module}.actual_spectral_tail_bound",
    },
    "spectral_tail_bound": "For b,T>0 and the stated finite-height critical-line premise, "
    "the norm of spectralTail actualCompleteSpectrum b is at most W(b)*(exp(-b/2)*C3_low(T)"
    "+C2_high(T)/T), where C3_low(T) sums the inverse cubes on |Im ρ|≤T and C2_high(T) sums "
    "the inverse squares on |Im ρ|>T. C2_high(T) is at most (101/100)*firstLiMass.",
    "reused_declarations": {
        f"{area}/CountableResolvent.lean": "Exposed laplace_weight with its original proof. "
        "Reused its weight, Laplace integrability, kernel, and countable resolvent exchange.",
        f"{area}/ActualSignedGaussianEndpoint.lean": "Exposed the original actualCompleteSpectrum.",
        "D5/S3/Weil/ZeroData/ActualReciprocalSquareBounds.lean":
            "Reused the occurrence equivalence, reciprocal-square summability and Li mass bound.",
    },
    "donor": seed,
    "checked_scope": {"lean_targets": [module, f"Reg.{module}"], "affected_report_roots": len(roots),
                      "root_manifest": artifact(out / "targets.txt"),
                      "changed_path_manifest": artifact(out / "changed.nul")},
    "scoped_report": report_bundle(out / "final.report.json"),
    "deposit_report": report_bundle(out / "deposit.report.json"),
    "checks": checks,
    "recovered_failures": {
        "initial_scoped_cache": check("donor-and-base"),
        "initial_report_preparation": check("report-prepare"),
        "recovery": "Seeded the matching warm donor with the native clonefile entry. "
                    "Retried report preparation against completed compiler outputs at file descriptor limit 32768.",
    },
    "delta_protected_paths": protected,
    "visibility_observations": visibility,
    "frozen": frozen,
    "source_evidence": {"patch": artifact(patch), "files": {file: artifact(worktree / file) for file in changed}},
    "unverified_work": [
        "No numerical critical-line verification through any particular nonvacuous height was performed.",
        "The arithmetic terminal inequality that also uses the signed Q representation, "
         "positive trivial correction, and WeightedTailTransport.transport_exp is a distinct next step. "
        "The signed integrand combines the positive trivial term with a negative logarithmic term "
        "involving log(2*pi), which must be accounted for in that bound.",
        "Independent review and remote CI are outside this implementation receipt.",
    ],
    "handoff": "Caller owns the worktree Git checkpoint and PR. The assigned worktree and seeded "
               "cache are retained for that handoff, and the initial partial cold cache was removed.",
}
result = attempt / "result.json"
sentinel = attempt / "completion.sentinel"
assert not result.exists() and not sentinel.exists()
payload = {"conclusion": conclusion, "log_ref": str(delta_log)}
atomic(result, (json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode())
assert read(result) == payload
atomic(sentinel, b"complete\n")
print(result)
print(sentinel)
