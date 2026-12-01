import hashlib
import json
from pathlib import Path
import re
import subprocess

out = Path(__file__).resolve().parent
worktree = Path("/Users/macstudio/omega/trureturing-01a1d964")
attempt = Path("/Users/macstudio/.sshx/6b0333f57e7475a25ff33ad9/attempt-1")
path = Path("D5/S3/Weil/Mertens/WeightedTailFiniteWindow.lean")
owner = path.with_name("WeightedTailInverse.lean")
name = "D5.S3.Weil.Mertens.WeightedTailFiniteWindow.neg_sqrt_mul_tail_le"
module = name.rsplit(".", 1)[0]
helpers = ["a_pos", "v_nonneg", "v_le_inv", "reciprocal_sqrt_eq_rpow",
           "integral_rpow_neg_three_halves"]


def read_json(path):
    return json.loads(path.read_bytes())


def sha(path):
    return hashlib.file_digest(path.open("rb"), "sha256").hexdigest()


def read_check(stage):
    root = out / "logs" / stage
    return {"raw_exit": int(root.with_suffix(".exit").read_text()), "log": str(root.with_suffix(".log"))}


def diagnostic_rows(log):
    for line in Path(log).read_text().splitlines():
        if not line.startswith("{"):
            continue
        record = json.loads(line)
        if "diagnostics" in record:
            return record["diagnostics"]
    raise ValueError(f"missing structured admissions result in {log}")


def atomic_write(path, value):
    temp = path.with_name(path.name + ".tmp")
    with temp.open("xb") as file:
        file.write(value)
    temp.replace(path)


base = (out / "base.txt").read_text().strip()
assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worktree, text=True).strip() == base
changed = sorted(x for x in (out / "changed.nul").read_text().split("\0") if x)
assert changed == sorted([str(path), str(owner), f"Reg/{path}",
    f"Blueprint/{path.with_suffix('.scribe.cs')}", f"Blueprint/{path.with_suffix('.md')}",
    f"Golden/Frozen/state/{owner}.json", f"Golden/Frozen/state/{path}.json"]), changed
patch = out / "delivery.patch"
subprocess.run(["git", "apply", "--check", "--reverse", str(patch)], cwd=worktree, check=True)

checks = {stage: read_check(stage) for stage in (
    "lean", "emit", "deposit-header", "ledger-align", "ledger-frozen-new",
    "ledger-frozen-owner", "final-plan", "report-prepare", "report-scoped",
    "content-check", "check-current", "check-delta", "filemap")}
assert all(r["raw_exit"] == 0 for stage, r in checks.items() if stage != "check-delta"), checks
delta = diagnostic_rows(checks["check-delta"]["log"])
observations = [r for r in delta if r["Message"].startswith("DTR-")]
protected = [r["Path"] for r in delta if r["RuleId"]["Value"] == "SL-022"]
assert checks["check-delta"]["raw_exit"] == 0 or (
    checks["check-delta"]["raw_exit"] == 3 and bool(protected))

report_path = out / "final.report.json"
report = read_json(report_path)
by_name = {m["module"]: m for m in report["modules"]}
item, = [d for d in by_name[module]["declarations"] if d["name"] == name]
assert item["kind"] == "theorem" and item["include_in_statement"]
assert set(item["axioms"]) == {"Classical.choice", "Quot.sound", "propext"}
bindings = by_name[f"Reg.{module}"]["information_templates"]["records"]
binding, = [r for r in bindings if r["key"]["theorem"] == name]
assert binding["state"] == "declared_validated", binding
assert binding["escape_from"] and binding["escape_continues"]["kind"] == "open"
assert any(r["Message"].startswith("DTR-Declared ") and name in r["Message"] for r in observations)
unregistered = [r["Message"].rsplit(".", 1)[-1] for r in observations
    if r["Message"].startswith("DTR-Unregistered ") and r["Path"] == str(owner)]
assert set(unregistered) <= set(helpers), unregistered

report_sha = sha(report_path)
source = (worktree / path).read_text()
statement = re.search(r"^theorem neg_sqrt_mul_tail_le\b.*?(?= := by\n)", source, re.M | re.S)[0]
frozen = {str(p): read_json(worktree / f"Golden/Frozen/state/{p}.json")["statement_id"]
          for p in (path, owner)}
seed_line = next(x for x in (out / "donor-seed.log").read_text().splitlines()
                 if x.startswith("LEAN_CACHE "))
seed = json.loads(seed_line.removeprefix("LEAN_CACHE "))
assert seed["status"] == "seeded" and seed["method"] == "clonefile"
assert seed["mathlib_olean_state"] == seed["project_olean_state"] == "warm"

conclusion = {
    "status": "implemented-and-verified",
    "worktree": str(worktree),
    "protected_base": base,
    "theorem": name,
    "lean_statement": statement,
    "checked_scope": "Arbitrary real kernels integrable on Ioi x with exp 1 ≤ x ≤ B and A ≥ 0. "
        "The weighted lower bound holds on Icc x B and the terminal defect is bounded below by -D / sqrt B. "
        "D ranges over all reals and x=B is allowed.",
    "integral": "The proof uses the exact Ioc x B integral of t^(-3/2), equal to 2/sqrt x - 2/sqrt B.",
    "proof_shape": "content",
    "admission_basis": "escape-witness",
    "escape_witness": "The two inverse identities isolate the terminal defect after the disjoint integral split. "
        "A signed comparison on that finite interval gives a stronger endpoint-dependent gain.",
    "statement_identity": item["statement_id"],
    "axioms": item["axioms"],
    "reuse": {"owner": str(owner), "visibility_only": helpers, "additional_result": "inverse"},
    "registration": {
        "state": binding["state"], "bridge_kind": binding["bridge_kind"],
        "evidence_ref": binding["certificate"]["evidence_ref"],
        "continuation": binding["escape_continues"]["kind"],
        "observation": "The readout is the unweighted tail operator used at x. The terminal premise retains the actual tail at B.",
        "witness": "The kernel-checked rejected-family proof uses k=0, x=B=exp 1 and A=D=0.",
        "visibility_decision": "The five exposed lemmas retain their original statements and proofs. "
            "The delivery registers the newly authored theorem.",
        "visibility_observations": unregistered
    },
    "frozen": frozen,
    "donor": {"path": seed["donor"], "method": seed["method"], "pin": seed["pin_sha256"],
              "project": seed["project_olean_state"], "mathlib": seed["mathlib_olean_state"],
              "log": str(out / "donor-seed.log")},
    "checks": checks,
    "delta_protected_paths": protected,
    "report": {"path": str(report_path), "sha256": report_sha, "modules": len(report["modules"]),
               "roots": str(out / "targets.txt")},
    "source_evidence": {"candidate": str(out.parent / "finite-window-source/WeightedTailFiniteWindow.lean"),
        "patch": str(patch), "patch_sha256": sha(patch), "files": {p: sha(worktree / p) for p in changed}},
    "review": "Independent pre-freeze review matched the complete statement, source reuse, "
        "proof fidelity and the canonical Blueprint.",
    "handoff": "The caller's existing worktree and warm cache are retained for publication. "
        "The source patch and verification evidence are stored in the durable evidence directory."
}

result = attempt / "result.json"
sentinel = attempt / "completion.sentinel"
assert not result.exists() and not sentinel.exists()
payload = {"conclusion": conclusion, "log_ref": checks["check-delta"]["log"]}
atomic_write(result, (json.dumps(payload, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode())
assert read_json(result) == payload
atomic_write(sentinel, b"complete\n")
print(result)
print(sentinel)
