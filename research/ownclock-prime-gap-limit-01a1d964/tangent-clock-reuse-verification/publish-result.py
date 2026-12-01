import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

out = Path(__file__).resolve().parent
attempt = Path("/Users/macstudio/.sshx/6b02ded190d3469357cf166a/attempt-1")
root = Path("/Users/macstudio/omega/trureturing-01a1d964")
assert Path.cwd() == root
head = "14cbafec73a2a591aa94e2aa0d120703cb7c1b2b"
assert subprocess.check_output(["git", "rev-parse", "HEAD"]).decode().strip() == head
assert subprocess.check_output(["git", "diff", "--cached", "--name-only"]) == b""
assert subprocess.check_output(["git", "ls-files", "--others", "--exclude-standard"]) == b""

verified = out / "verification.json"
shutil.copyfile(out / "logs/final-verify.log", verified)
result = json.loads(verified.read_bytes())


def exit_code(stage):
    return int((out / f"logs/{stage}.exit").read_text())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


required = ("affected-plan", "lean-final", "emit", "affected-report", "pre-align",
            "freeze-report", "ledger-align", "content-check", "check-current",
            "diff-check", "final-verify")
assert all(exit_code(stage) == 0 for stage in required)
assert exit_code("check-delta") in (0, 3)
assert len(result["registrations"]) == 2
pins = result["freeze_verification"]
affected = {m: p for m, p in pins.items() if p["affected_importer_or_owner"]}
assert affected and all(p["matches_report"] for p in pins.values())
assert all(exit_code("ledger-frozen-" + m.rsplit(".", 1)[1]) == 0 for m in affected)

patch = out / "reuse.patch"
patch.write_bytes(subprocess.check_output(["git", "diff", "--binary", "--full-index", head, "--"]))
subprocess.run(["git", "apply", "--reverse", "--check", str(patch)], check=True)
changed = subprocess.check_output(["git", "diff", "--name-only", "-z", head, "--"])
paths = [Path(p.decode()) for p in changed.split(b"\0") if p]
scope = Path("D5/S3/Arith/Robin/PriceRecord")
reg = Path("Reg") / scope / "FixedPriceMinimizerClock.lean"
source_files = {}
for path in sorted(set(paths + [reg])):
    target = out / "source" / path
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(path, target)
    assert path.read_bytes() == target.read_bytes()
    source_files[str(path)] = {"path": str(target), "sha256": sha(target)}

updated = [p["path"] for p in affected.values()
           if p["current_statement_id"] != p["baseline_statement_id"]]
assert set(updated) == {str(p) for p in paths if p.parts[:3] == ("Golden", "Frozen", "state")}

manifest = out / "evidence.sha256"
files = sorted(p for p in out.rglob("*") if p.is_file() and p != manifest)
manifest.write_text("".join(f"{sha(p)}  {p.relative_to(out)}\n" for p in files))
subprocess.run(["shasum", "-a", "256", "-c", str(manifest)], cwd=out, check=True,
               stdout=subprocess.DEVNULL)

delta = json.loads((out / "logs/check-delta.log").read_text().splitlines()[-1])
delta_diagnostics = delta["diagnostics"]
assert not any(d["AdmissionEffect"] == 1 for d in delta_diagnostics)
conclusion = {
    "stage": "implementation",
    "verdict": "no-verdict-required",
    "status": "implemented_compiled_registered_and_frozen_locally",
    "pull_request": 33231,
    "reviewed_head": head,
    "worktree": str(root),
    "git_common_dir": "/Users/macstudio/omega/trureturing/.git",
    "repair": {
        "theta": "Composed EulerLayerRootCorrection.theta_sqrt_scale with prefixH_atTop.",
        "endpoints": "Composed FixedLayerRootAsymptotic.scaled_beta_tendsto at j=2 with t=sqrt(prefixH P), and compared with lam(P)/prefixPrice(P).",
        "scaled_beta_visibility": "Removed private in the original owner. The theorem statement and proof are byte-identical.",
        "sqrt": "Used Real.tendsto_sqrt_atTop directly at both proof sites.",
        "log_two": "Used Real.log_two_gt_d9 in local arithmetic, the majorant (2/log 2) H log H, and symbolic constants for tail majorization.",
        "cost": "Cancelled unchanged coordinates in the original linear-cost sum, then converted the single remaining coordinate to localCost.",
        "removed_declarations": result["removed_declarations"],
        "removed_exact_type_duplicates": result["removed_exact_type_duplicates"],
        "clock_theorem_type_collisions": result["clock_theorem_type_collisions"],
        "direct_clock_imports": result["direct_clock_imports"],
    },
    "theorem_identity": result["theorems"],
    "registrations": [{key: b[key] for key in ("key", "state", "bridge_kind", "registration_source_path")}
                      | {"evidence_ref": b["certificate"]["evidence_ref"]} for b in result["registrations"]],
    "verification": {
        "python": "3.12.13",
        "build": "Explicit scoped make lean and make lean-report-scoped, canonical warm donor and omega-gate",
        "affected_targets": result["target_count"],
        "compiled_report_modules": result["module_count"],
        "exits": {p.stem: int(p.read_text()) for p in sorted((out / "logs").glob("*.exit"))},
    },
    "freeze_verification": {
        "writer": "StrataLint ledger-align",
        "affected_frozen_targets_verified": sorted(affected),
        "all_frozen_modules_verified_in_report": len(pins),
        "updated": sorted(updated),
        "mismatches": 0,
    },
    "delta_check": {
        "raw_exit": exit_code("check-delta"),
        "blocking_diagnostics": [],
        "protected_surface": [d for d in delta_diagnostics if d["AdmissionEffect"] == 2],
        "advisories": [d for d in delta_diagnostics if d["RuleId"]["Value"] in ("SL-028", "SL-031")],
        "log": str(out / "logs/check-delta.log"),
    },
    "artifacts": {
        "directory": str(out),
        "source": source_files,
        "patch": {"path": str(patch), "sha256": sha(patch)},
        "affected_report": {"path": result["report"], "sha256": result["report_sha256"]},
        "freeze_report": {"path": str(out / "freeze.report.json"), "sha256": sha(out / "freeze.report.json")},
        "verification": str(verified),
        "checksum_manifest": str(manifest),
    },
    "publication": {"commits": 0, "pushes": 0, "new_worktrees": 0, "controller_owned": True},
    "retention": "Exact source snapshots and verification artifacts are in the requested durable directory. The canonical worktree contains the uncommitted repair for controller pickup.",
}

for name, data in (
    ("result.json", (json.dumps({"conclusion": conclusion, "log_ref": str(attempt / "worker.stdout.log")},
                                ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()),
    ("completion.sentinel", b"complete\n"),
):
    tmp = attempt / (name + ".tmp")
    with tmp.open("wb") as file:
        file.write(data)
        file.flush()
        os.fsync(file.fileno())
    tmp.replace(attempt / name)
assert set(json.loads((attempt / "result.json").read_bytes())) == {"conclusion", "log_ref"}
assert (attempt / "completion.sentinel").read_bytes() == b"complete\n"
