import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

out = Path(__file__).resolve().parent
attempt = Path("/Users/macstudio/.sshx/6b03275f12e5383003e31e5b/attempt-1")
head = "78599e6c28826505c7ce0820aa9c02fede577153"
prefix = "D5.S3.Arith.Robin.PriceRecord."
owner = prefix + "QuantitativeMovingPriceMinimizerClock"
log_gap = prefix + "FixedPriceTangentLogGap"
correction = prefix + "FixedPriceTangentCorrection"
promotions = ("baseCutoff_ratio", "baseCutoff_atTop")
standard = {"Classical.choice", "Quot.sound", "propext"}


def repo(*args):
    return subprocess.check_output(["git", *args])


def read(path):
    return json.loads(path.read_bytes())


def sha(raw):
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def modules(path):
    return {m["module"]: m for m in read(path)["modules"]}


def source_path(module):
    return Path(module.replace(".", "/") + ".lean")


def at_head(path):
    return repo("show", f"{head}:{path}")


def declaration(row, name):
    item, = (d for d in row["declarations"] if d["name"].endswith("." + name)
             and d["include_in_statement"])
    return item


def theorem_source(source, name):
    return re.search(rb"(?m)^(?:private )?theorem " + name.encode() +
                     rb"\b[\s\S]*? := by\n(?:[^\n]+\n)+", source)[0]


def signature(source, name):
    return theorem_source(source, name).split(b" := by\n", 1)[0]


def record_freeze(row):
    path = Path("Golden/Frozen/state", row["source_path"] + ".json")
    decls = sorted((d for d in row["declarations"] if d["include_in_statement"]),
                   key=lambda d: (d["name_key"].encode("utf-16-be"), d["kind"], d["statement_id"]))
    material = {
        "schema": "module-statement-v1",
        "module_path": row["source_path"],
        "declarations": [{key: d[key] for key in ("kind", "name_key", "statement_id")}
                         for d in decls],
    }
    expected = {
        "statement_id": sha(b"trureturing:statement:v1\0" +
                            (json.dumps(material, ensure_ascii=False, sort_keys=True) + "\n").encode()),
        "declarations": [{"declaration_name_key": d["name_key"], "kind": d["kind"]} for d in decls],
    }
    assert read(path) == expected, path
    return {"path": str(path), "statement_id": expected["statement_id"],
            "declarations": len(decls), "updated": path.read_bytes() != at_head(path)}


def validated_records(row):
    assert not row["information_registration_errors"], row["information_registration_errors"]
    records = row["information_templates"]["records"]
    result = {r["key"]["theorem"]: r for r in records}
    assert len(records) == len(result)
    for record in records:
        assert record["state"] == "declared_validated" and not record["diagnostic"], record
        assert record["bridge_kind"] == "source-equivalence", record
        assert record["escape_continues"]["kind"] == "open", record
        assert record["certificate"]["source_binding"] and record["certificate"]["evidence_ref"], record
    return result


def path_set(raw):
    return {Path(p.decode()) for p in raw.split(b"\0") if p}


assert repo("rev-parse", "HEAD").decode().strip() == head
common_dir = "/Users/macstudio/omega/trureturing/.git"
assert repo("rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip() == common_dir
assert not repo("diff", "--cached", "--name-only", "-z")
assert not repo("ls-files", "--others", "--exclude-standard", "-z")
report = out / "final.report.json"
now = modules(report)
baseline = modules(out.parent / "tangent-log-gap-integration/final.report.json")
legacy = modules(out.parent / "tangent-log-clock-repair-verification/final.report.json")
plan = read(out / "final-plan.json")
assert set(plan["targets"]) <= now.keys() and not plan["programs"]
for row in now.values():
    p = Path(row["source_path"])
    assert row["source_sha256"] == sha(p.read_bytes()), p

lean_changes = set(map(source_path, (owner, log_gap, "Reg." + log_gap)))
for module in (owner, log_gap, correction, "Reg." + owner, "Reg." + log_gap, "Reg." + correction):
    row = now[module]
    path = source_path(module)
    assert not re.search(rb"\b(sorry|admit|axiom)\b", path.read_bytes()), path
    assert not row["information_registration_errors"], row["information_registration_errors"]
    for d in row["declarations"]:
        assert d["kind"] != "axiom" and set(d["axioms"]) <= standard, d

owner_path = source_path(owner)
old_owner_src = at_head(owner_path)
new_owner_src = owner_path.read_bytes()
assert baseline[owner]["source_sha256"] == sha(old_owner_src)
promoted = {}
for leaf in promotions:
    old, new = (declaration(report_rows[owner], leaf) for report_rows in (baseline, now))
    assert new["name"] == owner + "." + leaf and old["name"].startswith("_private."), (new, old)
    assert set(new["axioms"]) == set(old["axioms"]) == standard
    before = theorem_source(old_owner_src, leaf)
    after = theorem_source(new_owner_src, leaf)
    assert before.split(b" := by\n", 1)[1].replace(b"[baseCutoff, ", b"[") == after.split(b" := by\n", 1)[1]
    expanded = (signature(old_owner_src, leaf).removeprefix(b"private ")
                .replace(b"baseCutoff P", b"cutoff 2 (prefixPrice P)")
                .replace(b"Tendsto baseCutoff atTop", b"Tendsto (fun P => cutoff 2 (prefixPrice P)) atTop"))
    assert expanded == signature(new_owner_src, leaf)
    promoted[new["name"]] = {
        "before": old, "after": new, "source_statement": expanded.decode(),
        "same_proof_after_alias_expansion": True,
    }
for module, leaf in [
    (owner, "moving_price_minimizer_clock_log_power_tendsto"),
    (log_gap, "fixed_price_tangent_correction_log_power_tendsto"),
    (correction, "fixed_price_tangent_correction_tendsto"),
    (correction, "prefix_minimizers_tangent_bounds"),
    (correction, "tangent_remainder_quadratic"),
]:
    assert declaration(now[module], leaf) == declaration(baseline[module], leaf), (module, leaf)
    p = source_path(module)
    assert signature(at_head(p), leaf) == signature(p.read_bytes(), leaf)
assert source_path(correction).read_bytes() == at_head(source_path(correction))
assert source_path("Reg." + correction).read_bytes() == at_head(source_path("Reg." + correction))

gap_path = source_path(log_gap)
before_gap, after_gap = at_head(gap_path), gap_path.read_bytes()
start, stop = b"private def tangentQuadratic", b"/-- The scaled gap between"
assert before_gap.split(start)[1].split(stop)[0] == after_gap.split(start)[1].split(stop)[0]
assert "(hL : 1 ≤ log H)".encode() in after_gap
assert b":= baseCutoff_ratio" in after_gap and b"have haNormalized" not in after_gap
reg_path = source_path("Reg." + log_gap)
before_reg, after_reg = at_head(reg_path), reg_path.read_bytes()
assert before_reg.split(b"\nabbrev signature", 1)[1].split(b"\nprivate theorem actual_dependence", 1)[0] == (
    after_reg.split(b"\nabbrev signature", 1)[1].split(b"\nprivate theorem actual_dependence", 1)[0])
assert before_reg.split(b"\ndef family", 1)[1] == after_reg.split(b"\ndef family", 1)[1]
assert b"baseCutoff_atTop.eventually_gt_atTop" in after_reg and b"root_atTop" not in after_reg

registrations = {}
for module, expected_count in [("Reg." + correction, 3), ("Reg." + log_gap, 1), ("Reg." + owner, 1)]:
    before = (baseline if module in baseline else legacy)[module]
    after = now[module]
    assert before["source_sha256"] == sha(at_head(source_path(module)))
    left, right = validated_records(before), validated_records(after)
    assert set(left) == set(right) and len(right) == expected_count, right
    for name, record in right.items():
        prior = left[name]
        assert record == prior, (module, name, record, prior)
        registrations[name] = record

frozen = {}
for module, row in now.items():
    path = Path("Golden/Frozen/state", row["source_path"] + ".json")
    if module.startswith("D5.") and path.is_file():
        frozen[module] = record_freeze(row)
assert {f["path"] for f in frozen.values() if f["updated"]} == {
    "Golden/Frozen/state/" + str(owner_path) + ".json"}
for module in (owner, log_gap, correction):
    assert module in frozen

check_names = ["lean", "report-prepare", "report-scoped", "freeze-report", "ledger-align",
               "ledger-frozen-FixedPriceTangentCorrection", "ledger-frozen-FixedPriceTangentLogGap",
               "ledger-frozen-QuantitativeMovingPriceMinimizerClock", "emit", "final-plan",
               "diff-check", "patch-check", "content-check", "check-current", "check-delta"]
checks = {}
for name in check_names + ["lean-initial"]:
    log = out / "logs" / (name + ".log")
    code = int(log.with_suffix(".exit").read_text())
    if name == "check-delta":
        assert code in (0, 3), code
    elif name != "lean-initial":
        assert code == 0, (name, code)
    checks[name] = {"raw_exit": code, "log": str(log), "command": str(log.with_suffix(".command"))}

pr_paths = path_set((out / "changed.nul").read_bytes())
repair_paths = path_set(repo("diff", "--name-only", "-z", head, "--"))
expected = lean_changes | {Path(frozen[owner]["path"])}
assert repair_paths == expected | {p for p in repair_paths if str(p) in {
    str(Path(path).with_suffix("").with_suffix(".md")) for path in plan["paths"]}}, repair_paths
assert pr_paths == path_set(repo("diff", "--name-only", "-z", "HEAD^", "--"))
delta_log = Path(checks["check-delta"]["log"])
decision, = (json.loads(l) for l in delta_log.read_text().splitlines() if l.startswith('{"executed"'))
diagnostics = decision["diagnostics"]
protected = [d for d in diagnostics if d["AdmissionEffect"] == 2]
assert all(d["AdmissionEffect"] in (0, 2) for d in diagnostics), diagnostics
if checks["check-delta"]["raw_exit"] == 3:
    assert all(d["RuleId"]["Value"] == "SL-022" for d in protected)
    assert {Path(d["Path"]) for d in protected} == {p for p in pr_paths if p.name.endswith(".scribe.cs")}
else:
    assert not protected

sources = {}
for path in sorted(pr_paths):
    copy = out / "source" / path
    copy.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(path, copy)
    sources[str(path)] = sha(copy.read_bytes())
legacy_unit = "fixed_price_tangent_correction_tendsto"
all_orders = "fixed_price_tangent_correction_log_power_tendsto"
verification = out / "verification.json"
result = {
    "stage": "implementation",
    "status": "completed",
    "pr": 33314,
    "head": head,
    "protected_base": repo("rev-parse", "HEAD^").decode().strip(),
    "summary": "Exposed and reused the two clamped-cutoff limits at their original owner.",
    "worktree": str(Path.cwd()),
    "common_git_dir": common_dir,
    "cache": "Reused the existing warm worktree cache with the canonical donor configured.",
    "changed_repair_paths": sorted(map(str, repair_paths)),
    "source_snapshot": str(out / "source"),
    "source_hashes": sources,
    "reviews_applied": [str(out.parent / "tangent-log-gap-review-terminal" / seat / "result.json")
                        for seat in ("architecture", "tests")],
    "publicized_theorems": promoted,
    "reused_by": {
        owner + ".baseCutoff_ratio": log_gap + "." + all_orders,
        owner + ".baseCutoff_atTop": "Reg." + log_gap + ".actual_dependence",
    },
    "preserved": {
        "all_order_limit": declaration(now[log_gap], all_orders),
        "unit_limit": declaration(now[correction], legacy_unit),
        "finite_curvature_bound": "Byte-identical through log H ≥ 1 and u ≥ 0.",
        "placeholders": 0,
    },
    "registrations": registrations,
    "report": {"path": str(report), "sha256": sha(report.read_bytes()),
               "roots": len(plan["targets"]), "modules": len(now)},
    "freeze": {"writer": "StrataLint ledger-align", "affected": {m: frozen[m] for m in
               (owner, log_gap, correction)}, "all_reported_pins_verified": len(frozen)},
    "blueprints": plan["paths"],
    "checks": checks,
    "delta": {"raw_exit": checks["check-delta"]["raw_exit"], "blocking_diagnostics": [],
              "protected_surface": protected,
              "advisories": [d for d in diagnostics if d["AdmissionEffect"] == 0]},
    "patch": str(out / "repair.patch"),
    "full_pr_patch": str(out / "pr-with-repair.patch"),
    "worktree_cleanup": "Retained the existing worktree and its warm cache for the uncommitted repair.",
    "side_effects": {"commit": False, "push": False, "new_pr": False, "judge_edit": False},
}
verification.write_text(json.dumps(result, indent=2, ensure_ascii=False, allow_nan=False) + "\n")

manifest = out / "evidence.sha256"
files = sorted(p for p in out.rglob("*") if p.is_file() and p != manifest)
manifest.write_text("".join(f"{sha(p.read_bytes())[7:]}  {p.relative_to(out)}\n" for p in files))
result["evidence_manifest"] = str(manifest)
payload = {"conclusion": result, "log_ref": str(verification)}
encoded = (json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode()
parsed = json.loads(encoded)
assert set(parsed) == {"conclusion", "log_ref"} and parsed["log_ref"]


def publish(path, data):
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


assert attempt.is_dir()
assert not (attempt / "result.json").exists() and not (attempt / "completion.sentinel").exists()
publish(attempt / "result.json", encoded)
publish(attempt / "completion.sentinel", b"complete\n")
print(verification)
print(attempt / "result.json")
print(attempt / "completion.sentinel")
