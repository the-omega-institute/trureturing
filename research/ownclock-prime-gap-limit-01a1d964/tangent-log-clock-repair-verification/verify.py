import hashlib
import json
import subprocess
from pathlib import Path

out = Path(__file__).resolve().parent
head = "fc24aecd8b3188b87f44a4d40362d353417ab4d2"
parent = "2520029d0b353702c0ddcf01a7c8630a0f54b0ef"
prefix = "D5.S3.Arith.Robin.PriceRecord."
owner = prefix + "IntegerInfimumSecondOrder"
target = prefix + "QuantitativeMovingPriceMinimizerClock"
lemma = owner + ".log_pow_over_sqrt_H"
theorem = target + ".moving_price_minimizer_clock_log_power_tendsto"
reg = "Reg." + target
axioms = ["Classical.choice", "Quot.sound", "propext"]


def git(*args):
    return subprocess.check_output(["git", *args])


def blob(path):
    return git("show", f"{head}:{path}")


def read(path):
    return json.loads(Path(path).read_bytes())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def index(report):
    rows = read(report)["modules"]
    indexed = {row["module"]: row for row in rows}
    assert len(rows) == len(indexed)
    return indexed


def declarations(row):
    return {d["name"]: d for d in row["declarations"]}


def freeze_from_report(row):
    entries = sorted(
        (d for d in row["declarations"] if d["include_in_statement"]),
        key=lambda d: (d["name_key"].encode("utf-16-be"), d["kind"], d["statement_id"]),
    )
    payload = {
        "schema": "module-statement-v1",
        "module_path": row["source_path"],
        "declarations": [
            {key: d[key] for key in ("kind", "name_key", "statement_id")} for d in entries
        ],
    }
    encoded = (json.dumps(payload, ensure_ascii=False, sort_keys=True) + "\n").encode()
    return {
        "statement_id": "sha256:" + sha(b"trureturing:statement:v1\0" + encoded),
        "declarations": [
            {"declaration_name_key": d["name_key"], "kind": d["kind"]} for d in entries
        ],
    }


def hashes_in_provenance(report, plan):
    path = Path(str(report) + ".provenance.json")
    provenance = read(path)
    assert provenance["report_sha256"] == sha(report.read_bytes())
    assert provenance["inputs"]["scope"]["roots"] == plan
    files = provenance["inputs"]["files"]
    assert all(sha(Path(path).read_bytes()) == expected for path, expected in files.items())
    return files


assert Path.cwd() == Path("/Users/macstudio/omega/trureturing-01a1d964")
assert git("rev-parse", "HEAD", "HEAD^", "--git-common-dir").decode().splitlines() == [
    head, parent, "/Users/macstudio/omega/trureturing/.git",
]
assert git("diff", "--cached", "--name-only", "-z") == b""
assert git("ls-files", "--others", "--exclude-standard", "-z") == b""

prior_dir = out.parent / "tangent-log-clock-native-verification"
prior_report = prior_dir / "affected-lean-report.json"
assert read(Path(str(prior_report) + ".provenance.json"))["report_sha256"] == sha(prior_report.read_bytes())
prior = index(prior_report)
final_report = out / "final.report.json"
repair_report = out / "repair.report.json"
final = index(final_report)
repair = index(repair_report)
pr_inputs = hashes_in_provenance(final_report, read(out / "pr-plan.json")["targets"])
repair_inputs = hashes_in_provenance(repair_report, read(out / "repair-plan.json")["targets"])
assert all(pr_inputs[path] == expected for path, expected in repair_inputs.items())

owner_path = Path(final[owner]["source_path"])
target_path = Path(final[target]["source_path"])
reg_path = Path(final[reg]["source_path"])
for module, path in ((owner, owner_path), (target, target_path), (reg, reg_path)):
    assert prior[module]["source_sha256"] == "sha256:" + sha(blob(path))
    assert final[module]["source_sha256"] == "sha256:" + sha(path.read_bytes())
    assert final[module] == repair[module]
assert owner_path.read_bytes() == blob(owner_path).replace(
    b"private lemma log_pow_over_sqrt_H (k", b"lemma log_pow_over_sqrt_H (k", 1,
)
target_source = target_path.read_bytes()
before_source = blob(target_path)
assert target_source.count(b"(log_pow_over_sqrt_H n).mul_const") == 2
assert b"logScale_tendsto" not in target_source
duplicate_start = before_source.index(b"private theorem logScale_tendsto")
duplicate_end = before_source.index(b"private theorem logScale_nonneg", duplicate_start)
expected_target = (before_source[:duplicate_start] + before_source[duplicate_end:])
expected_target = expected_target.replace(
    b"open IntegerInfimumSecondOrder (log_pow_over_H_rpow)",
    b"open IntegerInfimumSecondOrder (log_pow_over_H_rpow log_pow_over_sqrt_H)",
    1,
).replace(b"(logScale_tendsto n).mul_const", b"(log_pow_over_sqrt_H n).mul_const")
assert target_source == expected_target
theorem_marker = b"theorem moving_price_minimizer_clock_log_power_tendsto"
assert target_source.split(theorem_marker)[1] == before_source.split(theorem_marker)[1]
theorem_statement = theorem_marker + target_source.split(theorem_marker)[1].split(b" := by", 1)[0]
assert theorem_statement + b"\n" == (prior_dir / "exact-statement.txt").read_bytes()
(out / "exact-statement.txt").write_bytes(theorem_statement + b"\n")
assert reg_path.read_bytes() == blob(reg_path)
for suffix in (".scribe.cs", ".md"):
    path = Path("Blueprint") / target_path.with_suffix(suffix)
    assert path.read_bytes() == blob(path)

before_owner = declarations(prior[owner])
after_owner = declarations(final[owner])
old_lemma_name, = [name for name in before_owner if name.endswith("." + lemma)]
old_lemma = before_owner.pop(old_lemma_name)
new_lemma = after_owner.pop(lemma)
for key in ("kind", "type_sha256", "include_in_statement", "axioms"):
    assert old_lemma[key] == new_lemma[key]
assert new_lemma["axioms"] == axioms
assert before_owner == after_owner
before_target = declarations(prior[target])
duplicate, = [name for name in before_target if name.endswith(".logScale_tendsto")]
before_target.pop(duplicate)
after_target = declarations(final[target])
assert before_target == after_target
theorem_data = after_target[theorem]
assert theorem_data["axioms"] == axioms
baseline_receipt = read(prior_dir / "verification.json")
assert theorem_data == baseline_receipt["statement"]
assert prior[reg]["information_templates"] == final[reg]["information_templates"]
assert final[reg]["information_registration_errors"] == []
binding, = [r for r in final[reg]["information_templates"]["records"] if r["key"]["theorem"] == theorem]
assert binding == baseline_receipt["registration"]
assert binding["state"] == "declared_validated"
assert binding["bridge_kind"] == "source-equivalence"

dependencies = read(out / "affected-dependencies.json")
ledger_report = out / "ledger.report.json"
ledger_targets = sorted(path.removesuffix(".lean").replace("/", ".") for path in dependencies["frozen"])
ledger_inputs = hashes_in_provenance(ledger_report, ledger_targets)
ledger = index(ledger_report)
assert all(pr_inputs[path] == expected for path, expected in ledger_inputs.items())
freezes = {}
expected = {str(owner_path), str(target_path)}
for path in dependencies["frozen"]:
    state_path = Path("Golden/Frozen/state") / (path + ".json")
    module = path.removesuffix(".lean").replace("/", ".")
    assert final[module] == repair[module] == ledger[module]
    before_bytes = blob(state_path)
    before = json.loads(before_bytes)
    current = read(state_path)
    assert current == freeze_from_report(final[module])
    changed = state_path.read_bytes() != before_bytes
    assert changed == (module in {owner, target})
    if changed:
        expected.add(str(state_path))
    freezes[path] = {
        "old_pin": before["statement_id"],
        "new_pin": current["statement_id"],
        "changed": changed,
        "old_declaration_count": len(before["declarations"]),
        "new_declaration_count": len(current["declarations"]),
    }
assert set((out / "repair-changed.nul").read_bytes().rstrip(b"\0").decode().split("\0")) == expected
assert git("diff", "--name-only", "-z", head, "--") == (out / "repair-changed.nul").read_bytes()
assert git("diff", "--name-only", "-z", parent, "--") == (out / "pr-changed.nul").read_bytes()
patch = out / "tangent-log-clock-repair.patch"
patch.write_bytes(git("diff", "--binary", "--full-index", head, "--"))
record = {
    "pr": 33291,
    "head": head,
    "pr_base": parent,
    "theorem": {"compiled_identity_unchanged": True, "source_unchanged": True, **theorem_data},
    "registration": {"complete_record_unchanged": True, **binding},
    "visibility_migration": {"old": old_lemma, "new": new_lemma, "duplicate_removed": duplicate,
                             "direct_applications": 2},
    "affected_dependency_targets": dependencies["targets"],
    "frozen_pins": freezes,
    "reports": {
        report.name: {"sha256": sha(report.read_bytes()), "modules": len(rows),
                      "source_inputs_verified": len(files)}
        for report, rows, files in (
            (final_report, final, pr_inputs), (repair_report, repair, repair_inputs),
            (ledger_report, ledger, ledger_inputs),
        )
    },
    "changed_paths": {path: sha(Path(path).read_bytes()) for path in sorted(expected)},
    "patch_sha256": sha(patch.read_bytes()),
}
(out / "verification.json").write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n")
print(f"Verified unchanged compiled theorem and full {binding['state']} registration record")
print(f"Verified {len(freezes)} affected freezes against both reports and {len(pr_inputs)} report input hashes")
print(f"Saved exact-head patch for {len(expected)} paths")
