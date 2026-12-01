import hashlib
import json
from pathlib import Path
import re
import sys

module = "D5.S3.Arith.Robin.PriceRecord.IntegerInfimumSecondOrder"
source = Path("D5/S3/Arith/Robin/PriceRecord/IntegerInfimumSecondOrder.lean")
reg_source = Path("Reg") / source
theorem = module + ".actual_integer_infimum_second_order"
proof_statement = """Tendsto (fun P : ℕ =>
      prefixEll P * (sqrt (prefixH P) * prefixEll P * integerInfimum (Nat.primesLE P) -
        2 * sqrt 2)) atTop (𝓝 (-sqrt 2 * (2 + log 2)))"""
report_path = Path(__file__).with_name("second-order.report.json")
report = json.loads(report_path.read_text())
modules = {entry["module"]: entry for entry in report["modules"]}
owner = modules[module]
reg = modules["Reg." + module]
public = [d for d in owner["declarations"] if d["include_in_statement"] and not d["name"].startswith("_private.")]
assert len(public) == 1 and public[0]["name"] == theorem and public[0]["kind"] == "theorem", public
assert re.search(r"^theorem actual_integer_infimum_second_order :\n    (.*?) := by", 
                 source.read_text(), re.M | re.S).group(1) == proof_statement
candidate_axioms = {"Classical.choice", "Quot.sound", "propext"}
for block, path in ((owner, source), (reg, reg_source)):
    assert block["source_path"] == str(path)
    recorded = block["source_sha256"].removeprefix("sha256:")
    assert recorded == hashlib.sha256(path.read_bytes()).hexdigest(), (path, recorded)
    assert not block.get("information_registration_errors"), block
    for decl in block["declarations"]:
        assert decl["kind"] != "axiom" and set(decl["axioms"]) <= candidate_axioms, decl

def records(data):
    if isinstance(data, dict):
        if data.get("key", {}).get("theorem") == theorem and "state" in data:
            yield data
        for value in data.values():
            yield from records(value)
    elif isinstance(data, list):
        for value in data:
            yield from records(value)

reg_records = list(records(reg.get("information_templates", {})))
assert len(reg_records) == 1, reg_records
registration = reg_records[0]
assert registration["state"] == "declared_validated", registration
assert registration["registration_source_path"] == str(reg_source)
assert registration["bridge_kind"] == "source-equivalence"
certificate = registration["certificate"]
binding = certificate["source_binding"]
assert binding["source_owner"] == module and binding["source_name"] == theorem, binding
assert binding["telescope_size"] == 0 and binding["coordinates"] == []
assert len(binding["readouts"]) == 1
readout = binding["readouts"][0]
assert readout["path"] == ["fn", "fn", "arg"] and readout["function_operand"] is True
assert certificate["evidence_ref"]

rendered_path = Path("Blueprint") / source.with_suffix(".md")
assert rendered_path.is_file()
rendered = rendered_path.read_text()
for fragment in ("ell·(D·integerInfimum(S) − 2√2)", "−√2(2 + log 2)", "t < p ≤ P",
                 "F(t) − F(P)", "full image", "B²(1/2 + log B/ell) = 1"):
    assert fragment in rendered, fragment

state = None
if "--frozen" in sys.argv:
    state_path = Path("Golden/Frozen/state") / (str(source) + ".json")
    state = json.loads(state_path.read_text())
    actual_declarations = sorted((d["declaration_name_key"], d["kind"])
                                 for d in state["declarations"])
    expected_declarations = sorted((d["name_key"], d["kind"])
                                   for d in owner["declarations"] if d["include_in_statement"])
    assert actual_declarations == expected_declarations, state
    assert state["statement_id"].startswith("sha256:")

result = {
    "scope": {"modules": len(modules), "declarations": sum(len(m["declarations"]) for m in modules.values())},
    "report_sha256": hashlib.sha256(report_path.read_bytes()).hexdigest(),
    "statement": proof_statement, "declaration": public[0],
    "registration": registration, "freeze_state": state,
    "source_sha256": {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in (source, reg_source, rendered_path, rendered_path.with_suffix(".scribe.cs"))},
}
print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))
