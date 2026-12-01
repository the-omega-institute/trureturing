import hashlib
import json
import re
import sys
from pathlib import Path

out = Path(__file__).resolve().parent
baseline = out.parent / "fixed-layer-aggregate-native-verification"
scope = "D5.S3.Arith.Robin.PriceRecord"
aggregate = f"{scope}.FixedLayerAggregate"
d5 = Path(aggregate.replace(".", "/") + ".lean")
reg = Path("Reg") / d5
owners = {
    "FixedLayerFiniteActivation": "layerGain_eq_eulerTerm_sub",
    "IntegerInfimumSecondOrder": "log_pow_over_H_rpow",
    "RealInfimumPrimeBoundary": "prefixEll_atTop",
    "IntegerInfimumSharpLimit": "fixed_price_tangent_bound",
}
writer_modules = {aggregate, *(f"{scope}.{owner}" for owner in owners)}
removed = {
    "layerGain_eq_eulerDifference": "layerGain_eq_eulerTerm_sub",
    "log_pow_over_H_rpow": "log_pow_over_H_rpow",
    "ell_atTop": "prefixEll_atTop",
}
allowed_axioms = {"Classical.choice", "Quot.sound", "propext"}

def read(path):
    return json.loads(path.read_bytes())

def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()

def report(path):
    return {row["module"]: row for row in read(path)["modules"]}

def declarations(row):
    return {d["name"]: d for d in row["declarations"] if d["include_in_statement"]}

def frozen_projection(row):
    items = sorted(declarations(row).values(),
                   key=lambda d: (d["name_key"].encode("utf-16-be"), d["kind"], d["statement_id"]))
    material = {"schema": "module-statement-v1", "module_path": row["source_path"],
                "declarations": [
                    {"kind": d["kind"], "name_key": d["name_key"], "statement_id": d["statement_id"]}
                    for d in items
                ]}
    canonical = (json.dumps(material, ensure_ascii=False, sort_keys=True) + "\n").encode()
    return {
        "statement_id": digest(b"trureturing:statement:v1\x00" + canonical),
        "declarations": [{"declaration_name_key": d["name_key"], "kind": d["kind"]} for d in items],
    }

def registrations(data):
    if isinstance(data, dict):
        if "state" in data and data.get("key", {}).get("theorem") in theorems:
            yield data
        for child in data.values():
            yield from registrations(child)
    elif isinstance(data, list):
        for child in data:
            yield from registrations(child)

def statement(text, name):
    match = re.search(r"^theorem " + name + r" .*? := by$", text, re.M | re.S)
    assert match, name
    return match.group().removesuffix(" := by")

before = report(baseline / "aggregate.report.json")
sharp_before = report(out.parent / "sharp-native-verification" / "sharp.report.json")
before[f"{scope}.IntegerInfimumSharpLimit"] = sharp_before[f"{scope}.IntegerInfimumSharpLimit"]
baseline_records = read(baseline / "verification.json")
report_path = out / "affected.report.json"
modules = report(report_path)
targets = (out / "targets.txt").read_text().splitlines()
assert set(targets) <= modules.keys(), sorted(set(targets) - modules.keys())
for name in targets:
    row = modules[name]
    path = Path(row["source_path"])
    assert row["source_sha256"] == digest(path.read_bytes()), path
for name in writer_modules | {f"Reg.{aggregate}"}:
    row = modules[name]
    assert not row.get("information_registration_errors"), row.get("information_registration_errors")
    for decl in row["declarations"]:
        assert decl["kind"] != "axiom" and set(decl["axioms"]) <= allowed_axioms, decl

old_aggregate = declarations(before[aggregate])
new_aggregate = declarations(modules[aggregate])
for duplicate in removed:
    assert any(n.startswith("_private.") and n.endswith(f".{duplicate}") for n in old_aggregate), duplicate
    assert not any(n.endswith(f".{duplicate}") for n in new_aggregate), duplicate

visibility = []
for owner, local_name in owners.items():
    module = f"{scope}.{owner}"
    qualified = f"{module}.{local_name}"
    after_row = modules[module]
    before_row = before[module]
    path = Path(after_row["source_path"])
    prior = (out / "prior" / path).read_bytes()
    assert digest(prior) == before_row["source_sha256"], path
    visibility_only = re.sub(rb"^private (?=(lemma|theorem) " + local_name.encode() + rb"\b)",
                             b"", prior, count=1, flags=re.M)
    assert visibility_only == path.read_bytes(), path
    old = declarations(before_row)
    new = declarations(after_row)
    old_name, = (n for n in old if n.startswith("_private.") and n.endswith(f".{qualified}"))
    assert set(old) - {old_name} == set(new) - {qualified}, module
    assert all(old[n] == new[n] for n in old.keys() - {old_name}), module
    current = new[qualified]
    previous = old[old_name]
    for key in ["type_sha256", "kind", "axioms"]:
        assert previous[key] == current[key], (module, key)
    for duplicate, original in removed.items():
        if original == local_name:
            old_duplicate, = (decl for n, decl in old_aggregate.items() if n.endswith(f".{duplicate}"))
            assert old_duplicate["type_sha256"] == current["type_sha256"], duplicate
    visibility.append({"owner": module, "previous": previous, "current": current, "visibility_only": True})

prior_source = (out / "prior" / d5).read_text()
current_source = d5.read_text()
theorems = {}
for local_name, previous in baseline_records["theorems"].items():
    name = previous["name"]
    current = new_aggregate[name]
    assert current == old_aggregate[name], name
    source_statement = statement(current_source, local_name)
    assert source_statement == statement(prior_source, local_name) == previous["source_statement"], name
    theorems[name] = current | {"source_statement": source_statement}
assert {n for n in new_aggregate if not n.startswith("_private.")} == theorems.keys()

bound = {row["key"]["theorem"]: row for row in registrations(modules[f"Reg.{aggregate}"]["information_templates"])}
old_bindings = {row["key"]["theorem"]: row for row in baseline_records["registrations"]}
assert bound.keys() == old_bindings.keys() == theorems.keys()
for name, row in bound.items():
    assert row["state"] == "declared_validated" and row["bridge_kind"] == "source-equivalence", name
    assert row["registration_source_path"] == str(reg) and row["certificate"]["evidence_ref"], name
    source = row["certificate"]["source_binding"]
    assert source == old_bindings[name]["certificate"]["source_binding"], name
    assert source["source_name"] == name and source["source_owner"] == aggregate, name
    assert source["telescope_size"] == 2 and source["readouts"][0]["state_binder"] == 0, name
    assert row["escape_continues"] == old_bindings[name]["escape_continues"], name

for path in [reg, *[Path("Blueprint") / d5.with_suffix(s) for s in [".scribe.cs", ".md"]]]:
    assert path.read_bytes() == (out / "prior" / path).read_bytes(), path

freezes = []
needs_writer = []
for name, row in modules.items():
    if not name.startswith("D5."):
        continue
    path = Path("Golden/Frozen/state") / f"{row['source_path']}.json"
    if not path.exists():
        assert name not in writer_modules, path
        continue
    pin = read(path)
    expected = frozen_projection(row)
    assert row["source_sha256"] == digest(Path(row["source_path"]).read_bytes()), name
    prior = out / "prior" / path
    previous = read(prior) if prior.exists() else pin
    if prior.exists():
        assert previous == frozen_projection(before[name]), name
    if pin != expected:
        needs_writer.append(name)
    freezes.append({"module": name, "path": str(path), "affected_target": name in targets,
                    "before_statement_id": previous["statement_id"],
                    "current_statement_id": pin["statement_id"], "expected_statement_id": expected["statement_id"],
                    "declarations": len(expected["declarations"]), "matches_report": pin == expected})

if "--after-writer" in sys.argv:
    assert not needs_writer, needs_writer
else:
    assert set(needs_writer) == writer_modules, needs_writer

print(json.dumps({"report": str(report_path), "report_sha256": digest(report_path.read_bytes()),
                  "target_count": len(targets), "reported_module_count": len(modules),
                  "published_owner_declarations": visibility, "theorems": theorems,
                  "registrations": bound, "freezes": freezes,
                  "freeze_mismatches": needs_writer}, ensure_ascii=False, indent=2, allow_nan=False))
