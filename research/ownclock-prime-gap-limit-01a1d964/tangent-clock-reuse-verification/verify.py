import hashlib
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

out = Path(__file__).resolve().parent
head = "14cbafec73a2a591aa94e2aa0d120703cb7c1b2b"
scope = "D5.S3.Arith.Robin.PriceRecord"
clock = f"{scope}.FixedPriceMinimizerClock"
owner = f"{scope}.FixedLayerRootAsymptotic"
reg = f"Reg.{clock}"
public = ("fixed_price_minimizer_clock_eventually_between", "fixed_price_minimizer_clock_tendsto")
public_names = {f"{clock}.{name}" for name in public}
standard = {"propext", "Classical.choice", "Quot.sound"}
baseline_path = out.parent / "tangent-clock-native-verification/affected.report.json"
report_path = out / "affected.report.json"


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def modules(path):
    return {row["module"]: row for row in read(path)["modules"]}


def repo(*args):
    return subprocess.check_output(["git", *args])


def at_head(path):
    return repo("show", f"{head}:{path}")


def source(row):
    return Path(row["source_path"])


def included(row):
    return {d["name"]: d for d in row["declarations"] if d["include_in_statement"]}


def lookup(row, name):
    match, = (d for n, d in included(row).items() if n.endswith("." + name))
    return match


def statement(text, kind, name, end):
    return re.search(rb"^" + kind + b" " + name.encode() + rb"\b.*?" + end, text, re.M | re.S)[0]


def frozen_projection(row):
    items = sorted(included(row).values(),
                   key=lambda d: (d["name_key"].encode("utf-16-be"), d["kind"], d["statement_id"]))
    material = {"schema": "module-statement-v1", "module_path": row["source_path"],
                "declarations": [{"kind": d["kind"], "name_key": d["name_key"],
                                  "statement_id": d["statement_id"]} for d in items]}
    encoded = (json.dumps(material, ensure_ascii=False, sort_keys=True) + "\n").encode()
    return {"statement_id": digest(b"trureturing:statement:v1\x00" + encoded),
            "declarations": [{"declaration_name_key": d["name_key"], "kind": d["kind"]} for d in items]}


def registrations(obj):
    if isinstance(obj, dict):
        if "state" in obj and obj.get("key", {}).get("theorem") in public_names:
            yield obj
        for value in obj.values():
            yield from registrations(value)
    elif isinstance(obj, list):
        for value in obj:
            yield from registrations(value)


assert repo("rev-parse", "HEAD").decode().strip() == head
assert repo("rev-parse", "--git-common-dir").decode().strip() == "/Users/macstudio/omega/trureturing/.git"
baseline = modules(baseline_path)
current = modules(report_path)
plan = read(out / "affected-plan.json")
assert set(plan["targets"]) <= current.keys()
for row in current.values():
    assert row["source_sha256"] == digest(source(row).read_bytes()), source(row)

old_clock = baseline[clock]
new_clock = current[clock]
old_source = at_head(source(old_clock))
new_source = source(new_clock).read_bytes()
assert old_clock["source_sha256"] == digest(old_source)
assert statement(old_source, b"def", "IsMinimizer", rb"\n\n") == statement(
    new_source, b"def", "IsMinimizer", rb"\n\n")
theorems = {}
for name in public:
    stmt = statement(new_source, b"theorem", name, rb" := by$")
    assert stmt == statement(old_source, b"theorem", name, rb" := by$")
    d = lookup(new_clock, name)
    assert d == lookup(old_clock, name) and set(d["axioms"]) == standard
    theorems[d["name"]] = d | {"source_statement": stmt.decode().removesuffix(" := by")}
assert {n for n, d in included(new_clock).items()
        if n.startswith(f"{clock}.") and d["kind"] == "theorem"} == public_names

new_owner = current[owner]
old_owner_source = at_head(source(new_owner))
expected = old_owner_source.replace(b"\nprivate theorem scaled_beta_tendsto ",
                                    b"\ntheorem scaled_beta_tendsto ")
assert expected != old_owner_source and expected == source(new_owner).read_bytes()
promoted = lookup(new_owner, "scaled_beta_tendsto")
assert promoted["name"] == f"{owner}.scaled_beta_tendsto"
assert set(promoted["axioms"]) == standard
for module in (clock, owner, reg):
    assert not re.search(rb"\b(sorry|admit|axiom)\b", source(current[module]).read_bytes())
    assert not current[module]["information_registration_errors"]
    for declaration in current[module]["declarations"]:
        assert declaration["kind"] != "axiom" and set(declaration["axioms"]) <= standard

old_reg = baseline[reg]
new_reg = current[reg]
assert source(new_reg).read_bytes() == at_head(source(new_reg)), source(new_reg)
old_bindings = {b["key"]["theorem"]: b for b in registrations(old_reg["information_templates"])}
bindings = list(registrations(new_reg["information_templates"]))
assert len(bindings) == 2 and {b["key"]["theorem"] for b in bindings} == public_names
for b in bindings:
    name = b["key"]["theorem"]
    assert b["state"] == "declared_validated" and b["bridge_kind"] == "source-equivalence"
    assert b["registration_source_path"] == str(source(new_reg)) and b["certificate"]["evidence_ref"]
    assert b["certificate"]["source_binding"] == old_bindings[name]["certificate"]["source_binding"]

removed = ("sqrt_prefix_atTop", "log_two_half", "endpoint_test", "gain_two_lower",
           "normalized_theta", "normalized_price")
assert all(not any(n.endswith("." + obsolete) for n in included(new_clock)) for obsolete in removed)
assert b"have hsplit" not in new_source
exact_repeats = []
for old, module, other in [
    ("sqrt_prefix_atTop", f"{scope}.IntegerInfimumSecondOrder", "sqrt_H_atTop"),
    ("log_two_half", f"{scope}.ActualBoundaryPriceGeometry", "log_two_half"),
]:
    previous = lookup(old_clock, old)
    predecessor = lookup(current[module], other)
    assert previous["type_sha256"] == predecessor["type_sha256"], (previous, predecessor)
    exact_repeats.append({"removed": previous["name"], "retained": predecessor["name"],
                          "type_sha256": previous["type_sha256"]})

by_type = defaultdict(set)
for rows in (baseline, current):
    for module, row in rows.items():
        for d in included(row).values():
            if d["kind"] == "theorem":
                by_type[d["type_sha256"]].add((module, d["name"]))
collisions = {}
for d in included(new_clock).values():
    if d["kind"] != "theorem":
        continue
    matches = sorted(by_type[d["type_sha256"]] - {(clock, d["name"])})
    if matches:
        collisions[d["name"]] = matches
assert not collisions, collisions

affected = {clock, owner}
while True:
    added = {m for m, row in current.items() if affected.intersection(row["imports"])} - affected
    if not added:
        break
    affected.update(added)
assert affected <= set(plan["targets"]), sorted(affected - set(plan["targets"]))
pins = {}
for name, row in current.items():
    pin = Path("Golden/Frozen/state") / (str(source(row)) + ".json")
    if not name.startswith("D5.") or not pin.is_file():
        continue
    previous = json.loads(at_head(pin))
    candidate = frozen_projection(row)
    observed = read(pin)
    if name not in affected:
        assert observed == candidate, (name, "predecessor pin differs from report")
    pins[name] = {"path": str(pin), "source_path": str(source(row)),
                  "affected_importer_or_owner": name in affected,
                  "baseline_statement_id": previous["statement_id"],
                  "current_statement_id": observed["statement_id"],
                  "compiled_statement_id": candidate["statement_id"],
                  "matches_report": observed == candidate}
if "--plan" in sys.argv:
    selectors = [p["source_path"] for name, p in sorted(pins.items()) if name in affected]
    (out / "frozen-selectors.txt").write_text("".join(p + "\n" for p in selectors))
    (out / "content-targets.paths").write_bytes(b"".join(
        str(source(current[name])).encode() + b"\0" for name in plan["targets"]))
    (out / "content-documents.paths").write_bytes(
        b"".join(p.encode() + b"\0" for p in plan["paths"]))
else:
    mismatches = [name for name, p in pins.items() if not p["matches_report"]]
    assert not mismatches, mismatches

checks = {p.stem: int(p.read_text()) for p in sorted((out / "logs").glob("*.exit"))}
summary = {"head": head, "report": str(report_path), "report_sha256": digest(report_path.read_bytes()),
           "target_count": len(plan["targets"]), "module_count": len(current),
           "compared_baseline_report": str(baseline_path), "theorems": theorems,
           "visibility_only": promoted, "removed_declarations": list(removed),
           "removed_exact_type_duplicates": exact_repeats, "clock_theorem_type_collisions": collisions,
           "direct_clock_imports": new_clock["imports"], "registrations": bindings,
           "freeze_verification": pins, "check_exits": checks}
print(json.dumps(summary, indent=2, ensure_ascii=False, allow_nan=False))
