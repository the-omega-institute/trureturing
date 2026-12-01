import hashlib
import json
from pathlib import Path
import re
import sys

workspace = Path.cwd()
out = Path("/Users/macstudio/omega/research/rh-formalization-20261101/"
           "ownclock-prime-gap-limit-01a1d964/fixed-layer-aggregate-native-verification")
module = "D5.S3.Arith.Robin.PriceRecord.FixedLayerAggregate"
source = Path(module.replace(".", "/") + ".lean")
reg = Path("Reg") / source
scribe = Path("Blueprint") / source.with_suffix(".scribe.cs")
rendered = scribe.with_suffix("").with_suffix(".md")
state = Path("Golden/Frozen/state") / (str(source) + ".json")
wanted = {"actual_integer_infimum_all_fixed_layers",
          "actual_integer_infimum_fixed_layer_residual"}
allowed_axioms = {"Classical.choice", "Quot.sound", "propext"}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_text())

def visit(data):
    if isinstance(data, dict):
        if "state" in data and data.get("key", {}).get("theorem") in qualified:
            yield data
        for child in data.values():
            yield from visit(child)
    elif isinstance(data, list):
        for child in data:
            yield from visit(child)

def declarations(mod):
    return [d for d in mod["declarations"] if d["include_in_statement"]]

report = out / "aggregate.report.json"
modules = {item["module"]: item for item in read(report)["modules"]}
owner = modules[module]
registration_module = modules["Reg." + module]
for entry, path in ((owner, source), (registration_module, reg)):
    assert entry["source_path"] == str(path), entry["source_path"]
    assert entry["source_sha256"].removeprefix("sha256:") == sha(path), path
    assert not entry.get("information_registration_errors"), entry.get("information_registration_errors")
    for d in entry["declarations"]:
        assert d["kind"] != "axiom" and set(d["axioms"]) <= allowed_axioms, d
    assert not re.search(r"\b(sorry|admit|axiom)\b", path.read_text()), path

public = {d["name"].rsplit(".", 1)[-1]: d for d in declarations(owner)
          if not d["name"].startswith("_private.")}
assert set(public) == wanted and all(d["kind"] == "theorem" for d in public.values()), public
qualified = {d["name"] for d in public.values()}
for name, d in public.items():
    match = re.search(r"^theorem " + name + r" .*? := by$", source.read_text(), re.M | re.S)
    assert match, name
    d["source_statement"] = match.group().removesuffix(" := by")
    assert "integerInfimum (Nat.primesLE P)" in d["source_statement"]
assert "Finset.Ioc 1 m, ∑ p ∈ Nat.primesLE P" in public["actual_integer_infimum_all_fixed_layers"]["source_statement"]
assert "min (prefixPrice P * log (p : ℝ)) (1 / (p : ℝ) ^ j)" in public["actual_integer_infimum_all_fixed_layers"]["source_statement"]
assert "Finset.Ioc 1 (m - 1), activationLayer j P" in public["actual_integer_infimum_fixed_layer_residual"]["source_statement"]

registrations = list(visit(registration_module.get("information_templates", {})))
assert len(registrations) == 2 and {r["key"]["theorem"] for r in registrations} == qualified, registrations
for r in registrations:
    assert r["state"] == "declared_validated", r
    assert r["registration_source_path"] == str(reg), r
    assert r["bridge_kind"] == "source-equivalence", r
    assert r["certificate"]["evidence_ref"], r
    bound = r["certificate"]["source_binding"]
    assert bound["source_owner"] == module and bound["source_name"] == r["key"]["theorem"], bound
    assert bound["telescope_size"] == 2 and len(bound["coordinates"]) == len(bound["readouts"]) == 1, bound
    assert bound["readouts"][0]["state_binder"] == 0, bound

frozen = read(state) if "--frozen" in sys.argv else None
paths = [source, reg, scribe, rendered]
for name in wanted:
    assert name in rendered.read_text(), name
if frozen:
    assert sorted((d["declaration_name_key"], d["kind"]) for d in frozen["declarations"]) == sorted(
        (d["name_key"], d["kind"]) for d in declarations(owner)), frozen
    paths.append(state)
direct_imports = []
for name in owner["imports"]:
    if isinstance(name, str) and name.startswith("D5."):
        path = Path("Golden/Frozen/state") / (name.replace(".", "/") + ".lean.json")
        if path.is_file():
            direct_imports.append({"gid": name.replace(".", "/"),
                                   "statement_id": read(path)["statement_id"]})
print(json.dumps({
    "scope": {"modules": len(modules), "path": str(report), "sha256": sha(report)},
    "theorems": public,
    "registrations": registrations,
    "freeze_state": frozen,
    "direct_frozen_imports": direct_imports,
    "source_sha256": {str(path): sha(path) for path in paths},
}, ensure_ascii=False, indent=2, allow_nan=False))
