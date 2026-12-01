import hashlib
import json
from pathlib import Path
import sys

proof_dir = Path(__file__).resolve().parent
draft_dir = proof_dir.parent
module = "D5.S3.Arith.Robin.PriceRecord.FixedLayerPrimeTail"
source = Path(module.replace(".", "/") + ".lean")
reg_source = Path("Reg") / source
scribe = Path("Blueprint") / source.with_suffix(".scribe.cs")
markdown = Path("Blueprint") / source.with_suffix(".md")
state_path = Path("Golden/Frozen/state") / (str(source) + ".json")
wanted = {"prime_power_tail_tendsto": 8, "activation_layer_tendsto": 2}
axioms = {"Classical.choice", "Quot.sound", "propext"}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_text())

report_path = proof_dir / "fixed-layer-tail.report.json"
modules = {item["module"]: item for item in read(report_path)["modules"]}
owner = modules[module]
reg = modules["Reg." + module]
for entry, path in ((owner, source), (reg, reg_source)):
    assert entry["source_path"] == str(path)
    assert entry["source_sha256"].removeprefix("sha256:") == digest(path)
    assert not entry.get("information_registration_errors"), entry.get("information_registration_errors")
    for declaration in entry["declarations"]:
        assert declaration["kind"] != "axiom" and set(declaration["axioms"]) <= axioms, declaration

public = {d["name"].rsplit(".", 1)[-1]: d for d in owner["declarations"]
          if d["include_in_statement"] and d["kind"] == "theorem" and not d["name"].startswith("_private.")}
assert public.keys() == wanted.keys(), public
source_text = source.read_text()
input_envelope = read(draft_dir / "fixed-layer-tail-terminal" / "result.json")
for target in input_envelope["conclusion"]["declarations"]:
    name = target["name"].rsplit(".", 1)[-1]
    assert target["source_statement"] + " := by" in source_text, target["source_statement"]
    public[name]["source_statement"] = target["source_statement"]
    public[name]["limit"] = target["statement"]
assert "min (prefixPrice P * log (p : ℝ)) (1 / (p : ℝ) ^ m)" in source_text
assert "∑ p ∈ primeInterval y z, 1 / (p : ℝ) ^ m" in source_text

def find_registrations(data):
    if isinstance(data, dict):
        if data.get("key", {}).get("theorem") in {d["name"] for d in public.values()} and "state" in data:
            yield data
        for value in data.values():
            yield from find_registrations(value)
    elif isinstance(data, list):
        for value in data:
            yield from find_registrations(value)

registrations = list(find_registrations(reg.get("information_templates", {})))
assert len(registrations) == 2, registrations
assert {r["key"]["theorem"] for r in registrations} == {d["name"] for d in public.values()}
for r in registrations:
    assert r["state"] == "declared_validated", r
    assert r["registration_source_path"] == str(reg_source), r
    assert r["bridge_kind"] == "source-equivalence", r
    certificate = r["certificate"]
    assert certificate["evidence_ref"], r
    binding = certificate["source_binding"]
    assert binding["source_owner"] == module and binding["source_name"] == r["key"]["theorem"], binding
    assert len(binding["coordinates"]) == 1 and len(binding["readouts"]) == 1, binding
    assert binding["readouts"][0]["state_binder"] == 0, binding
    assert binding["telescope_size"] == wanted[r["key"]["theorem"].rsplit(".", 1)[-1]], binding

paths = [source, reg_source, scribe, markdown]
rendered = markdown.read_text()
for fragment in ("prime_power_tail_tendsto", "activation_layer_tendsto", "y < p ≤ z",
                 "6η", "prefixPrice", "m/(m−1)"):
    assert fragment in rendered, fragment

frozen = None
if "--frozen" in sys.argv:
    frozen = read(state_path)
    expected = sorted((d["name_key"], d["kind"])
                      for d in owner["declarations"] if d["include_in_statement"])
    got = sorted((d["declaration_name_key"], d["kind"])
                 for d in frozen["declarations"])
    assert got == expected, frozen
    paths.append(state_path)

print(json.dumps(dict(
    scope={"modules": len(modules), "report": str(report_path), "report_sha256": digest(report_path)},
    theorems=public, registrations=registrations, freeze_state=frozen,
    source_sha256={str(path): digest(path) for path in paths},
), ensure_ascii=False, indent=2, allow_nan=False))
