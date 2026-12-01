import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

out = Path(__file__).resolve().parent
base = (out / "base.txt").read_text().strip()
prefix = "D5.S3.Arith.Robin.PriceRecord."
correction = prefix + "FixedPriceTangentCorrection"
log_gap = prefix + "FixedPriceTangentLogGap"
unit = "fixed_price_tangent_correction_tendsto"
all_orders = "fixed_price_tangent_correction_log_power_tendsto"
bounds = "prefix_minimizers_tangent_bounds"
curvature = "tangent_remainder_quadratic"
standard = {"Classical.choice", "Quot.sound", "propext"}
source_selectors = {
    unit: (["fn", "fn", "arg"], 0, [], True),
    all_orders: (["body", "fn", "fn", "arg", "body", "body", "body", "value"], 1, [], False),
    bounds: (["arg", "body", "arg", "body", "arg", "body", "fn", "arg", "body",
              "body", "body", "body", "body", "value"], 3, [], False),
    curvature: (["body", "body", "body", "body", "fn", "arg", "arg"], 1, [0], False),
}

def sha(raw):
    return "sha256:" + hashlib.sha256(raw).hexdigest()

def repo(*args):
    return subprocess.check_output(["git", *args])

def read(path):
    return json.loads(path.read_bytes())

def modules(path):
    return {row["module"]: row for row in read(path)["modules"]}

def statement(source, name):
    return re.search(rb"^theorem " + name.encode() + rb"\b.*? := by", source, re.M | re.S)[0]

def registrations(node, names):
    if isinstance(node, dict):
        if node.get("key", {}).get("theorem") in names and "state" in node:
            yield node
        for value in node.values():
            yield from registrations(value, names)
    elif isinstance(node, list):
        for value in node:
            yield from registrations(value, names)

def validate_ledger(row):
    decls = sorted((d for d in row["declarations"] if d["include_in_statement"]),
                   key=lambda d: (d["name_key"].encode("utf-16-be"), d["kind"], d["statement_id"]))
    material = {
        "schema": "module-statement-v1",
        "module_path": row["source_path"],
        "declarations": [{key: d[key] for key in ("kind", "name_key", "statement_id")} for d in decls],
    }
    encoded = (json.dumps(material, ensure_ascii=False, sort_keys=True) + "\n").encode()
    path = "Golden/Frozen/state/" + row["source_path"] + ".json"
    expected = {
        "statement_id": sha(b"trureturing:statement:v1\0" + encoded),
        "declarations": [{"declaration_name_key": d["name_key"], "kind": d["kind"]} for d in decls],
    }
    assert read(Path(path)) == expected, path
    return {"path": path, "statement_id": expected["statement_id"], "declaration_count": len(decls)}

assert repo("rev-parse", "HEAD").decode().strip() == base
assert repo("rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip() == "/Users/macstudio/omega/trureturing/.git"
report = out / "final.report.json"
current = modules(report)
legacy = modules(out.parent / "tangent-log-clock-repair-verification/final.report.json")
assert len(current) >= 4
for row in current.values():
    actual_path = Path(row["source_path"])
    assert row["source_sha256"] == sha(actual_path.read_bytes()), actual_path

theorems, audits = {}, {}
for owner, expected in [(correction, {unit, bounds, curvature}), (log_gap, {all_orders})]:
    for module in (owner, "Reg." + owner):
        row = current[module]
        assert not row["information_registration_errors"], row["information_registration_errors"]
        for decl in row["declarations"]:
            assert set(decl["axioms"]) <= standard and decl["kind"] != "axiom", decl

    source = Path(current[owner]["source_path"])
    source_bytes = source.read_bytes()
    first_build = out.parent / "tangent-log-gap-first-build" / source.name
    assert source_bytes == first_build.read_bytes(), source
    owner_rows = {
        d["name"]: d for d in current[owner]["declarations"]
        if d["kind"] == "theorem" and d["include_in_statement"] and d["name"].startswith(owner + ".")
    }
    assert set(owner_rows) == {owner + "." + name for name in expected}, owner_rows.keys()
    for name, decl in owner_rows.items():
        leaf = name.rsplit(".", 1)[1]
        assert set(decl["axioms"]) == standard, name
        signature = statement(source_bytes, leaf)
        if leaf == unit:
            assert signature == statement(repo("show", f"{base}:{source}"), unit)
            prior, = [d for d in legacy[owner]["declarations"] if d["name"] == name]
            assert decl == prior, (decl, prior)
        theorems[name] = decl | {"source_statement": signature.decode().removesuffix(" := by")}

    reg_module = "Reg." + owner
    reg_path = current[reg_module]["source_path"]
    rows = list(registrations(current[reg_module]["information_templates"], owner_rows))
    assert len(rows) == len(expected) and set(r["key"]["theorem"] for r in rows) == set(owner_rows), rows
    for audit in rows:
        name = audit["key"]["theorem"]
        leaf = name.rsplit(".", 1)[1]
        assert audit["state"] == "declared_validated" and audit["diagnostic"] is None, audit
        assert audit["bridge_kind"] == "source-equivalence", audit
        assert audit["escape_continues"]["kind"] == "open", audit
        assert audit["binding_source_path"] == audit["registration_source_path"] == reg_path, audit
        certificate = audit["certificate"]
        assert certificate["evidence_ref"] and certificate["source_binding"], audit
        binding = certificate["source_binding"]
        assert binding["source_name"] == name and binding["source_owner"] == owner, audit
        selected, = binding["readouts"]
        path, state, coordinates, function = source_selectors[leaf]
        assert selected["path"] == path and selected["state_binder"] == state, audit
        assert binding["coordinates"] == coordinates and selected.get("function_operand", False) == function, audit
        assert selected["occurrence_identity"], audit
        if leaf == unit:
            old, = registrations(legacy[reg_module]["information_templates"], [name])
            assert audit == old, (audit, old)
        audits[name] = audit

result = {
    "base": base,
    "report": {"path": str(report), "sha256": sha(report.read_bytes()), "modules": len(current)},
    "theorems": theorems,
    "registrations": audits,
    "unit_limit_preserved": {"source_signature": True, "compiled_declaration": True, "registration": True},
}
if sys.argv[1] == "final":
    result["frozen"] = {owner: validate_ledger(current[owner]) for owner in (correction, log_gap)}
    predecessor = result["frozen"][correction]
    old_pin = json.loads(repo("show", f"{base}:{predecessor['path']}"))
    predecessor["base_statement_id"] = old_pin["statement_id"]
    predecessor["base_declaration_count"] = len(old_pin["declarations"])
    for owner in (correction, log_gap):
        module_path = current[owner]["source_path"]
        assert Path("Blueprint", module_path).with_suffix(".md").is_file()
    prior_dependencies = {}
    for line in (out / "logs/proof-dependencies.log").read_text().splitlines():
        if not line.startswith("DIRECT "):
            continue
        _, consumer, owner, dependency = line.split()
        owner_row = current[owner]
        path = Path("Golden/Frozen/state/" + owner_row["source_path"] + ".json")
        if owner in (correction, log_gap):
            continue
        prior = subprocess.run(["git", "show", f"{base}:{path}"], capture_output=True)
        if prior.returncode:
            assert not path.exists(), path
            continue
        matching = [d for d in owner_row["declarations"] if d["name"] == dependency
                    and d["include_in_statement"]]
        if not matching:
            continue
        decl, = matching
        membership = {(d["declaration_name_key"], d["kind"])
                      for d in json.loads(prior.stdout)["declarations"]}
        if (decl["name_key"], decl["kind"]) not in membership:
            continue
        gid = owner.replace(".", "/") + "." + dependency.removeprefix(owner + ".")
        prior_dependencies.setdefault(consumer, {})[gid] = decl["statement_id"]
    result["proof_shape"] = {
        log_gap + "." + all_orders: {
            "proof_shape": "content",
            "admission_basis": "escape-witness",
            "escape_witness": {
                "declaration": log_gap + ".scaled_tangent_quadratic_error_bounds",
                "proposition": "For H > 1, log H ≥ 1 and u ≥ 0, with Q = (1 + 1/log H) u²/(2H) and R = H log H tangentRemainder H (H + u), 0 ≤ Q − R ≤ 4(u/H)Q.",
                "derivation": "The lower density comparison uses an inverse fourth power and a Bernoulli bound. The resulting finite error estimate controls both remainder errors used in the final squeeze.",
            },
        },
        correction + "." + bounds: {
            "proof_shape": "content",
            "derivation": "Constructs both minimizers, bounds the nonlinear minimizer price, and applies the two opposite optimization inequalities to the tangent remainder.",
        },
        correction + "." + curvature: {
            "proof_shape": "bind-only",
            "origin": "Global log-log curvature bounds specialized at H and H + u.",
            "consumers": [correction + ".scaled_remainder_tendsto",
                          log_gap + ".scaled_tangent_quadratic_error_bounds"],
        },
    }
    for name, shape in result["proof_shape"].items():
        shape["direct_baseline_frozen_dependencies"] = prior_dependencies[name]
    result["other_log_gap_declarations"] = {
        "tangentQuadratic": "Private definition used by both error lemmas and the conclusion.",
        "scaled_tangent_quadratic_error_bounds": "Content. Finite density-ratio error estimate.",
        "scaled_remainder_log_power_tendsto": "Content. Uses the finite error estimate and a difference-of-squares comparison at every fixed log order.",
    }
print(json.dumps(result, ensure_ascii=False, indent=2))
