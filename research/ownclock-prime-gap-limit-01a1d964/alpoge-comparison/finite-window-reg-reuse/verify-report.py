import hashlib
import json
from pathlib import Path

out = Path(__file__).resolve().parent
prior = out.with_name("finite-window-build")
module = "D5.S3.Weil.Mertens.WeightedTailFiniteWindow"
reg_module = f"Reg.{module}"
theorem = f"{module}.neg_sqrt_mul_tail_le"
reg_source = reg_module.replace(".", "/") + ".lean"
ordinary = ["Classical.choice", "Quot.sound", "propext"]


def load(path):
    return json.loads(path.read_bytes())


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def decl(modules, owner, name):
    record, = [record for record in modules[owner]["declarations"] if record["name"] == name]
    return record


def read_report(root):
    report = root / "final.report.json"
    digest = sha(report)
    checksum = report.with_suffix(".json.sha256").read_text().split()
    assert checksum == [digest, report.name], checksum
    attestation = dict(line.split("=", 1) for line in
                       report.with_suffix(".json.input.attestation").read_text().splitlines())
    assert attestation["report_sha256"] == digest, attestation
    provenance = load(report.with_suffix(".json.provenance.json"))
    assert provenance["report_sha256"] == digest, provenance["report_sha256"]
    return {row["module"]: row for row in load(report)["modules"]}, provenance["inputs"], attestation


before, prior_inputs, prior_attestation = read_report(prior)
after, inputs, attestation = read_report(out)
assert list(after) == list(before), (sorted(set(after) - set(before)), sorted(set(before) - set(after)))
assert [name for name in after if after[name] != before[name]] == [reg_module]
assert inputs.keys() == prior_inputs.keys()
assert all(inputs[key] == prior_inputs[key] for key in inputs if key != "files")
assert inputs["files"].keys() == prior_inputs["files"].keys()
assert [name for name in inputs["files"] if inputs["files"][name] != prior_inputs["files"][name]] == [reg_source]
assert inputs["files"][reg_source] == sha(Path(reg_source))
assert after[reg_module]["source_sha256"] == "sha256:" + inputs["files"][reg_source]
assert after[reg_module]["source_path"] == reg_source
assert attestation["input_sha256"] != prior_attestation["input_sha256"]

target = decl(after, module, theorem)
assert target["kind"] == "theorem" and target["include_in_statement"]
frozen = load(Path(f"Golden/Frozen/state/{module.replace('.', '/')}.lean.json"))
frozen_declaration = {"declaration_name_key": target["name_key"], "kind": target["kind"]}
assert frozen_declaration in frozen["declarations"]
previous = load(prior.with_name("finite-window-build-terminal") / "result.json")["conclusion"]
assert frozen["statement_id"] == previous["frozen"][module.replace(".", "/") + ".lean"]
assert target["statement_id"] == previous["statement_identity"]
axioms = {name: decl(after, owner, name)["axioms"] for owner, name in (
    (module, theorem), (reg_module, f"{reg_module}.evidence"), (reg_module, f"{reg_module}.audit")
)}
assert all(sorted(used) == ordinary for used in axioms.values()), axioms
assert not after[reg_module]["information_registration_errors"]
assert all(not row["name"].endswith(".actual_dependence") for row in after[reg_module]["declarations"])
binding, = [record for record in after[reg_module]["information_templates"]["records"]
            if record["key"]["theorem"] == theorem]
prior_binding, = [record for record in before[reg_module]["information_templates"]["records"]
                  if record["key"]["theorem"] == theorem]
assert binding["state"] == "declared_validated", binding
assert binding["bridge_kind"] == "source-equivalence", binding
assert binding["certificate"]["evidence_ref"] and binding["escape_from"], binding
assert binding["escape_continues"]["kind"] == "open", binding
for key in ("key", "unit_name", "realization_name", "escape_from", "escape_continues", "statement_identity"):
    assert binding[key] == prior_binding[key], (key, binding[key], prior_binding[key])
assert binding["certificate"]["actual_identity"] == prior_binding["certificate"]["actual_identity"]

work, = [json.loads(line.removeprefix("LEAN_INSPECTOR_SCOPED_WORK ")) for line in
         (out / "logs/report-scoped.log").read_text().splitlines()
         if line.startswith("LEAN_INSPECTOR_SCOPED_WORK ")]
assert work["compiled_modules"] == 0, work
print(json.dumps({"statement_identity": target["statement_id"], "axioms": axioms,
    "registration": binding, "modules": len(after), "roots": str(prior / "targets.txt"),
    "sha256": attestation["report_sha256"], "input_sha256": attestation["input_sha256"],
    "compiled_modules": work["compiled_modules"], "extracted_modules": work["extracted_modules"],
    "reused_modules": work["selected_modules"] - work["extracted_modules"],
    "only_changed_report_source": reg_source}, indent=2))
