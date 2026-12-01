import hashlib
import json
import re
import subprocess
from pathlib import Path

out = Path(__file__).resolve().parent
baseline = "4c318be20b33101fd535da6f3d27bf633488450c"
parent = "5f1daff2fcc9e9cad7ce488fc7b3c06ac7f70348"
prefix = "D5.S3.Arith.Robin.PriceRecord."
owner = prefix + "FixedLayerAggregate"
target = prefix + "FixedPriceTangentCorrection"
theorem = target + ".fixed_price_tangent_correction_tendsto"
bound = owner + ".exp_sub_one_bounds"
mirror = "Reg." + target
allowed_axioms = {"Classical.choice", "Quot.sound", "propext"}


def git(*args):
    return subprocess.check_output(["git", *args])


def read(path):
    return json.loads(path.read_bytes())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(data):
    return "sha256:" + digest(data)


def blob(revision, path):
    return git("show", f"{revision}:{path}")


def by_module(report):
    rows = read(report)["modules"]
    indexed = {row["module"]: row for row in rows}
    assert len(indexed) == len(rows)
    return indexed


def by_basename(row, name):
    found, = [d for d in row["declarations"] if d["include_in_statement"]
              and d["name"].rsplit(".", 1)[-1] == name]
    return found


def binding_search(obj):
    if isinstance(obj, dict):
        if obj.get("key", {}).get("theorem") == theorem and "state" in obj:
            yield obj
        for value in obj.values():
            yield from binding_search(value)
    elif isinstance(obj, list):
        for value in obj:
            yield from binding_search(value)


def frozen_state(row):
    declarations = sorted(
        (d for d in row["declarations"] if d["include_in_statement"]),
        key=lambda d: (d["name_key"].encode("utf-16-be"), d["kind"], d["statement_id"]),
    )
    material = {
        "schema": "module-statement-v1",
        "module_path": row["source_path"],
        "declarations": [
            {"kind": d["kind"], "name_key": d["name_key"], "statement_id": d["statement_id"]}
            for d in declarations
        ],
    }
    encoded = (json.dumps(material, ensure_ascii=False, sort_keys=True) + "\n").encode()
    return {
        "statement_id": fingerprint(b"trureturing:statement:v1\0" + encoded),
        "declarations": [
            {"declaration_name_key": d["name_key"], "kind": d["kind"]} for d in declarations
        ],
    }


assert Path.cwd() == Path("/Users/macstudio/omega/trureturing-01a1d964")
assert git("rev-parse", "HEAD", "HEAD^", "--git-common-dir").decode().splitlines() == [
    baseline, parent, "/Users/macstudio/omega/trureturing/.git",
]
assert git("diff", "--cached", "--name-only", "-z") == b""
assert git("ls-files", "--others", "--exclude-standard", "-z") == b""
changes = git("diff", "--name-only", "-z", baseline, "--")
assert changes == (out / "final-changed.paths").read_bytes()
changed_paths = [Path(p.decode()) for p in changes.split(b"\0") if p]
assert len(changed_paths) == 5

report = out / "current.report.json"
provenance = read(out / "current.report.json.provenance.json")
current = by_module(report)
prior = by_module(out.parent / "tangent-correction-native-verification/freeze.report.json")
ledger = out / "ledger.report.json"
ledger_provenance = read(out / "ledger.report.json.provenance.json")
assert ledger_provenance["report_sha256"] == digest(ledger.read_bytes())
assert ledger_provenance["inputs"]["scope"]["roots"] == [owner]
ledger_rows = by_module(ledger)
assert ledger_rows[owner] == current[owner]
assert all(inputs_hash == provenance["inputs"]["files"][file]
           for file, inputs_hash in ledger_provenance["inputs"]["files"].items())

assert provenance["report_sha256"] == digest(report.read_bytes())
inputs = provenance["inputs"]["files"]
repair_report = out / "repair.report.json"
repair_provenance = read(out / "repair.report.json.provenance.json")
assert repair_provenance["report_sha256"] == digest(repair_report.read_bytes())
assert repair_provenance["inputs"]["scope"]["roots"] == read(out / "repair-plan.json")["targets"]
assert all(inputs[file] == value for file, value in repair_provenance["inputs"]["files"].items())
assert all(current[module] == row for module, row in by_module(repair_report).items())

for file, expected in inputs.items():
    assert digest(Path(file).read_bytes()) == expected, file
for row in current.values():
    path = row["source_path"]
    assert row["source_sha256"] == "sha256:" + inputs[path], path

actual_zero = "D5.S3.Weil.Mertens.IntegratedExplicit.ActualZeroLaplace"
actual_zero_path = current[actual_zero]["source_path"]
actual_zero_current = current[actual_zero]["source_sha256"]
assert actual_zero_current == fingerprint(blob(baseline, actual_zero_path))
stale_receipt = read(out.parent / "tangent-correction-review-architecture-terminal/result.json")
stale_hash = stale_receipt["conclusion"]["findings"][1]["report_sha256"]
assert actual_zero_current != "sha256:" + stale_hash

for key in (owner, target, mirror):
    path = Path(current[key]["source_path"])
    assert prior[key]["source_sha256"] == fingerprint(blob(baseline, path)), path

bound_path = Path(current[owner]["source_path"])
old_owner = blob(baseline, bound_path)
assert old_owner.count(b"private lemma exp_sub_one_bounds ") == 1
assert bound_path.read_bytes() == old_owner.replace(
    b"private lemma exp_sub_one_bounds ", b"lemma exp_sub_one_bounds ", 1)
old_bound = by_basename(prior[owner], "exp_sub_one_bounds")
new_bound = by_basename(current[owner], "exp_sub_one_bounds")
assert old_bound["name"].startswith("_private.") and new_bound["name"] == bound
assert old_bound["type_sha256"] == new_bound["type_sha256"]
assert old_bound["axioms"] == new_bound["axioms"]
for report_row, visible in ((prior[owner], old_bound), (current[owner], new_bound)):
    assert visible in report_row["declarations"]
assert [d for d in prior[owner]["declarations"] if d != old_bound] == [
    d for d in current[owner]["declarations"] if d != new_bound
]

target_path = Path(current[target]["source_path"])
target_bytes = target_path.read_bytes()
statement_pattern = rb"^theorem fixed_price_tangent_correction_tendsto\s*:.*? := by"
head_statement = re.search(statement_pattern, blob(baseline, target_path), re.S | re.M)[0]
assert re.search(statement_pattern, target_bytes, re.S | re.M)[0] == head_statement
old_theorem = by_basename(prior[target], theorem.rsplit(".", 1)[-1])
new_theorem = by_basename(current[target], theorem.rsplit(".", 1)[-1])
assert new_theorem == old_theorem
assert new_theorem["name"] == theorem and set(new_theorem["axioms"]) == allowed_axioms
assert target_bytes.count(b"(FixedLayerAggregate.exp_sub_one_bounds hI0 hIlt.le).2") == 1
assert b"abs_exp_sub_one_le" not in target_bytes

affected = (out / "targets.txt").read_text().splitlines()

importers = {}
for module in affected:
    query = subprocess.run(
        ["rg", "--files-with-matches", "--glob", "*.lean",
         r"^\s*(?:(?:public|private|meta)\s+)*import\s+" + re.escape(module) + r"(?:\s|$)",
         "D5", "Reg"],
        capture_output=True, text=True,
    )
    assert query.returncode in (0, 1), query.stderr
    found = sorted(path.removesuffix(".lean").replace("/", ".")
                   for path in query.stdout.splitlines())
    assert set(found) <= set(affected), (module, found)
    if found:
        importers[module] = found
report_targets = (out / "report-targets.txt").read_text().splitlines()
assert set(affected) <= set(report_targets) <= current.keys()
assert set(report_targets) == set(provenance["inputs"]["scope"]["roots"])
frozen = {}
for key in affected:
    row = current[key]
    assert not row["information_registration_errors"], key
    assert all(d["kind"] != "axiom" and set(d["axioms"]) <= allowed_axioms
               for d in row["declarations"]), key
    path = Path(row["source_path"])
    assert not re.search(rb"\b(?:sorry|admit)\b", path.read_bytes()), path
    pin = Path("Golden/Frozen/state") / (row["source_path"] + ".json")
    if key.startswith("D5."):
        actual = read(pin)
        assert actual == frozen_state(row), pin
        assert (pin.read_bytes() != blob(baseline, pin)) == (key == owner), pin
        frozen[key] = actual["statement_id"]

assert Path(current[mirror]["source_path"]).read_bytes() == blob(
    baseline, current[mirror]["source_path"])
binding, = list(binding_search(current[mirror]["information_templates"]))
old_binding, = list(binding_search(prior[mirror]["information_templates"]))
assert binding == old_binding
assert binding["state"] == "declared_validated" and binding["bridge_kind"] == "source-equivalence"
assert binding["certificate"]["evidence_ref"] and binding["certificate"]["source_binding"]
assert binding["escape_continues"]["kind"] == "open"

docs = [Path(p.decode()) for p in changes.split(b"\0") if p.startswith(b"Blueprint/")]
assert len(docs) == 2
for doc in docs:
    assert "For sufficiently large P, we have 1 < H. On prefixes with 1 < H," in doc.read_text()

stages = {
    path.stem: int(path.read_text()) for path in sorted((out / "logs").glob("*.exit"))
}
required = (
    "environment", "lean", "repair-plan", "pr-plan", "emit", "report-scope", "report-prepare",
    "report", "repair-report", "ledger-report", "ledger-align", "diff-check", "content-check", "check-current",
)
assert all(stages[name] == 0 for name in required)
deltas = {}
for scope in ("repair", "pr"):
    name = "check-delta-" + scope
    code = stages[name]
    assert code in (0, 3), (name, code)
    result = json.loads((out / "logs" / (name + ".log")).read_text().splitlines()[-1])
    assert all(item["AdmissionEffect"] in (0, 2) for item in result["diagnostics"]), result
    protected = [item for item in result["diagnostics"] if item["AdmissionEffect"] == 2]
    if code == 3:
        assert protected and all(
            item["RuleId"]["Value"] == "SL-022" and item["Path"] in {str(doc) for doc in docs}
            for item in protected
        ), protected
    else:
        assert not protected, protected
    deltas[scope] = {"exit": code, "protected_surface_diagnostics": protected, "blocks": []}

print(json.dumps({
    "baseline": baseline,
    "pr_base": parent,
    "theorem": new_theorem,
    "theorem_source_statement": head_statement.decode().removesuffix(" := by"),
    "visibility_migration": {"before": old_bound, "after": new_bound},
    "registration": binding,
    "checked_frozen_pins": frozen,
    "build_targets": affected,
    "direct_importers": importers,
    "report_targets": report_targets,
    "report_modules": len(current),
    "provenance_inputs_verified": len(inputs),
    "actual_zero_laplace": {"previous_sha256": "sha256:" + stale_hash,
                            "current_and_baseline_sha256": actual_zero_current},
    "stages": stages,
    "deltas": deltas,
    "changed_paths": [str(path) for path in changed_paths],
}, ensure_ascii=False, allow_nan=False, indent=2))
