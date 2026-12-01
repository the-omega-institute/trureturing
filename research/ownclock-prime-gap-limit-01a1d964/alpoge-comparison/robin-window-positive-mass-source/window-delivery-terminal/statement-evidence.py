from hashlib import sha256
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
source = root.parent / "native-window-terminal" / "source"
report = json.loads((root / "deposit.report.json").read_text())
log = (root / "logs" / "exact-final.log").read_text()
axioms = {}
for decl, closure in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", log):
    axioms[decl] = [name.strip() for name in closure.split(",")]
assert len(axioms) == 11
assert all(set(closure) == {"propext", "Classical.choice", "Quot.sound"} for closure in axioms.values())
targets = {"D5.S3.Weil.Mertens.WeightedTailWindowMass",
           "D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass"}
result = {}
for module in report["modules"]:
    name = module["module"]
    if name not in targets:
        continue
    path = Path(module["source_path"])
    content = path.read_bytes()
    assert content == (source / path).read_bytes()
    source_hash = sha256(content).hexdigest()
    assert source_hash == module["source_sha256"].removeprefix("sha256:")
    frozen = json.loads(Path(f"Golden/Frozen/state/{path}.json").read_text())
    result[name] = {
        "source_sha256": source_hash,
        "frozen": frozen,
        "theorems": {d["name"]: {
            "statement_id": d["statement_id"],
            "axioms": axioms[d["name"]],
        } for d in module["declarations"] if d["name"] in axioms},
    }
assert set(result) == targets
(root / "exact-theorem-audit.json").write_text(json.dumps({
    "theorem_check": str(root / "WindowExact.lean"),
    "lean_log": str(root / "logs" / "exact-final.log"),
    "standard_axiom_closures": axioms,
    "native_snapshot_matches": True,
    "modules": result,
}, indent=2) + "\n")
