from hashlib import sha256
from zipfile import ZipFile
from pathlib import Path
import json

root = Path(__file__).resolve().parent
result = {}
for name in ("Reg.D5.S3.Weil.Mertens.WeightedTailWindowMass",
             "Reg.D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass"):
    artifact = Path(f".lake/build/lean-inspector/modules/{name}.zip")
    with ZipFile(artifact) as z:
        module = json.loads(z.read("raw-lean-report.json"))["modules"][0]
    source_hash = sha256(Path(module["source_path"]).read_bytes()).hexdigest()
    assert source_hash == module["source_sha256"].removeprefix("sha256:")
    errors = module["information_registration_errors"]
    records = module["information_templates"]["records"]
    assert not errors and len(records) == 2
    for record in records:
        print(record["key"]["theorem"], record["state"])
        assert record["state"] == "declared_validated", record["diagnostic"]
    result[name] = {"source_sha256": source_hash,
                    "module_artifact_sha256": sha256(artifact.read_bytes()).hexdigest(),
                    "binding_records": records}
(root / "registration-receipts.json").write_text(json.dumps(result, indent=2) + "\n")
