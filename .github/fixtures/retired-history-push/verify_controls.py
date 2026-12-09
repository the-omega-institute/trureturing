"""Check the push gate or the migration-era test against the actual checkout and log files."""
import hashlib
import json
from pathlib import Path
import re
import sys


def verify(row, read):
    refs = row["refs"]
    assert row["initial_clean"] and row["origin_dev"] == refs["base"]
    if row["case"] == "historical":
        assert row["revision"] == refs["historical"] and row["tree"] == refs["historical_tree"]
        expected = {
            "install": ["make", "install-tools"],
            "historical-toolchain": ["bash", "tools/scripts/workflow/install-lean-toolchain.sh", "lean-toolchain"],
            "historical-test": ["make", "test", "BASE=HEAD"],
        }
        pin = refs["historical_pin"]["sha256"]
        final = row["final"]
        assert final["tools"] and final["lock"] and final["stamp"]
        assert final["archives"][pin + ".tar.gz"] == pin
        assert row["installed_member"]["path"] == "tools/lean-inspector/build_inputs.py"
        assert re.fullmatch(r"[0-9a-f]{64}", row["installed_member"]["sha256"])
    else:
        assert row["case"] == "gate-push"
        assert row["revision"] == refs["retired"] and row["tree"] == refs["tree"]
        expected = {"plan": ["make", "gate-plan", "PURPOSE=push"], "gate": ["make", "gate", "PURPOSE=push"]}
        plan, = [json.loads(line.removeprefix(b"CI_LOCAL ")) for line in read("plan.log").splitlines()
                 if line.startswith(b"CI_LOCAL {")]
        assert (plan["purpose"], plan["candidate"], plan["base"]) == ("push", refs["tree"], refs["base"])
        assert any(hit is True for hit in plan["hits"].values())
    assert row["commands"].keys() == expected.keys()
    for name, argv in expected.items():
        result = row["commands"][name]
        assert result["argv"] == argv and result["exit"] == 0 and not result["timed_out"], (name, result)
        assert hashlib.sha256(read(name + ".log")).hexdigest() == result["log_sha256"]


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    verify(json.loads((folder / "results.json").read_bytes()), lambda name: (folder / name).read_bytes())
