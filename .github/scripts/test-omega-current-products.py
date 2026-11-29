import importlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


products = importlib.import_module("omega-current-products")


class CurrentProductsTests(unittest.TestCase):
    def setUp(self):
        self.units = {
            "a": {"kind": "compile", "backend": "product", "module": "D5.A",
                  "source": "D5/A.lean", "facet": "olean"},
            "b": {"kind": "compile", "backend": "product", "module": "Reg.B",
                  "source": "Reg/B.lean"},
            "strict": {"kind": "compile", "backend": "strict", "module": "D5.A",
                       "source": "D5/A.lean"},
            "upstream": {"kind": "compile", "backend": "product", "module": "OmegaMath.A",
                         "source": ".lake/packages/omegamath/src/OmegaMath/A.lean"},
        }

    def test_eligible_build_paths_and_wave_zero(self):
        self.assertEqual(
            [(name, str(module.build)) for name, module in
             products.modules(self.units, list(self.units)).items()],
            [("D5.A", "."), ("Reg.B", "reg")],
        )
        batches = {
            "0-0": {"wave": 0, "keys": ["strict", "upstream"]},
            "0-1": {"wave": 0, "keys": ["a"]},
            "0-2": {"wave": 0, "keys": ["b"], "deferred": True},
            "1-0": {"wave": 1, "keys": ["b"]},
        }
        self.assertEqual(products.wave_zero(self.units, batches), {
            "wave0-independent": {"peers": {"include": [{"batch": "0-0"}]}, "tail": ""},
            "wave0-products": {"peers": {"include": [{"batch": "0-1"}]}, "tail": ""},
            "wave0-tail": {"peers": {"include": []}, "tail": "0-2"},
        })

    def test_reject_wrong_identity_or_other_assignment_before_install(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            descriptor = {"members": ["D5.A"], "sha256": "0" * 64, "bytes": 5,
                          "artifact_kind": "compiler"}
            expected = {"sha": "a" * 40, "batch": "0-1"}
            manifest = path / "manifest.json"
            assigned = products.modules(self.units, ["a"])
            with patch.object(products, "restore_shard") as restore:
                for identity, members in ((dict(expected, sha="b" * 40), ["D5.A"]),
                                          (expected, ["Reg.B"])):
                    manifest.write_text(json.dumps({
                        "identity": identity, "shard": dict(descriptor, members=members),
                    }))
                    with self.assertRaises(ValueError):
                        products.restore(path, assigned, expected)
                restore.assert_not_called()
                manifest.write_text(json.dumps({"identity": expected, "shard": descriptor}))
                products.restore(path, assigned, expected)
                self.assertEqual(restore.call_args.kwargs["lake_seeds"], ["D5.A"])

    def test_missing_artifact_falls_back_without_touching_build(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(products, "restore_shard") as restore:
            products.restore(Path(directory), {}, {})
            restore.assert_not_called()


if __name__ == "__main__":
    unittest.main()
