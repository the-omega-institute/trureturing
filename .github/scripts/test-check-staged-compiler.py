from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import Mock, call


script = Path(__file__).resolve().with_name("check-staged-compiler.py")
sys.path.insert(0, str(script.parents[2] / "tools/scripts/worktree"))
check_staged = runpy.run_path(str(script))["check_staged"]
from lean_module_cache import shard_fingerprint
from lean_module_remote import Remote


class StagedCompilerTests(unittest.TestCase):
    def setUp(self):
        source = "a" * 40
        self.version = "lean-modules-" + source
        targets = {"D5.Probe": dict(shard="D5", key="input", deps=[])}
        self.plan = dict(schema="lean-module-shards-v1", source=source, version=self.version,
                         kind="compiler", mathlib="mathlib", targets=targets,
                         compiler_dag=dict(coherent=True), lanes=[["D5"]])
        row = dict(members=list(targets), fingerprint=shard_fingerprint("mathlib", targets, targets, "compiler"),
                   version=self.version, asset="D5.tar.gz", bytes=123, sha256="b" * 64)
        self.index = dict(self.plan, shards={"D5": row}, compiler_imports_verified=1)
        self.remote = Mock()
        self.remote.staged_index.return_value = self.index
        self.remote.confirmed.return_value = self.index["shards"]

    def test_missing_index_leaves_the_original_lanes_intact(self):
        self.remote.staged_index.return_value = None
        self.assertFalse(check_staged(self.remote, self.plan))
        self.assertEqual(self.plan["lanes"], [["D5"]])
        self.assertEqual(self.remote.method_calls, [call.staged_index(self.version)])

    def test_matching_index_needs_no_shard_payload_or_mutation(self):
        self.assertTrue(check_staged(self.remote, self.plan))
        self.assertEqual(self.plan["lanes"], [["D5"]])
        self.assertEqual(self.remote.method_calls, [call.staged_index(self.version), call.confirmed(self.index["shards"])])

    def test_mismatched_index_fails_before_confirming_shards(self):
        self.remote.staged_index.return_value = dict(self.index, mathlib="other")
        with self.assertRaisesRegex(ValueError, "differs from publication plan"):
            check_staged(self.remote, self.plan)
        self.remote.confirmed.assert_not_called()

    def test_matching_index_with_missing_shard_keeps_the_original_lanes(self):
        self.remote.confirmed.side_effect = lambda rows: Remote.confirmed(self.remote, rows)
        for catalog in (None, (1, {})):
            with self.subTest(catalog=catalog):
                self.remote.catalog.return_value = catalog
                self.assertFalse(check_staged(self.remote, self.plan))
                self.assertEqual(self.plan["lanes"], [["D5"]])

    def test_existing_shard_with_conflicting_metadata_fails(self):
        self.remote.confirmed.side_effect = lambda rows: Remote.confirmed(self.remote, rows)
        self.remote.catalog.return_value = (1, {"D5.tar.gz": dict(state="uploaded", size=123, digest="sha256:" + "c" * 64)})
        with self.assertRaisesRegex(ValueError, "conflicts with the staged index"):
            check_staged(self.remote, self.plan)


if __name__ == "__main__":
    unittest.main()
