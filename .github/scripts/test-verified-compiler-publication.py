import hashlib
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import Mock, patch


script = Path(__file__).resolve().with_name("verified-compiler-publication.py")
sys.path.insert(0, str(script.parents[2] / "tools/scripts/worktree"))
publication = runpy.run_path(str(script))
from lean_module_remote import json_body


SOURCE, NEXT = "a" * 40, "b" * 40
VERSION = "lean-modules-" + SOURCE


class CompilerPublicationTests(unittest.TestCase):
    def setUp(self):
        self.remote = Mock(root=Path("/compiler-workspace"))
        self.index = dict(schema="lean-module-shards-v1", source=SOURCE, version=VERSION,
                          kind="compiler", shards={"D5": {}})
        self.digest = hashlib.sha256(json_body(self.index)).hexdigest()
        self.remote.catalog.return_value = 1, {"index.json": {"digest": "sha256:" + self.digest}}
        self.remote.staged_index.return_value = self.index
        self.remote.api.return_value = {"ref": f"refs/tags/{VERSION}", "object": {"type": "commit", "sha": SOURCE}}
        self.remote.confirmed.return_value = self.index["shards"]
        self.remote.current.return_value = NEXT
        self.remote.published.return_value = self.index
        self.enterContext(patch("lean_module_remote.publisher"))
        self.enterContext(patch("report_backlog.pin.protected_tip", return_value=NEXT))
        self.first_parents = self.enterContext(patch("report_backlog.first_parents"))

    def promote(self, workflow_source=NEXT, digest=None):
        return publication["promote"](self.remote, VERSION, self.digest if digest is None else digest, workflow_source)

    def test_restore_binds_the_index_used_to_load_compiler_artifacts(self):
        with patch("lean_module_cache.restore_published", return_value={"requested": 1, "restored": 1}) as restore:
            self.assertEqual(publication["restore"](self.remote, VERSION, ["D5.Probe"], staged=True), self.digest)
        args, keywords = restore.call_args
        self.assertIs(args[1], self.index)
        self.assertEqual(keywords, {"exact": True})

    def test_incomplete_restore_has_no_verified_digest(self):
        with patch("lean_module_cache.restore_published", return_value={"requested": 1, "restored": 0}):
            with self.assertRaisesRegex(ValueError, "restore is incomplete"):
                publication["restore"](self.remote, VERSION, ["D5.Probe"], staged=True)

    def test_historical_receipt_replays_while_the_rolling_marker_advances(self):
        for current in (NEXT, "c" * 40):
            self.remote.current.return_value = current
            self.assertEqual(self.promote(), "published-exact")
        self.assertEqual(self.remote.record_promotion.call_count, 2)
        self.remote.present.assert_called_with(self.index)
        self.remote.clear_indexed_labels.assert_called_with(self.index, local_only=True)
        self.remote.promote.assert_not_called()
        self.first_parents.assert_called_with(NEXT, SOURCE)

    def test_blocks_a_changed_index_or_foreign_tag_before_writes(self):
        with self.assertRaisesRegex(ValueError, "differs from the exact verifier"):
            self.promote(digest="c" * 64)
        self.remote.api.return_value["object"]["sha"] = NEXT
        with self.assertRaisesRegex(ValueError, "tag differs from the verified source"):
            self.promote()
        self.remote.record_promotion.assert_not_called()
        self.remote.promote.assert_not_called()

    def test_historical_partial_failure_after_receipt_write_can_be_retried(self):
        self.remote.published.side_effect = [OSError("reader interrupted"), self.index]
        with self.assertRaisesRegex(OSError, "reader interrupted"):
            self.promote()
        self.remote.record_promotion.assert_called_once_with(self.index)
        self.assertEqual(self.promote(), "published-exact")
        self.assertEqual(self.remote.published.call_count, 2)

    def test_missing_shard_cannot_commit_a_receipt(self):
        self.remote.confirmed.return_value = {}
        with self.assertRaisesRegex(ValueError, "unavailable shard"):
            self.promote()
        self.remote.record_promotion.assert_not_called()

    def test_same_source_requires_an_independent_marker_readback(self):
        self.remote.current.side_effect = [NEXT, SOURCE]
        with self.assertRaisesRegex(ValueError, "marker differs"):
            self.promote(workflow_source=SOURCE)
        self.assertEqual(self.promote(workflow_source=SOURCE), "published")
        self.assertEqual(self.remote.promote.call_count, 2)
        self.remote.record_promotion.assert_not_called()


if __name__ == "__main__":
    unittest.main()
