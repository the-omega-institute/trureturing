"""Exercise protected report cache backfill after compiler interruption."""

import os
from pathlib import Path
import unittest
from unittest.mock import MagicMock, patch

import report_cache_backfill as job


class BackfillTests(unittest.TestCase):
    def setUp(self):
        self.root = Path("/checkout")
        self.source = "a" * 40
        self.version = "lean-modules-" + self.source + "-report"
        self.enterContext(patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"))
        self.publisher = self.enterContext(patch.object(job.progress, "publisher"))
        self.enterContext(patch.object(job.progress, "checkout", return_value=self.source))
        self.remote = self.enterContext(patch.object(job.progress, "Remote")).return_value
        self.remote.version.return_value = self.version
        self.layouts = {}
        self.remote.publication_layout.side_effect = lambda _, name: self.layouts.get(name)
        self.selection = self.enterContext(patch.object(job.progress, "checkout_targets"))
        self.verify = self.enterContext(patch.object(job, "verified_reports"))

    def test_pending_without_layout_costs_no_target_inventory(self):
        self.assertEqual(job.backfill(self.root, self.source), 0)
        self.publisher.assert_called_once_with("report")
        self.selection.assert_not_called()
        self.verify.assert_not_called()

    def test_rejects_wrong_checkout_before_reading_release(self):
        with self.assertRaisesRegex(ValueError, "exact pinned checkout"):
            job.backfill(self.root, "b" * 40)
        self.remote.publication_layout.assert_not_called()

    def test_exports_only_verified_report_members_under_protected_source(self):
        self.layouts[job.progress.LAYOUT] = {"groups": {}}
        targets = {"Demo.A": {"report_inputs": ["Demo.A"]}, "Demo.B": {}}
        self.selection.return_value = ({"Demo.A": object()}, targets)
        self.verify.return_value = {"Demo.A"}
        shards = {"x": {"members": ["Demo.A"]}}
        selected = {"x": {"Demo.A"}}
        context = MagicMock()
        with (patch.object(job.progress, "publication_mathlib", return_value=("mathlib", "pin")),
              patch.object(job, "matching_groups", return_value=(shards, selected)) as match,
              patch.object(job.progress, "report_cache_batch", return_value=context) as export):
            self.assertEqual(job.backfill(self.root, self.source), 1)
        match.assert_called_once_with(self.layouts[job.progress.LAYOUT], self.source, "mathlib",
                                      {"Demo.A"}, targets)
        plan = dict(kind="report", version=self.version, mathlib="mathlib", shards=shards, source_only=True)
        export.assert_called_once_with(plan, targets)
        self.verify.assert_called_once_with(self.root, self.remote, plan, self.selection.return_value[0],
                                            selected, verified_shard=context.__enter__.return_value)

    def test_final_format_without_legacy_layout_backfills_via_verified_physical_archive(self):
        self.layouts[job.progress.OWNER_LAYOUT] = {"layout_kind": "compiler-owners"}
        targets = {"Demo.A": {"report_inputs": ["Demo.A"]}, "Demo.B": {}}
        self.selection.return_value = ({"Demo.A": object()}, targets)
        context = MagicMock()
        def restore(root, remote, version, owners, source, mathlib, modules, targets_, wanted, verified,
                    *, destination, verified_shard):
            self.assertEqual((root, remote, version, source), (self.root, self.remote, self.version, self.source))
            self.assertEqual(owners, self.layouts[job.progress.OWNER_LAYOUT])
            self.assertEqual((targets_, wanted), (targets, {"Demo.A"}))
            self.assertTrue(destination.is_dir())
            self.assertIs(verified_shard, context.__enter__.return_value)
            verified.update(wanted)
        with (patch.object(job.progress, "publication_mathlib", return_value=("mathlib", "pin")),
              patch.object(job, "restore_owner_reports", side_effect=restore),
              patch.object(job.progress, "report_cache_batch", return_value=context)):
            self.assertEqual(job.backfill(self.root, self.source), 1)
        self.verify.assert_not_called()


if __name__ == "__main__":
    unittest.main()
