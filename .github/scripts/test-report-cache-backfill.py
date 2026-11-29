"""Exercise protected report cache backfill after compiler interruption."""

from importlib import import_module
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
        self.migrate = self.enterContext(patch.object(job, "migrate_legacy_reports"))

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
                                            selected, self.root / job.progress.PROJECT_BUILD,
                                            verified_shard=context.__enter__.return_value)
        self.migrate.assert_called_once_with(self.root, self.remote, self.source, self.layouts[job.progress.LAYOUT],
                                            self.selection.return_value[0], targets, {"Demo.A"})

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


class MigrationTests(unittest.TestCase):
    def setUp(self):
        fixture = import_module("test-report-progress").ProgressTest()
        self.addCleanup(fixture.doCleanups)
        fixture.setUp()
        self.f = fixture
        self.plan = fixture.compiler
        self.layout = job.progress.make_layout(self.plan, fixture.targets, 1)
        self.plan["compiler_dag"] = {"coherent": True}
        self.layout.update(compiler_plan_digest=job.progress.digest(self.plan), compiler_parent={"run": 123, "attempt": 2})
        compiler = self.enterContext(patch.object(job.progress, "Remote")).return_value
        self.compiler = compiler
        compiler.confirmed.side_effect = dict
        compiler.version.return_value = self.plan["version"]
        compiler.publication_layout.return_value = self.plan
        compiler.api.return_value = {"id": 123, "run_attempt": 2}
        self.enterContext(patch.object(job, "check_tag"))
        self.enterContext(patch.object(job.report_backlog, "compiler_origin", return_value=True))
        self.pin = self.enterContext(patch.object(job.report_backlog, "recorded_parent_source", return_value=fixture.source))
        def current(plan, remote, *, physical_rows):
            self.assertIs(remote, compiler)
            physical_rows.update({g: dict(row, sha256=job.progress.digest(g), version=self.plan["version"])
                                  for g, row in self.plan["shards"].items()})
            return {n: row for row in physical_rows.values() for n in row["members"]}
        self.observe = self.enterContext(patch.object(job.progress, "current_compilers", side_effect=current))
        self.extract = self.enterContext(patch.object(job.progress, "materialize", side_effect=AssertionError))
        self.enterContext(patch("lean_module_shards.verify_backend_hashes"))

    def migrate(self, names):
        f = self.f
        job.migrate_legacy_reports(f.root, f.remote, f.source, self.layout, f.modules, f.targets, set(names))

    def test_complete_groups_are_verified_reused_and_partial_groups_are_never_extracted(self):
        f = self.f
        for path in import_module("lean_module_shards").report_paths("D5.A"):
            file = f.root / job.progress.PROJECT_BUILD / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(b"verified old report")
        self.migrate(["D5.A"])
        uploads = f.service.uploads
        version = f.remote.version(f.source)
        group = "v1.2.3-D5.A.tar.gz-report"
        self.assertEqual({asset for tag, asset in f.service.files if tag == version}, {job.progress.OWNER_LAYOUT, group})
        self.assertEqual(uploads, 2)
        self.migrate(["D5.A"])
        self.assertEqual(f.service.uploads, uploads)
        self.extract.assert_not_called()

    def test_inherited_compiler_owner_supplies_its_confirmed_physical_identity(self):
        group = "D5.A"
        inherited = dict(self.plan["shards"][group], sha256="d" * 64, bytes=123, version="old-compiler")
        self.plan["inherited"] = {group: inherited}
        self.layout["compiler_plan_digest"] = job.progress.digest(self.plan)
        self.observe.side_effect = None
        self.observe.return_value = {}
        for path in import_module("lean_module_shards").report_paths(group):
            file = self.f.root / job.progress.PROJECT_BUILD / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(b"exact legacy report")
        self.migrate([group])
        self.compiler.confirmed.assert_called_once_with({group: inherited})
        self.assertIn((self.f.remote.version(self.f.source), "v1.2.3-D5.A.tar.gz-report"), self.f.service.files)

    def test_wrong_attempt_source_and_mismatched_plan_do_not_write(self):
        self.pin.return_value = "b" * 40
        with self.assertRaisesRegex(ValueError, "recorded protected"):
            self.migrate(["D5.A"])
        self.pin.return_value = self.f.source
        self.layout["compiler_plan_digest"] = "0" * 64
        self.migrate(["D5.A"])
        self.observe.assert_not_called()
        self.assertEqual(self.f.service.uploads, 0)


if __name__ == "__main__":
    unittest.main()
