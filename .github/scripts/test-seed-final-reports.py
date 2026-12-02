"""Exercise final lane seeding with the protected Release reader's archive fixtures."""

from contextlib import redirect_stderr, redirect_stdout
from importlib import import_module
import io
import json
import unittest
from unittest.mock import patch

seed = import_module("seed-final-reports")
fixtures = import_module("test-restore-report-progress")


class FinalReportSeedTest(unittest.TestCase):
    def setUp(self):
        self.release = fixtures.ReportProgressTests()
        self.addCleanup(self.release.doCleanups)
        self.release.setUp()
        self.enterContext(redirect_stdout(io.StringIO()))
        self.enterContext(redirect_stderr(io.StringIO()))
        release = self.release
        for name, row in release.targets.items():
            row["report_inputs"] = [name]
        self.enterContext(patch.object(seed, "checkout", return_value=release.source))
        self.inputs = self.enterContext(patch.object(seed.reader, "checkout_targets",
                                                     return_value=(release.modules, release.targets)))
        self.plan = dict(kind="report", schema=seed.reader.SCHEMA, source=release.source,
                         version=release.version, compiler_version=release.version.removesuffix("-report"),
                         mathlib=release.mathlib, mathlib_version="fixture", targets=release.targets,
                         lanes=[["first", "second"], ["other"]],
                         shards={"first": {"members": ["Demo.Root", "Demo.Dependency"]},
                                 "second": {"members": ["Demo.Changed"]},
                                 "other": {"members": ["Demo.Unrelated"]}})

    def run_lane(self):
        return seed.seed(self.release.root, self.plan, 0, seed.reader.Remote(self.release.root, kind="report"))

    def test_final_lane_restores_only_available_exact_members_from_pinned_source(self):
        release = self.release
        release.stage_group("good", ["Demo.Root", "Demo.Unrelated"], overflow=True)
        release.stage_group("changed", ["Demo.Changed"], changed=["Demo.Changed"])
        release.stage_group("unfinished", ["Demo.Dependency"], uploaded=False)
        release.upload_fixture(release.version, seed.reader.LAYOUT, json.dumps(release.layout).encode())
        self.assertEqual(self.run_lane(), {"Demo.Root"})
        self.inputs.assert_called_once_with(release.root, kind="report",
                                            requested=["Demo.Changed", "Demo.Dependency", "Demo.Root"])
        release.assert_present({"Demo.Root"})
        self.assertNotIn("git/matching-refs/tags/lean-modules-", release.requests)
        self.assertEqual({tag for tag, _, _ in release.downloads}, {release.version, release.version + "-part-2"})

    def test_source_without_progress_skips_checkout_scan(self):
        self.assertEqual(self.run_lane(), set())
        self.inputs.assert_not_called()
        self.assertEqual(self.release.requests, ["releases/tags/" + self.release.version])

    def test_plan_for_another_source_cannot_seed(self):
        self.plan["source"] = self.release.base
        with self.assertRaisesRegex(ValueError, "pinned source"):
            self.run_lane()
        self.assertFalse(self.release.requests)


if __name__ == "__main__":
    unittest.main()
