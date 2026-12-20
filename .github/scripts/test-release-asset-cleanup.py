"""Recovery fixtures based on the hidden, nonempty compiler shard in issue #42885."""

from datetime import UTC, datetime, timedelta
from importlib import import_module
import unittest
from unittest.mock import patch

cleanup = import_module("release-asset-cleanup")
NOW = datetime(2026, 12, 11, 12, tzinfo=UTC)
OLD = (NOW - timedelta(hours=2)).isoformat()
BOT = {"login": "github-actions[bot]", "id": 41898282}
REPO = "example/project"
ROOT = f"repos/{REPO}/releases"


class Cleanup(unittest.TestCase):
    def setUp(self):
        self.asset = dict(id=861393411, name="compiler-shard-" + "a" * 64 + ".tar.gz", size=243488604,
                          state="starter", digest=None, uploader=BOT, created_at=OLD, updated_at=OLD)
        self.current = self.asset.copy()
        self.release = dict(id=123, tag_name="any-release", immutable=False, assets=[])
        self.other = [dict(name=str(n), state="uploaded") for n in range(100)]
        self.pages = [self.other, [self.asset]]
        self.deletes = []
        self.settle = self.enterContext(patch.object(cleanup.time, "sleep"))
        self.enterContext(patch.object(cleanup, "gh", side_effect=self.api))

    def api(self, path, *args, **kwargs):
        if path == ROOT + "/123/assets?per_page=100":
            self.assertEqual(args, ("--paginate", "--slurp"))
            return self.pages
        if path == ROOT + "/123":
            return self.release
        if path == ROOT + "/assets/861393411":
            if args == ("--method", "DELETE"):
                self.deletes.append(path)
                self.current = None
                return None
            return self.current
        self.fail(path)

    def scan(self, apply=True, active=False):
        return cleanup.reconcile(REPO, [123], NOW - cleanup.GRACE, lambda _: active, apply)

    def test_hidden_reservation_is_cleared_once_by_id(self):
        self.assertEqual(self.scan(apply=False), 1)
        self.assertEqual(self.deletes, [])
        self.assertEqual(self.scan(), 1)
        self.assertEqual(self.scan(), 0)
        self.assertEqual(self.deletes, [ROOT + "/assets/861393411"])

    def test_unknown_names_and_draft_releases_are_supported(self):
        self.asset.update(name="truth-release-publication.v1.json", size=0)
        self.current = self.asset.copy()
        self.release.update(draft=True, tag_name="arbitrary-tag")
        self.assertEqual(self.scan(), 1)

    def test_preserve_completed_fresh_unowned_or_ambiguous_rows(self):
        for field in ({"state": "uploaded"}, {"digest": "sha256:" + "b"*64},
                      {"updated_at": NOW.isoformat()}, {"uploader": {"login": "alice"}}, {"size": -1}):
            with self.subTest(field=field):
                self.pages = [[dict(self.asset, **field)]]
                self.assertEqual(self.scan(), 0)
        self.pages = [[self.asset, dict(self.asset, id=999)]]
        self.assertEqual(self.scan(), 0)
        self.assertEqual(self.deletes, [])

    def test_races_keep_the_new_or_changed_asset(self):
        for field in ({"id": 44}, {"state": "uploaded"}, {"name": "replacement"},
                      {"size": 10}, {"updated_at": (NOW - timedelta(minutes=90)).isoformat()}):
            with self.subTest(field=field):
                self.current = dict(self.asset, **field)
                self.assertEqual(self.scan(), 0)
        self.assertEqual(self.deletes, [])

    def test_disconnected_worker_finishes_during_grace(self):
        self.settle.side_effect = lambda _: self.current.update(state="uploaded", digest="sha256:" + "a"*64)
        self.assertEqual(self.scan(), 0)
        self.settle.assert_called_once_with(cleanup.FINALIZATION_SECONDS)
        self.assertEqual(self.deletes, [])

    def test_active_uploaders_and_immutable_releases_are_preserved(self):
        self.assertEqual(self.scan(active=True), 0)
        self.release["immutable"] = True
        self.assertEqual(self.scan(), 0)
        self.assertEqual(self.deletes, [])

    def test_all_active_jobs_are_considered_even_in_old_coordinators(self):
        runs = [{"id": 12, "run_attempt": 2, "run_started_at": OLD}]
        young = [{"id": 1, "status": "in_progress", "started_at": NOW.isoformat()}]
        old = [{"id": 2, "status": "in_progress", "started_at": OLD}]
        with patch.object(cleanup, "active_runs", return_value=runs), patch.object(cleanup, "gh") as api:
            api.return_value = [dict(total_count=2, jobs=young), dict(total_count=2, jobs=old)]
            active = cleanup.possible_uploader(REPO)
            self.assertTrue(active(datetime.fromisoformat(OLD)))
            self.assertTrue(active(datetime.fromisoformat(OLD)))
            api.assert_called_once_with(f"repos/{REPO}/actions/runs/12/attempts/2/jobs?per_page=100",
                                        "--paginate", "--slurp")
            api.return_value = [dict(total_count=1, jobs=young)]
            self.assertFalse(cleanup.possible_uploader(REPO)(datetime.fromisoformat(OLD)))
            api.return_value = [dict(total_count=2, jobs=young)]
            with self.assertRaisesRegex(RuntimeError, "Incomplete"):
                cleanup.possible_uploader(REPO)(datetime.fromisoformat(OLD))

    def test_active_inventory_is_read_again_after_an_incomplete_scan(self):
        active = {"id": 12, "run_attempt": 2, "run_started_at": OLD}
        incomplete = [dict(total_count=2, workflow_runs=[dict(active, id=13)])]
        complete = [dict(total_count=1, workflow_runs=[active])]
        with patch.object(cleanup, "gh", side_effect=[incomplete, complete]) as api:
            self.assertEqual(list(cleanup.active_runs(REPO)), [active])
        self.assertEqual(api.call_count, 2)
        self.settle.assert_called_once_with(1)

    def test_incomplete_active_inventory_prevents_asset_deletion(self):
        incomplete = [dict(total_count=1, workflow_runs=[])]

        def api(path, *arguments, **options):
            if path == f"repos/{REPO}/actions/runs?status=in_progress&per_page=100":
                return incomplete
            return self.api(path, *arguments, **options)

        with patch.object(cleanup, "gh", side_effect=api) as github:
            with self.assertRaisesRegex(RuntimeError, "Incomplete inventory of active Actions runs"):
                cleanup.reconcile(REPO, [123], NOW - cleanup.GRACE, cleanup.possible_uploader(REPO), True)
        self.assertEqual(github.call_count, 4)
        self.assertEqual(self.deletes, [])

    def test_recent_and_historical_releases_are_revisited(self):
        today = {"databaseId": 3, "updatedAt": OLD}
        previous = {"databaseId": 36, "updatedAt": (NOW - timedelta(days=3)).isoformat()}
        pages = [{"data": {"repository": {"releases": {"nodes": [row]}}}} for row in (today, previous)]
        with patch.object(cleanup, "gh", return_value=pages):
            self.assertEqual(list(cleanup.release_ids(REPO, NOW)), [3, 36])
            self.assertEqual(list(cleanup.release_ids(REPO, NOW + timedelta(hours=1))), [3])


if __name__ == "__main__":
    unittest.main()
