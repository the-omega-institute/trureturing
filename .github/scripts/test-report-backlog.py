import json
import os
import subprocess
import unittest
from unittest.mock import Mock, patch

import report_backlog as backlog


READER = "/protected/compiler"
BASE, A, TIP = (f"{value:040x}" for value in (19, 18, 17))


class HistoryTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.dict(os.environ, TRURETURING_REPORT_COMPILER=READER))
        self.clock = self.enterContext(patch.object(backlog.time, "monotonic", return_value=10))
        self.run = self.enterContext(patch.object(backlog.subprocess, "run"))
        self.api = Mock()

    def read(self, marker=BASE):
        return backlog.first_parents(TIP, marker, api=self.api, deadline=12)

    def test_compare_is_forwarded_once_before_spending_the_remaining_budget(self):
        row = dict(ahead_by=3, merge_base_commit={"sha": BASE}, extra=[None, True, "α"])

        def compare(path):
            self.run.assert_not_called()
            self.clock.return_value = 11.234375
            return row

        self.api.side_effect = compare
        self.run.return_value = subprocess.CompletedProcess([], 0, json.dumps([TIP, A]), "")
        self.assertEqual(self.read(), [TIP, A])
        self.api.assert_called_once_with(f"compare/{BASE}...{TIP}?per_page=1")
        self.run.assert_called_once_with([READER, "report-history", TIP, "765", BASE],
                                         input=json.dumps(row), text=True, capture_output=True)

    def test_missing_and_equal_markers_send_null_without_compare(self):
        for marker, suffix, history in ((None, [], [TIP, A, BASE]), (TIP, [TIP], [])):
            with self.subTest(marker=marker):
                self.run.reset_mock()
                self.run.return_value = subprocess.CompletedProcess([], 0, json.dumps(history), "")
                self.assertEqual(self.read(marker), history)
                self.api.assert_not_called()
                self.run.assert_called_once_with([READER, "report-history", TIP, "2000", *suffix],
                                                 input="null", text=True, capture_output=True)

    def test_missing_or_relative_reader_never_uses_a_path_lookup(self):
        del os.environ["TRURETURING_REPORT_COMPILER"]
        for path in (None, "compiler"):
            if path:
                os.environ["TRURETURING_REPORT_COMPILER"] = path
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "TRURETURING_REPORT_COMPILER"):
                self.read()
        self.api.assert_not_called()
        self.run.assert_not_called()

    def test_compare_failure_or_exhaustion_does_not_launch_a_reader(self):
        self.api.side_effect = TimeoutError("compare failed")
        with self.assertRaisesRegex(TimeoutError, "compare failed"):
            self.read()
        self.api.side_effect = None
        self.api.return_value = {}
        self.clock.side_effect = [10, 11.9995, 12]
        with self.assertRaises(TimeoutError):
            self.read()
        with self.assertRaises(TimeoutError):
            self.read()
        self.assertEqual(self.api.call_count, 2)
        self.run.assert_not_called()

    def test_late_success_is_discarded_after_the_reader_exits(self):
        self.clock.side_effect = [10, 12]
        self.run.return_value = subprocess.CompletedProcess([], 0, json.dumps([TIP]), "")
        with self.assertRaisesRegex(TimeoutError, "deadline"):
            self.read(None)
        self.run.assert_called_once()
        self.assertNotIn("timeout", self.run.call_args.kwargs)

    def test_refusal_discards_stdout_and_preserves_the_native_diagnostic(self):
        row = dict(ahead_by=False, merge_base_commit={"sha": A})
        self.api.return_value = row
        self.run.return_value = subprocess.CompletedProcess([], 1, json.dumps([TIP]), "invalid comparison depth")
        with self.assertRaisesRegex(ValueError, "report-history.*invalid comparison depth"):
            self.read()
        self.run.assert_called_once()
        self.assertEqual(json.loads(self.run.call_args.kwargs["input"]), row)

    def test_unreadable_or_malformed_result_cannot_supply_history(self):
        for output in ("[", "null", "{}", json.dumps(TIP), json.dumps([TIP, 3])):
            self.run.return_value = subprocess.CompletedProcess([], 0, output, "")
            with self.subTest(output=output), self.assertRaises(ValueError):
                self.read(None)


if __name__ == "__main__":
    unittest.main()
