import os
from pathlib import Path
import unittest
from unittest.mock import Mock, call, patch

import report_backlog as backlog


REPO = "example/project"
BASE, A, C, SIDE = (f"{value:040x}" for value in (19, 18, 17, 16))


class HistoryTests(unittest.TestCase):
    def test_protected_history_excludes_side_parent_and_rejects_side_parent_marker(self):
        env = {"GITHUB_REPOSITORY": REPO, "GITHUB_SERVER_URL": "https://github.com"}
        for marker, depth in ((BASE, ["--depth=4"]), (SIDE, ["--depth=3"]), (None, [])):
            api = Mock()
            with (
                self.subTest(marker=marker),
                patch.dict(os.environ, env),
                patch.object(backlog.pin.subprocess, "run") as run,
                patch.object(backlog.pin.subprocess, "check_output") as history,
            ):
                api.return_value = {"merge_base_commit": {"sha": marker}, "ahead_by": 2 if marker == SIDE else 3}
                history.return_value = f"{C}\n{A}\n{BASE}\n"
                if marker == SIDE:
                    with self.assertRaisesRegex(ValueError, "first-parent history"):
                        backlog.first_parents(C, marker, api=api)
                else:
                    self.assertEqual(backlog.first_parents(C, marker, api=api), [C, A] if marker else [C, A, BASE])
                if marker:
                    api.assert_called_once_with(f"compare/{marker}...{C}?per_page=1")
                else:
                    api.assert_not_called()
                directory = run.call_args_list[0].args[0][-1]
                self.assertEqual(run.call_args_list, [
                    call(["git", "init", "--bare", "--quiet", directory], check=True, timeout=30),
                    call(["git", "-C", directory, "fetch", "--quiet", "--no-tags", "--filter=tree:0",
                          *depth, f"https://github.com/{REPO}.git", C], check=True, timeout=300),
                ])
                history.assert_called_once_with(["git", "-C", directory, "rev-list", "--first-parent", C],
                                                text=True, timeout=60)
                self.assertFalse(Path(directory).exists())


if __name__ == "__main__":
    unittest.main()
