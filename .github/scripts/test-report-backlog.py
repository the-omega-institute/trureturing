import hashlib
import io
import os
from pathlib import Path
import unittest
from unittest.mock import call, patch
import zipfile

import report_backlog as backlog


REPO = "example/project"
BASE, A, C, SIDE = (f"{value:040x}" for value in (19, 18, 17, 16))


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


class GitHub:
    def __init__(self):
        self.artifacts = {}
        self.blobs = {}

    def run(self, identifier, source):
        self.artifacts[identifier] = []
        archive = io.BytesIO()
        with zipfile.ZipFile(archive, "w") as stream:
            stream.writestr("source", source + "\n")
        data = archive.getvalue()
        self.blobs[identifier] = data
        self.artifacts[identifier].append(dict(id=identifier, name=f"generation-pin-{identifier}",
                                               digest=digest(data), expired=False))

    def api(self, path, *, pages=False):
        if path.startswith("actions/runs/"):
            run, _, rest = path.removeprefix("actions/runs/").partition("/")
            if rest == "artifacts?per_page=100" and pages:
                return [{"artifacts": self.artifacts[int(run)]}]
        raise AssertionError(path)

    def gh(self, *args):
        path = args[-1]
        if args[0] == "api" and path.startswith(f"repos/{REPO}/actions/artifacts/") and path.endswith("/zip"):
            return self.blobs[int(path.split("/")[-2])], {}
        raise AssertionError(args)


class ParentSourceTests(unittest.TestCase):
    def setUp(self):
        self.remote = GitHub()
        self.enterContext(patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}))
        self.enterContext(patch.object(backlog.pin, "api", self.remote.api))
        self.enterContext(patch.object(backlog.pin, "gh_read", self.remote.gh))

    def test_parent_source_ignores_expired_pins_and_rejects_live_duplicates(self):
        self.remote.run(11, A)
        pins = self.remote.artifacts[11]
        pins[0]["expired"] = True
        self.assertIsNone(backlog.recorded_parent_source(11))
        pins.append(dict(pins[0], expired=False))
        self.assertEqual(backlog.recorded_parent_source(11), A)
        pins.append(pins[-1].copy())
        with self.assertRaisesRegex(ValueError, "single unexpired artifact"):
            backlog.recorded_parent_source(11)

class HistoryTests(unittest.TestCase):
    def test_protected_history_excludes_side_parent_and_rejects_side_parent_marker(self):
        env = {"GITHUB_REPOSITORY": REPO, "GITHUB_SERVER_URL": "https://github.com"}
        for marker, depth in ((BASE, ["--depth=4"]), (SIDE, ["--depth=3"]), (None, [])):
            with (
                self.subTest(marker=marker),
                patch.dict(os.environ, env),
                patch.object(backlog.pin, "api") as api,
                patch.object(backlog.pin.subprocess, "run") as run,
                patch.object(backlog.pin.subprocess, "check_output") as history,
            ):
                api.return_value = {"merge_base_commit": {"sha": marker}, "ahead_by": 2 if marker == SIDE else 3}
                history.return_value = f"{C}\n{A}\n{BASE}\n"
                if marker == SIDE:
                    with self.assertRaisesRegex(ValueError, "first-parent history"):
                        backlog.first_parents(C, marker)
                else:
                    self.assertEqual(backlog.first_parents(C, marker), [C, A] if marker else [C, A, BASE])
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
