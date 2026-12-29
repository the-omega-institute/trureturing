import hashlib
import io
import json
import os
from pathlib import Path
import unittest
from unittest.mock import call, patch
import zipfile

import report_backlog as backlog


REPO = "example/project"
BASE, A, B, C, SIDE = (f"{value:040x}" for value in (19, 18, 17, 16, 15))


def tag(source, *, report=False):
    return "lean-modules-" + source + ("-report" if report else "")


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


class GitHub:
    def __init__(self):
        self.marker = BASE
        self.refs = {}
        self.releases = {}
        self.assets = {}
        self.artifacts = {}
        self.blobs = {}
        self.protected = True

    def release(self, version, source):
        self.refs[version] = {"sha": source, "type": "commit", "url": "unused"}
        self.releases[version] = {"tag_name": version, "draft": False, "prerelease": False, "assets": []}

    def asset(self, version, name, value):
        data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        identifier = len(self.assets) + 1
        self.assets[identifier] = data
        row = {"name": name, "id": identifier, "state": "uploaded", "size": len(data), "digest": digest(data)}
        self.releases[version]["assets"].append(row)
        return row

    def report(self, source):
        version = tag(source, report=True)
        self.release(version, source)
        self.asset(version, "index.json", dict(schema="lean-module-shards-v1", kind="report",
                                               source=source, version=version, compiler_version=tag(source)))
        return version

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
        if path.startswith("git/matching-refs/tags/") and not pages:
            prefix = path.removeprefix("git/matching-refs/tags/")
            return [{"ref": f"refs/tags/{version}", "object": obj}
                    for version, obj in self.refs.items() if version.startswith(prefix)]
        if path.startswith("git/matching-refs/heads/"):
            name = path.rsplit("/", 1)[1]
            source = self.marker
            return [{"ref": f"refs/heads/{name}", "object": {"sha": source}}] if source else []
        if path == "branches/dev":
            return {"protected": self.protected, "commit": {"sha": C}}
        if path.startswith("releases/tags/"):
            version = path.removeprefix("releases/tags/")
            if version not in self.releases:
                raise RuntimeError("gh: Not Found (HTTP 404)")
            return self.releases[version]
        if path.startswith("actions/runs/"):
            run, _, rest = path.removeprefix("actions/runs/").partition("/")
            if rest == "artifacts?per_page=100" and pages:
                return [{"artifacts": self.artifacts[int(run)]}]
        raise AssertionError(path)

    def gh(self, *args):
        path = args[-1]
        if args[:3] == ("api", "-H", "Accept: application/octet-stream"):
            return self.assets[int(path.rsplit("/", 1)[1])], {}
        if args[0] == "api" and path.startswith(f"repos/{REPO}/actions/artifacts/") and path.endswith("/zip"):
            return self.blobs[int(path.split("/")[-2])], {}
        raise AssertionError(args)


class PublicationAndParentTests(unittest.TestCase):
    def setUp(self):
        self.remote = GitHub()
        self.enterContext(patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}))
        self.enterContext(patch.object(backlog.pin, "api", self.remote.api))
        self.enterContext(patch.object(backlog.pin, "gh_read", self.remote.gh))

    def test_report_receipt_without_marker_binds_the_exact_index(self):
        remote = self.remote
        remote.marker = None
        version = remote.report(A)
        staged = remote.report(C)
        row = remote.releases[version]["assets"][0]
        self.assertEqual(backlog.pin.publication_status("report", A), "staged")
        remote.asset(version, "published.json", dict(index_digest=row["digest"], version=version))
        self.assertEqual(backlog.pin.publication_status("report", A), "published")
        remote.asset(staged, "published.json", dict(index_digest=row["digest"], version=staged))
        with self.assertRaisesRegex(ValueError, "promotion differs"):
            backlog.pin.publication_status("report", C)

    def test_verified_report_and_staged_candidate_have_distinct_status(self):
        remote = self.remote
        remote.marker = None
        old = remote.report(A)
        new = remote.report(C)
        remote.releases[old]["assets"][0]["label"] = "verified-report-index"
        remote.releases[new]["assets"][0]["name"] = "candidate-index.json"
        remote.releases[old]["assets"].append(dict(name="published.json", id=159, state="starter", size=0))
        self.assertEqual(backlog.pin.publication_status("report", A), "published")
        self.assertEqual(backlog.pin.publication_status("report", C), "staged")

    def test_report_marker_rejects_a_conflicting_receipt(self):
        remote = self.remote
        remote.marker = A
        version = remote.report(A)
        self.assertEqual(backlog.pin.publication_status("report", A), "published")
        remote.asset(version, "published.json", dict(index_digest="sha256:" + "0" * 64, version=version))
        with self.assertRaisesRegex(ValueError, "promotion differs"):
            backlog.pin.publication_status("report", A)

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

    def test_rejects_mismatched_release_tag_and_mutated_metadata(self):
        version = self.remote.report(A)
        self.remote.marker = A
        self.remote.refs[version]["sha"] = SIDE
        with self.assertRaisesRegex(ValueError, "differs from its protected source"):
            backlog.pin.publication_status("report", A)
        self.remote.refs[version]["sha"] = A
        row = self.remote.releases[version]["assets"][0]
        self.remote.assets[row["id"]] += b"\n"
        with self.assertRaisesRegex(ValueError, "differs from its digest or size"):
            backlog.pin.publication_status("report", A)

    def test_rejects_unprotected_dev(self):
        self.remote.protected = False
        with self.assertRaisesRegex(ValueError, "dev must be protected"):
            backlog.pin.protected_tip("dev")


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
