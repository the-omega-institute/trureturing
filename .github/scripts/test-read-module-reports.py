"""Incremental Truth Release reader fixtures."""

import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("reader", Path(__file__).with_name("read-module-reports.py"))
reader = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reader)


def archive(path, files):
    with tarfile.open(path, "w:gz") as tar:
        for name, data in files.items():
            entry = tarfile.TarInfo("./" + name if name in reader.BUNDLE_FILES else name)
            entry.size = len(data)
            tar.addfile(entry, io.BytesIO(data))


def module(name, key, owner):
    return {"key": hashlib.sha256(key.encode()).hexdigest(), "report_inputs": [name],
            "compiler_input": "compiler-" + name, "shard": owner}


class ReportReaderTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.schema = "fixture-raw-report-current"
        self.canonical = lambda value: (json.dumps(value, sort_keys=True) + "\n").encode()
        self.enterContext(patch.dict(os.environ, TRUTH_RELEASE_INSPECTOR=str(self.root)))
        (self.root / "materials.py").write_text(
            f"import json\nREPORT_SCHEMA = {self.schema!r}\n"
            "def canonical_json(value): return (json.dumps(value, sort_keys=True) + '\\n').encode()\n")
        self.inventory = self.root / "modules.json"
        self.source = "b" * 40
        self.current = "lean-modules-" + self.source + "-report"
        self.old = "lean-modules-" + "a" * 40 + "-report"
        self.tag = "truth-release-" + "f" * 64
        self.release = {"tagName": self.tag, "source_commit": "a" * 40}
        self.base = self.root / "truth-base"
        self.destination = self.root / "reports"
        for tag in (self.current, self.old, self.tag):
            (self.root / tag).mkdir()
        self.index = self.make_index({"mixed": (self.current, ["Same", "Changed"]),
                                      "added": (self.old, ["Moved", "Added"])})
        old = self.make_index({"old": (self.old, ["Same", "Changed", "Removed", "Moved"])})
        old["targets"]["Changed"] = module("Changed", "different-utility-closure", "old")
        self.write_index(self.current, self.index)
        self.write_index(self.old, old)
        coordinate = json.dumps({"schema": "truth-release-publication.v1", "release_digest": "sha256:" + "f" * 64,
                                 "source_commit": "a" * 40}).encode()
        (self.root / self.tag / reader.PUBLICATION).write_bytes(coordinate)
        files = dict.fromkeys(reader.BUNDLE_FILES, b"bundle-data")
        self.files = files
        files["raw-lean-report.json"] = self.canonical({"modules": [], "schema": self.schema})
        files[reader.PUBLICATION] = coordinate
        self.publish(files)

    def publish(self, files):
        archive(self.root / self.tag / (self.tag + ".tar.gz"), files)
        self.release["releaseAssets"] = {"nodes": [
            dict(name=p.name, size=p.stat().st_size, digest="sha256:" + hashlib.sha256(p.read_bytes()).hexdigest())
            for p in (self.root / self.tag).iterdir()]}

    def make_index(self, groups):
        targets, shards = {}, {}
        for owner, (tag, names) in groups.items():
            asset = owner + ".tar.gz-report"
            path = self.root / tag / asset
            archive(path, {"lean-inspector/modules/" + n + ".zip": n.encode() for n in names})
            targets.update({n: module(n, n, owner) for n in names})
            shards[owner] = {"version": tag, "key": asset, "asset": asset, "artifact_kind": "report",
                             "sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "bytes": path.stat().st_size,
                             "members": names}
        return {"schema": "lean-module-shards-v1", "kind": "report", "mathlib": "mathlib",
                "targets": targets, "shards": shards}

    def write_index(self, tag, index):
        (self.root / tag / "index.json").write_text(json.dumps({
            "version": tag, "compiler_version": tag.removesuffix("-report"),
            "source": reader.REPORT_TAG.fullmatch(tag)[1], **index,
        }))

    def read(self, release):
        digest = "sha256:" + hashlib.sha256((self.root / self.current / "index.json").read_bytes()).hexdigest()
        with patch.object(reader, "download", wraps=reader.download) as requests:
            reader.read_reports(self.root.as_uri(), self.current, self.destination,
                                base_directory=self.base, previous=release,
                                inventory=self.inventory, index_digest=digest)
        return [(c.args[1], c.args[2]) for c in requests.call_args_list]

    def test_mixed_shards_and_removed_reports(self):
        calls = self.read(self.release)
        self.assertEqual(json.loads((self.base / "reuse.json").read_text()), ["Moved", "Same"])
        self.assertEqual({p.name for p in self.base.iterdir()},
                         {reader.PUBLICATION, "raw-lean-report.json", "blueprint-index.v1.json", "reuse.json"})
        self.assertEqual({p.name for p in self.destination.iterdir()}, {"Changed.zip", "Added.zip"})
        self.assertEqual([asset for tag, asset in calls if asset.endswith("-report") and tag != self.tag],
                         ["mixed.tar.gz-report", "added.tar.gz-report"])

        self.assertEqual(json.loads(self.inventory.read_bytes()),
                         {n: n + ".lean" for n in ("Added", "Changed", "Moved", "Same")})

    def test_inventory_requires_bound_digest_and_complete_download(self):
        for digest in (None, "sha256:" + "0" * 64):
            with self.assertRaisesRegex(ValueError, "generation pin"):
                reader.read_reports(self.root.as_uri(), self.current, self.destination,
                                    base_directory=self.base, previous=None, inventory=self.inventory, index_digest=digest)
            self.assertFalse(self.inventory.exists())
            self.assertFalse(self.destination.exists())
        self.index["shards"]["mixed"]["sha256"] = "0" * 64
        self.write_index(self.current, self.index)
        with self.assertRaisesRegex(ValueError, "differs from the index"):
            self.read(None)
        self.assertFalse(self.inventory.exists())

    def test_inventory_rejects_ambiguous_and_empty_names(self):
        self.assertEqual(reader.module_inventory(dict(targets={"D5.A": {}})), {"D5.A": "D5/A.lean"})
        for name in ("", "..", "A..B", "D5/A", "x\\y", "A\0B", ".A", "A."):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "module name"):
                reader.module_inventory(dict(targets={name: {}}))
        with self.assertRaisesRegex(ValueError, "empty"):
            reader.module_inventory(dict(targets={}))

    def test_all_keys_reused_in_new_source(self):
        self.write_index(self.old, self.index)
        calls = self.read(self.release)
        self.assertEqual(json.loads((self.base / "reuse.json").read_text()), ["Added", "Changed", "Moved", "Same"])
        self.assertFalse(list(self.destination.iterdir()))
        self.assertFalse(any(asset.endswith("-report") and tag != self.tag for tag, asset in calls))

    def test_previous_report_requires_the_selected_codec(self):
        with patch.dict(os.environ, TRUTH_RELEASE_INSPECTOR=""):
            with self.assertRaisesRegex(ValueError, "absolute Inspector"):
                self.read(self.release)
        self.assertFalse(self.inventory.exists())
        self.assertFalse(self.base.exists())
        self.read(self.release)
        self.assertTrue(self.inventory.exists())

    def test_rejects_compiler_and_unrelated_report_indexes(self):
        alternatives = [{"kind": "compiler"}, {"version": self.old}, {"compiler_version": self.old.removesuffix("-report")}]
        for change in alternatives:
            with self.subTest(change=change):
                self.write_index(self.current, {**self.index, **change})
                with self.assertRaisesRegex(ValueError, "invalid published report index"):
                    self.read(None)

    def test_rejects_compiler_shard_in_report_index(self):
        self.index["shards"]["mixed"]["version"] = self.current.removesuffix("-report")
        self.write_index(self.current, self.index)
        with self.assertRaisesRegex(ValueError, "invalid report shard coordinate"):
            self.read(None)

    def test_missing_zip_in_verified_shard_is_an_error(self):
        row = self.index["shards"]["mixed"]
        path = self.root / self.current / row["asset"]
        archive(path, {"lean-inspector/modules/Same.zip": b"report"})
        row.update(bytes=path.stat().st_size, sha256=hashlib.sha256(path.read_bytes()).hexdigest())
        self.write_index(self.current, self.index)
        with self.assertRaisesRegex(ValueError, "missing lean-inspector/modules/Changed.zip"):
            self.read(None)

    def test_corrupt_report_asset_is_an_error(self):
        row = self.index["shards"]["mixed"]
        row["sha256"] = "0" * 64
        self.write_index(self.current, self.index)
        with self.assertRaisesRegex(ValueError, "differs from the index"):
            self.read(None)

    def test_first_publication(self):
        calls = self.read(None)
        self.assertFalse(self.base.exists())
        self.assertEqual(len(list(self.destination.glob("*.zip"))), 4)
        self.assertEqual([name for _, name in calls], ["index.json", "mixed.tar.gz-report", "added.tar.gz-report"])

    def test_incompatible_mathlib_uses_current_reports(self):
        self.write_index(self.old, {**self.index, "mathlib": "before-toolchain-update"})
        calls = self.read(self.release)
        self.assertEqual(len(list(self.destination.glob("*.zip"))), 4)
        self.assertFalse(self.base.exists())
        self.assertNotIn((self.tag, self.tag + ".tar.gz"), calls)

    def test_older_raw_format_uses_current_zips_even_with_equal_keys(self):
        self.write_index(self.old, self.index)
        self.files["raw-lean-report.json"] = self.canonical({"modules": [], "schema": "previous-format"})
        self.publish(self.files)
        self.read(self.release)
        self.assertFalse(self.base.exists())
        self.assertEqual({p.name for p in self.destination.iterdir()}, {"Added.zip", "Same.zip", "Changed.zip", "Moved.zip"})

    def test_recognizes_only_the_canonical_envelope_without_reading_the_body(self):
        class Observed(io.BytesIO):
            def read(stream, size=-1):
                self.assertLess(size, 100)
                self.assertGreater(size, 0)
                return super().read(size)
        empty = self.canonical({"modules": [], "schema": self.schema})
        fixture = self.root / "raw-lean-report.json"
        with patch.object(Path, "open", return_value=Observed(empty.replace(b"[]", b"[" + b" " * 50000 + b"]"))):
            self.assertTrue(reader.compatible_report(fixture))
        for incompatible in (empty.rstrip(), b" " + empty, b'{"modules": ['):
            with self.subTest(incompatible=incompatible):
                fixture.write_bytes(incompatible)
                self.assertFalse(reader.compatible_report(fixture))

    def test_missing_required_bundle_member_uses_current_zip_files(self):
        del self.files["truth-graph.v1.json"]
        self.publish(self.files)
        self.read(self.release)
        self.assertFalse(self.base.exists())
        self.assertEqual(len(list(self.destination.glob("*.zip"))), 4)

    def test_duplicate_unstaged_member_rejected_before_reuse(self):
        self.files["./truth-export.v1.json"] = b"duplicate"
        self.publish(self.files)
        with self.assertRaisesRegex(ValueError, "invalid Truth Release bundle member"):
            self.read(self.release)
        self.assertFalse(self.base.exists())

    def test_all_inputs_changed_still_provides_compatible_base_files(self):
        changed = {name: module(name, "changed-" + name, row["shard"]) for name, row in self.index["targets"].items()}
        self.write_index(self.old, {**self.index, "targets": changed})
        self.read(self.release)
        self.assertEqual(json.loads((self.base / "reuse.json").read_text()), [])
        self.assertEqual((self.base / "blueprint-index.v1.json").read_bytes(), self.files["blueprint-index.v1.json"])
        self.assertEqual(len(list(self.destination.glob("*.zip"))), 4)

    def test_missing_old_index_cold_start(self):
        download = reader.download

        def missing_index(base, version, asset, destination, *, optional=False):
            if version == self.old and asset == "index.json" and optional:
                return False
            return download(base, version, asset, destination, optional=optional)

        with patch.object(reader, "download", side_effect=missing_index):
            self.read(self.release)
        self.assertFalse(self.base.exists())
        self.assertEqual(len(list(self.destination.glob("*.zip"))), 4)

    def test_failed_download_is_not_a_missing_index(self):
        for status, expected in (("404", False), ("503", subprocess.CalledProcessError)):
            with self.subTest(status=status), patch.object(reader.subprocess, "run",
                    return_value=subprocess.CompletedProcess([], 22, stdout=status)):
                if expected is False:
                    self.assertFalse(reader.download("https://example.org", self.old, "index.json", self.base, optional=True))
                else:
                    with self.assertRaises(expected):
                        reader.download("https://example.org", self.old, "index.json", self.base, optional=True)

    def test_selects_latest_published_ancestor_across_pages(self):
        def release(sha, day, **values):
            return {"tagName": "truth-release-" + sha * 64, "description": sha * 40,
                    "isDraft": False, "isPrerelease": False, "publishedAt": day, **values}
        unrelated = release("b", "2")
        expected = release("a", "1")
        self.enterContext(patch.object(reader, "CADENCE_BASE", expected["tagName"]))
        pages = [
            {"releases": {"nodes": [release("e", "5", isDraft=True), release("f", "6", isPrerelease=True)],
                          "pageInfo": {"hasNextPage": True, "endCursor": "p2"}}},
            {"releases": {"nodes": [release("c", "4", tagName="other"), unrelated, expected],
                          "pageInfo": {"hasNextPage": False, "endCursor": None}}},
        ]

        self.enterContext(patch.object(reader, "release_source", side_effect=lambda repo, row: row["tagName"][-40:]))
        expected = dict(expected, source_commit="a"*40)
        unrelated = dict(unrelated, source_commit="b"*40)
        compare = self.enterContext(patch.object(reader, "gh_read", side_effect=[
            b'{"status":"diverged"}', b'{"status":"ahead"}', b'{"status":"behind"}', b'{"status":"behind"}',
        ]))
        with patch.object(reader, "history_query", side_effect=pages) as query:
            self.assertEqual(reader.select_release("owner/repo", "d"*40, need_previous=True), (expected, None))
            self.assertEqual(query.call_args_list[1].kwargs, {"endCursor": "p2"})
            self.assertEqual(compare.call_args.args[-1], f"repos/owner/repo/compare/{'a'*40}...{'d'*40}?per_page=1")
        with patch.object(reader, "history_query", side_effect=pages):
            self.assertEqual(reader.select_release("owner/repo", "d"*40, need_previous=True), (None, None))
        with patch.object(reader, "history_query", side_effect=pages):
            self.assertEqual(reader.select_release("owner/repo", "b"*40, need_previous=True), (None, unrelated))
        with patch.object(reader, "history_query", side_effect=pages):
            self.assertEqual(reader.select_release("owner/repo", "a"*40, need_previous=True), (None, expected))

    def test_pending_mirror_reenters_verification_without_becoming_an_input(self):
        pending = dict(source_commit="b" * 40, description=reader.PENDING)
        accepted = dict(source_commit="a" * 40)
        with patch.object(reader, "source_history", return_value=[pending, accepted]), \
                patch.object(reader, "compare_sources", return_value="ahead"):
            self.assertEqual(reader.select_release("owner/repo", "b" * 40, need_previous=True), (None, pending))
            self.assertEqual(reader.select_release("owner/repo", "c" * 40, need_previous=True), (accepted, None))

    def test_publication_retry_needs_an_exact_record_but_no_ancestor(self):
        accepted = dict(source_commit="a" * 40)
        pending = dict(source_commit="b" * 40, description=reader.PENDING)
        with patch.object(reader, "source_history", return_value=[accepted, pending]), \
                patch.object(reader, "compare_sources", side_effect=OSError("compare unavailable")) as compare:
            def select(key):
                return reader.select_release("owner/repo", key * 40, need_previous=False)

            self.assertEqual(select("a"), (None, accepted))
            self.assertEqual(select("b"), (None, pending))
            self.assertEqual(select("c"), (None, None))
            compare.assert_not_called()
            with self.assertRaisesRegex(OSError, "compare unavailable"):
                reader.select_release("owner/repo", "c" * 40, need_previous=True)
            compare.assert_called_once_with("owner/repo", "a" * 40, "c" * 40)

    def test_history_stops_at_the_confirmed_cutover(self):
        rows = [dict(tagName=name) for name in ("new", reader.CADENCE_BASE, "archival")]
        with patch.object(reader, "published_truth_releases", return_value=rows), \
                patch.object(reader, "release_source", side_effect=lambda _, row: row["tagName"]) as read:
            actual = list(reader.source_history("owner/repo"))
            self.assertEqual([r["source_commit"] for r in actual], ["new", reader.CADENCE_BASE])
            self.assertEqual(read.call_count, 2)
            rows.pop(1)
            with self.assertRaisesRegex(ValueError, "cutover"):
                reader.select_release("owner/repo", self.source, need_previous=True)
            self.assertEqual(read.call_count, 2)

    def test_record_overrides_description_and_tag_target(self):
        release = dict(tagName=self.tag, description=self.source, tagCommit={"oid": self.source},
                       releaseAssets=self.release["releaseAssets"])
        def record(base, tag, name, path):
            path.write_bytes(self.files[reader.PUBLICATION])
        with patch.object(reader, "CADENCE_BASE", self.tag), \
                patch.object(reader, "published_truth_releases", return_value=[release]), \
                patch.object(reader, "download", side_effect=record) as fetch, \
                patch.object(reader, "gh_read", return_value=b'{"status":"ahead"}'):
            previous, covered = reader.select_release("owner/repo", self.source, need_previous=True)
            self.assertIsNone(covered)
            self.assertEqual(previous["source_commit"], "a" * 40)
            fetch.assert_called_once()
            self.files[reader.PUBLICATION] = self.files[reader.PUBLICATION].replace(b"a"*40, b"b"*40)
            for build in (False, True):
                with self.subTest(build=build), self.assertRaisesRegex(ValueError, "published digest"):
                    reader.select_release("owner/repo", self.source, need_previous=build)

    def test_rejects_mismatched_record_or_changed_baseline(self):
        record = json.loads(self.files[reader.PUBLICATION])
        for change in ({"schema": "other"}, {"release_digest": "sha256:" + "a"*64}, {"source_commit": "dev"}):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "record disagrees"):
                reader.publication_source(self.tag, {**record, **change})
        with self.assertRaisesRegex(ValueError, "published coordinate"):
            self.read(dict(self.release, source_commit="d"*40))

    def test_comparison_retries_throttling_and_propagates_permission_failure(self):
        ok = subprocess.CompletedProcess([], 0, b'HTTP/2.0 200 OK\r\n\r\n{"data":{"repository":{"r0":1}}}', b'')
        throttled = subprocess.CompletedProcess([], 1, b'HTTP/2.0 403 Forbidden\r\nRetry-After: 2\r\n\r\n{}',
                                               b'gh: API rate limit exceeded for installation (HTTP 403)')
        denied = subprocess.CompletedProcess([], 1, b'HTTP/2.0 403 Forbidden\r\n\r\n{}',
                                            b'gh: Resource not accessible by integration (HTTP 403)')
        graphql_limited = subprocess.CompletedProcess(
            [], 1, b'HTTP/2.0 200 OK\r\nRetry-After: 2\r\n\r\n{"errors":[{"type":"RATE_LIMITED"}]}',
            b'gh: GraphQL API rate limit exceeded')
        for error in (throttled, graphql_limited, subprocess.CompletedProcess([], 0, graphql_limited.stdout, b"")):
            with self.subTest(error=error), patch("time.sleep") as sleep, patch.object(
                subprocess, "run", side_effect=[error, ok]
            ):
                self.assertEqual(reader.history_query("owner/repo", "query{}"), {"r0": 1})
                sleep.assert_called_once_with(2)
        with patch("time.sleep") as sleep, patch.object(subprocess, "run", side_effect=[denied]):
            with self.assertRaisesRegex(RuntimeError, "not accessible"):
                reader.history_query("owner/repo", "query{}")
            sleep.assert_not_called()
        partial = subprocess.CompletedProcess([], 0, b'HTTP/2.0 200 OK\r\n\r\n{"data":{"repository":{}},"errors":[{"type":"FORBIDDEN"}]}', b"")
        with patch("time.sleep") as sleep, patch.object(subprocess, "run", return_value=partial):
            with self.assertRaisesRegex(ValueError, "FORBIDDEN"):
                reader.history_query("owner/repo", "query{}")
            sleep.assert_not_called()


if __name__ == "__main__":
    unittest.main()
