"""Public mirror fixtures for historical recovery and forward-only Latest updates."""

import base64
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
import zipfile
from unittest.mock import Mock, patch

spec = importlib.util.spec_from_file_location("truth_mirror", Path(__file__).with_name("truth-mirror.py"))
mirror = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mirror)


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


def api_response(command, value, status="200 OK", message="", headers=""):
    body = json.dumps(value)
    if "--include" in command:
        body = f"HTTP/2.0 {status}\r\n{headers}\r\n{body}"
    return subprocess.CompletedProcess(command, int(bool(message)), body.encode(), message.encode())


def rest_error(command, status, message, headers=""):
    return api_response(command, {}, status, message, headers)


class MirrorReads(unittest.TestCase):
    def test_history_retries_throttling_and_propagates_permission_failure(self):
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
                self.assertEqual(mirror.history_query("owner/repo", "query{}"), {"r0": 1})
                sleep.assert_called_once_with(2)
        with patch("time.sleep") as sleep, patch.object(subprocess, "run", side_effect=[denied]):
            with self.assertRaisesRegex(RuntimeError, "not accessible"):
                mirror.history_query("owner/repo", "query{}")
            sleep.assert_not_called()
        partial = subprocess.CompletedProcess([], 0, b'HTTP/2.0 200 OK\r\n\r\n{"data":{"repository":{}},"errors":[{"type":"FORBIDDEN"}]}', b"")
        with patch("time.sleep") as sleep, patch.object(subprocess, "run", return_value=partial):
            with self.assertRaisesRegex(ValueError, "FORBIDDEN"):
                mirror.history_query("owner/repo", "query{}")
            sleep.assert_not_called()


class ReportGenerations(unittest.TestCase):
    def setUp(self):
        self.base, self.a, self.b, self.c, self.tip = (c * 40 for c in "abcde")
        self.history = [self.tip, self.c, self.b, self.a]
        self.pin = dict(protected_tip=Mock(return_value=self.tip),
                        first_parents=Mock(return_value=self.history),
                        publication_refs=Mock(return_value={s: s for s in self.history}),
                        marker_source=Mock(return_value=self.c),
                        exact_release=Mock(side_effect=lambda tag, src, ref: {"index.json": dict(digest=digest(src.encode()))}),
                        index_status=Mock(return_value="published"),
                        publication_status=Mock(return_value="published"))
        self.records = [dict(source_commit=self.base, tagName="base", pending=False)]
        self.enterContext(patch.object(mirror, "truth_history", return_value=self.records))
        self.latest = {"tag_name": "base"}
        self.enterContext(patch.object(mirror, "api", return_value=self.latest))

    def batch(self, *sources):
        return [dict(source=s, index=digest(s.encode())) for s in sources]

    def select(self, older="", current=""):
        with patch.object(mirror, "pin_document", side_effect=[{"source": older}, {"source": current}]) as doc:
            selection = mirror.report_generations(self.pin, 7)
            self.assertEqual([c.args[2] for c in doc.call_args_list], ["report-pin-backlog-7", "report-pin-current-7"])
            for row in selection:
                self.assertEqual(row["index"], digest(row["source"].encode()))
            return [row["source"] for row in selection]

    def published(self, source, latest=True):
        self.records.insert(0, dict(source_commit=source, tagName=source, pending=False))
        if latest:
            self.latest.update(tag_name=source)

    def test_empty_and_duplicate_sources(self):
        self.assertEqual(self.select(), [])
        self.pin["protected_tip"].assert_not_called()
        self.assertEqual(self.select(self.a, self.a), [self.a])
        self.published(self.a)
        self.assertEqual(self.select(self.a), [])
        self.assertEqual(self.pin["index_status"].call_count, 1)

    def test_drain_in_order_and_resume_after_partial_failure(self):
        self.assertEqual(self.select(self.b, self.a), [self.a, self.b])
        self.assertEqual(self.select("", self.c), [self.a, self.b])
        self.published(self.a)
        self.assertEqual(self.select("", self.c), [self.b, self.c])
        self.published(self.b)
        self.published(self.c)
        self.assertEqual(self.select(self.a, self.b), [])
        self.pin["first_parents"].assert_called_with(self.tip, self.base)

    def test_newer_truth_does_not_hide_a_late_report(self):
        self.published(self.b)
        self.assertEqual(self.select(self.a), [self.a])
        self.published(self.a, latest=False)
        self.assertEqual(self.select(self.a, self.b), [])

    def test_late_mirror_needs_admission_even_after_a_newer_latest(self):
        self.published(self.b)
        self.published(self.a, latest=False)
        self.records[0]["pending"] = True
        self.assertEqual(self.select(current=self.b), [self.a])
        self.records[0]["pending"] = False
        self.assertEqual(self.select(current=self.b), [])

    def test_recover_latest_by_source_order_after_publication_interruption(self):
        self.published(self.b, latest=False)
        self.published(self.a, latest=False)
        for latest in ("other", "base"):
            self.latest.update(tag_name=latest)
            self.assertEqual(self.select(current=self.c), [self.b])
        self.pin["index_status"].return_value = "staged"
        with self.assertRaisesRegex(ValueError, "confirmed Report index"):
            self.select(current=self.c)

    def test_invalid_outside_or_archival_source(self):
        for value in ("dev", None, self.a.upper(), "a" * 41):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "invalid Report"):
                self.select(value)
        with patch.object(mirror, "compare", return_value="diverged"), self.assertRaisesRegex(ValueError, "outside"):
            self.select("f" * 40)
        with patch.object(mirror, "compare", return_value="ahead"):
            self.assertEqual(self.select("f" * 40), [])

    def test_unconfirmed_owner_is_rejected_and_unrelated_staging_is_skipped(self):
        self.pin["index_status"].side_effect = lambda kind, source, *_: "staged" if source == self.a else "published"
        with self.assertRaisesRegex(ValueError, "confirmed Report index"):
            self.select(self.a)
        self.assertEqual(self.select(current=self.b), [self.b])
        del self.pin["publication_refs"].return_value[self.a]
        with self.assertRaisesRegex(ValueError, "confirmed Report tag"):
            self.select(self.a)

    def test_pin_archive_identity_limits_digest_and_shape(self):
        def archive(data, extra=False):
            stream = io.BytesIO()
            with zipfile.ZipFile(stream, "w") as z:
                z.writestr("selection.json", data)
                if extra:
                    z.writestr("other", b"x")
            raw = stream.getvalue()
            item = dict(name="pin", workflow_run=dict(id=7, head_branch="dev"), expired=False, id=42,
                        digest=digest(raw), size_in_bytes=len(raw))
            self.pin.update(api=Mock(return_value=[{"artifacts": [item]}]),
                            positive_id=int, gh_read=Mock(return_value=(raw, {})))
            return item

        self.pin["unique_object"] = mirror.runpy.run_path(str(Path(__file__).resolve().parents[1]
                                                           / "actions/lean-cache-shards/pin-source.py"))["unique_object"]
        def read():
            return mirror.pin_document(self.pin, 7, "pin", "selection.json")
        archive(b'{"source":""}')
        self.assertEqual(read(), {"source": ""})
        for change in (dict(expired=True), dict(workflow_run=dict(id=8)), dict(digest=digest(b"bad")),
                       dict(size_in_bytes=16385), dict(workflow_run=dict(id=7, head_branch="feature"))):
            archive(b"{}").update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                read()
        for data, extra in ((b"null", False), (b"{}", True), (b'{"source":"","source":"a"}', False), (b" " * 4096 + b"{}", False)):
            archive(data, extra)
            with self.assertRaises(ValueError):
                read()
        item = archive(b"{}")
        for matches in ([], [item, item]):
            self.pin["api"].return_value = [{"artifacts": matches}]
            with self.assertRaises(ValueError):
                read()

    def test_retry_before_first_upload_or_after_pin_loss(self):
        def save(result):
            return [dict(name="Save Truth generations", conclusion=result)]
        prior = dict(run_attempt=1, name="pin", conclusion="failure", steps=save("skipped"))
        artifacts, jobs = [], [prior]
        self.pin.update(positive_id=int, api=lambda path, **kw: [{"artifacts": artifacts, "jobs": jobs}])
        with tempfile.TemporaryDirectory() as root, patch.dict(mirror.os.environ, GITHUB_RUN_ID="5",
                GITHUB_RUN_ATTEMPT="2", REPORT_RUN="7", RUNNER_TEMP=root, GITHUB_OUTPUT=root + "/out"), \
                patch.object(mirror.runpy, "run_path", return_value=self.pin), \
                patch.object(mirror, "report_generations", return_value=self.batch(self.a)) as select:
            mirror.generations()
            self.assertEqual((Path(root) / "out").read_text().splitlines(), [
                "source=" + self.a, "source_index=" + digest(self.a.encode()), "older=", "older_index=", "upload=true"])
            for state, steps in (("success", save("skipped")), ("failure", []), ("failure", save("success")),
                                 ("cancelled", save("cancelled")), ("failure", save("failure"))):
                prior.update(conclusion=state, steps=steps)
                with self.assertRaisesRegex(ValueError, "one live pin"):
                    mirror.generations()
            jobs.clear()
            with self.assertRaisesRegex(ValueError, "one live pin"):
                mirror.generations()
            artifacts.append(dict(name="truth-release-5-1"))
            jobs.append(dict(prior, conclusion="failure", steps=save("skipped")))
            with self.assertRaisesRegex(ValueError, "one live pin"):
                mirror.generations()
            select.assert_called_once_with(self.pin, 7)

    def test_retry_reads_immutable_batch_and_rechecks_each_report(self):
        with tempfile.TemporaryDirectory() as root, patch.dict(mirror.os.environ, GITHUB_RUN_ID="5",
                GITHUB_RUN_ATTEMPT="1", REPORT_RUN="7", RUNNER_TEMP=root, GITHUB_OUTPUT=root + "/out") as env:
            self.pin["positive_id"] = int
            with patch.object(mirror.runpy, "run_path", return_value=self.pin), \
                    patch.object(mirror, "report_generations", return_value=self.batch(self.a, self.b)) as select:
                mirror.generations()
                pin = json.loads((Path(root) / "pin/sources.json").read_text())
                self.assertEqual(pin, self.batch(self.a, self.b))
                env.update(GITHUB_RUN_ATTEMPT="2", REPORT_RUN="999")
                with patch.object(mirror, "pin_document", return_value=pin) as document:
                    mirror.generations()
                    document.assert_called_once_with(self.pin, 5, "generation-pin-5", "sources.json", attempt=2)
                    self.assertEqual([c.args for c in self.pin["publication_status"].call_args_list],
                                     [("report", self.a), ("report", self.b)])
                    self.pin["publication_status"].return_value = "missing"
                    with self.assertRaisesRegex(ValueError, "no longer published"):
                        mirror.generations()
                    for malformed in ({}, self.batch(self.a, self.a), self.batch(self.a, self.b, self.c),
                                      self.batch("dev"), [dict(source=self.a, index="bad")]):
                        document.return_value = malformed
                        with self.assertRaisesRegex(ValueError, "invalid pinned"):
                            mirror.generations()
                select.assert_called_once_with(self.pin, 7)
                self.assertEqual((Path(root) / "out").read_text().splitlines(),
                                 [v for flag in ("true", "false") for v in
                                  ("source=" + self.b, "source_index=" + digest(self.b.encode()),
                                   "older=" + self.a, "older_index=" + digest(self.a.encode()), "upload=" + flag)])


class PublicMirror(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.assets = Path(root.name)
        self.source, self.tree, self.producer, self.signer = (c * 40 for c in "abcd")
        self.tag = "truth-release-" + "e" * 64
        self.archive = self.tag + ".tar.gz"
        self.record = dict(source_commit=self.source, source_tree=self.tree, producer_commit=self.producer,
                           release_digest=mirror.release_digest(self.tag), schema="truth-release-publication.v1")
        record = json.dumps(self.record).encode()
        raw = io.BytesIO()
        with tarfile.open(fileobj=raw, mode="w:gz") as bundle:
            info = tarfile.TarInfo("./" + mirror.RECORD)
            info.size = len(record)
            bundle.addfile(info, io.BytesIO(record))
        self.files = {self.archive: raw.getvalue(), mirror.RECORD: record}
        self.candidate = dict(id=20, tag_name=self.tag, draft=False, prerelease=False,
                              published_at="2026-11-29T11:20:00Z", name="", body="",
                              assets=[dict(name=k, digest=digest(v), size=len(v), state="uploaded")
                                      for k, v in self.files.items()])
        self.release_repository = dict(nameWithOwner=mirror.REPO, release={"databaseId": self.candidate["id"]})
        self.latest = dict(self.candidate, id=10, tag_name="truth-release-" + "f" * 64)
        self.old_source = "1" * 40
        self.old_record = json.dumps(dict(self.record, source_commit=self.old_source,
                                          release_digest=mirror.release_digest(self.latest["tag_name"]))).encode()
        self.latest["assets"] = [dict(name=mirror.RECORD, state="uploaded", digest=digest(self.old_record),
                                      size=len(self.old_record)), dict(name=self.latest["tag_name"] + ".tar.gz",
                                      state="uploaded", digest=digest(b"old"), size=3)]
        self.manifest = {"artifactType": mirror.MEDIA, "annotations": {
            "org.opencontainers.image.revision": self.source,
            "org.opencontainers.image.source": f"{mirror.URL}/commit/{self.source}",
            "org.theomega.truth-release.release-digest": self.record["release_digest"],
        }, "layers": [{"mediaType": mirror.MEDIA + "+tar+gzip", "digest": digest(raw.getvalue()),
                       "size": len(raw.getvalue()), "annotations": {"org.opencontainers.image.title": self.archive}}]}
        self.candidate["body"] = f"OCI: {mirror.REGISTRY}@{digest(json.dumps(self.manifest).encode())}."
        self.old_manifest = json.loads(json.dumps(self.manifest))
        self.old_manifest["annotations"].update({
            "org.opencontainers.image.revision": self.old_source,
            "org.opencontainers.image.source": f"{mirror.URL}/commit/{self.old_source}",
            "org.theomega.truth-release.release-digest": mirror.release_digest(self.latest["tag_name"]),
        })
        self.old_manifest["layers"][0].update(digest=digest(b"old"), size=3,
            annotations={"org.opencontainers.image.title": self.latest["tag_name"] + ".tar.gz"})
        self.latest["body"] = f"OCI: {mirror.REGISTRY}@{digest(json.dumps(self.old_manifest).encode())}."
        self.subject = mirror.REGISTRY
        self.relation = self.dev = "ahead"
        self.writes = []
        self.workflow = f"  TRUTH_TOOLS_COMMIT: {self.producer}\n  ref: ${{{{ env.TRUTH_TOOLS_COMMIT }}}}"
        self.process = self.enterContext(patch.object(subprocess, "run", side_effect=self.run_command))

    def run_command(self, command, **options):
        if command[0] == "curl":
            self.download(command, options["check"])
            return subprocess.CompletedProcess(command, 0)
        if command[:3] == ["gh", "api", "graphql"]:
            result = self.graphql_response(command)
        elif command[:2] == ["gh", "api"]:
            result = self.rest_response(command)
        elif command[:2] == ["gh", "release"]:
            result = self.release_write(command)
        else:
            result = subprocess.CompletedProcess(command, 0, self.command(command), b"")
        if options.get("check"):
            result.check_returncode()
        return result

    def rest_response(self, command):
        args = command[2:]
        include = args[0] == "--include"
        endpoint, *options = args[1:] if include else args
        self.assertTrue(endpoint.startswith(f"repos/{mirror.REPO}/"))
        return api_response(command, self.rest_value(endpoint.removeprefix(f"repos/{mirror.REPO}/"), *options))

    def graphql_response(self, command):
        self.assertEqual(command[3], "--include")
        self.assertEqual(command[4::2], ["-f"] * 4)
        fields = dict(field.split("=", 1) for field in command[5::2])
        owner, name = mirror.REPO.split("/")
        self.assertEqual(fields.keys(), {"query", "owner", "name", "tag"})
        self.assertEqual((fields["owner"], fields["name"], fields["tag"]), (owner, name, self.tag))
        self.assertIn("release(tagName: $tag) { databaseId }", fields["query"])
        return api_response(command, {"data": {"repository": self.release_repository}})

    def release_write(self, command):
        self.assertIn(command[2], ("create", "delete-asset", "upload", "edit"))
        self.assertEqual(command[3], self.tag)
        self.assertEqual(command[command.index("--repo") + 1], mirror.REPO)
        return subprocess.CompletedProcess(command, 0)

    def download(self, command, check):
        self.assertEqual(command[0], "curl")
        path = command[command.index("--output") + 1]
        old_url = self.latest["tag_name"] if self.latest["id"] != self.candidate["id"] else None
        raw = self.old_record if old_url and old_url in command[-1] else self.files[path.name]
        path.write_bytes(raw)

    def rest_value(self, endpoint, *options):
        if endpoint == "releases/tags/" + self.tag:
            return self.candidate
        if endpoint == "releases/latest":
            return self.latest
        if endpoint == f"git/commits/{self.source}":
            return {"tree": {"sha": self.tree}}
        if endpoint == f"contents/{mirror.WORKFLOW}?ref={self.signer}":
            return {"content": base64.b64encode(self.workflow.encode()).decode()}
        if endpoint == f"compare/{self.old_source}...{self.source}?per_page=1":
            return {"status": self.relation}
        if endpoint == f"compare/{self.source}...dev?per_page=1":
            return {"status": self.dev}
        if endpoint == f"releases/{self.candidate['id']}":
            if not options:
                return self.candidate
            self.assertEqual(options[:2], ("--method", "PATCH"))
            change = dict(field.split("=", 1) for field in options[3::2])
            self.writes.append(change)
            self.candidate.update(change)
            if change.get("make_latest") == "true":
                self.latest = self.candidate
            return self.candidate
        self.fail(endpoint)

    def command(self, args):
        raw = json.dumps(self.manifest).encode()
        old = json.dumps(self.old_manifest).encode()
        if any(digest(old) in arg for arg in args):
            raw = old
        if args[0] == "oras":
            self.assertEqual(args[-1], f"{mirror.REGISTRY}@{digest(raw)}")
            return raw
        self.assertEqual(args[:4], ["gh", "attestation", "verify", "oci://" + mirror.REGISTRY + "@" + digest(raw)])
        self.assertEqual(args[args.index("--cert-identity") + 1], f"{mirror.URL}/{mirror.WORKFLOW}@refs/heads/dev")
        self.assertEqual(args[args.index("--source-ref") + 1], "refs/heads/dev")
        result = {"signature": {"certificate": {"buildSignerDigest": self.signer}},
                  "statement": {"subject": [{"name": self.subject, "digest": {"sha256": digest(raw)[7:]}}]}}
        return json.dumps([{"verificationResult": result}]).encode()

    def verify(self, pinned=None):
        return mirror.verify(self.tag, pinned or self.source, self.assets)

    def promote(self, values):
        mirror.promote(self.tag, values["source"], values["reference"], self.assets)

    def publish(self):
        for name, data in self.files.items():
            (self.assets / name).write_bytes(data)
        self.process.reset_mock()
        mirror.publish(self.assets, f"{mirror.REGISTRY}@sha256:" + "0" * 64)
        return [call.args[0] for call in self.process.call_args_list]

    def assert_publish_commands(self, *operations):
        steps = [call.args[0][2] for call in self.process.call_args_list]
        self.assertEqual(["rest" if step == "--include" else step for step in steps], list(operations))

    def test_create_uses_default_branch_and_uploads_verified_files(self):
        self.verify()
        self.release_repository["release"] = None
        calls = self.publish()
        self.assert_publish_commands("graphql", "create", "upload", "edit")
        self.assertNotIn("--target", calls[1])
        self.assertEqual(calls[1][3], self.tag)
        self.assertEqual(set(calls[2][4:6]), {self.assets / name for name in self.files})
        self.assertIn("--latest=false", calls[3])
        self.assertIn(mirror.PENDING, calls[3][calls[3].index("--notes") + 1])
        self.candidate["body"] += "\n" + mirror.PENDING
        self.promote(self.verify())
        self.assertNotIn(mirror.PENDING, self.writes[-1]["body"])

    def test_resume_draft_checks_assets_independently_of_tag_target(self):
        self.verify()
        self.candidate.update(draft=True, target_commitish=self.source)
        *_, edit = self.publish()
        self.assert_publish_commands("graphql", "rest", "edit")
        self.assertEqual(edit[edit.index("--target") + 1], "dev")
        self.candidate["assets"][0].update(state="starter", digest=None, size=0)
        *_, delete, upload, _ = self.publish()
        self.assert_publish_commands("graphql", "rest", "delete-asset", "upload", "edit")
        self.assertEqual(delete[4], self.archive)
        self.assertEqual(upload[4:5], [self.assets / self.archive])
        self.candidate["assets"][1]["digest"] = digest(b"wrong")
        with self.assertRaisesRegex(ValueError, "conflicting asset"):
            self.publish()
        self.assert_publish_commands("graphql", "rest")

    def test_existing_public_release_does_not_mutate(self):
        _, rest = self.publish()
        self.assert_publish_commands("graphql", "rest")
        self.assertEqual(rest, ["gh", "api", "--include", f"repos/{mirror.REPO}/releases/20"])

    def test_publish_retries_partial_graphql_and_throttled_draft_metadata(self):
        self.verify()
        self.candidate["draft"] = True
        graphql = self.graphql_response
        rest = self.rest_response

        def throttle_lookup(command):
            if graphql_mock.call_count == 1:
                partial = {"data": {"repository": dict(self.release_repository, release=None)},
                           "errors": [{"type": "RATE_LIMITED", "message": "API rate limit exceeded"}]}
                return api_response(command, partial, message="gh: API rate limit exceeded",
                                    headers="X-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 1065\r\n")
            return graphql(command)

        def throttle_metadata(command):
            if rest_mock.call_count == 1:
                return rest_error(command, "429 Too Many Requests", "gh: HTTP 429", "Retry-After: 2\r\n")
            return rest(command)

        with patch.object(self, "graphql_response", side_effect=throttle_lookup) as graphql_mock, \
             patch.object(self, "rest_response", side_effect=throttle_metadata) as rest_mock, \
             patch("time.monotonic", return_value=1000), patch("time.time", return_value=1000), \
             patch("time.sleep") as sleep:
            first, second, third, fourth, _ = self.publish()
        self.assert_publish_commands("graphql", "graphql", "rest", "rest", "edit")
        self.assertEqual(first, second)
        self.assertEqual(third, fourth)
        self.assertEqual(third[-1], f"repos/{mirror.REPO}/releases/20")
        self.assertEqual([call.args for call in sleep.call_args_list], [(66,), (2,)])

    def test_publish_exhausts_read_retry_budget_without_writes(self):
        def throttle(command):
            return rest_error(command, "429 Too Many Requests", "gh: HTTP 429", "Retry-After: 2\r\n")

        for read, operations in (("graphql_response", ("graphql",) * 4),
                                 ("rest_response", ("graphql",) + ("rest",) * 4)):
            with self.subTest(read=read), patch.object(self, read, side_effect=throttle), \
                 patch("time.monotonic", return_value=1000), patch("time.sleep") as sleep:
                with self.assertRaisesRegex(RuntimeError, "429"):
                    self.publish()
                self.assert_publish_commands(*operations)
                self.assertEqual([call.args for call in sleep.call_args_list], [(2,)] * 3)

    def test_failed_draft_lookup_cannot_create_a_release(self):
        for status in ("403 Forbidden", "404 Not Found"):
            def deny(command):
                return rest_error(command, status, f"gh: {status}")

            for read, operations in (("graphql_response", ("graphql",)),
                                     ("rest_response", ("graphql", "rest"))):
                with self.subTest(status=status, read=read), patch.object(self, read, side_effect=deny), \
                     patch("time.sleep") as sleep:
                    with self.assertRaisesRegex(RuntimeError, status):
                        self.publish()
                    self.assert_publish_commands(*operations)
                    sleep.assert_not_called()

    def test_graphql_permission_error_with_partial_absence_cannot_create(self):
        def deny(command):
            value = {"data": {"repository": dict(self.release_repository, release=None)},
                     "errors": [{"type": "FORBIDDEN", "message": "Resource not accessible by integration"}]}
            return api_response(command, value, message="gh: Resource not accessible by integration")

        with patch.object(self, "graphql_response", side_effect=deny), patch("time.sleep") as sleep:
            with self.assertRaisesRegex(RuntimeError, "Resource not accessible by integration"):
                self.publish()
            self.assert_publish_commands("graphql")
            sleep.assert_not_called()

    def test_publish_requires_explicit_absence_in_the_expected_repository(self):
        for repository in (None, dict(nameWithOwner="other/repo", release=None), dict(nameWithOwner=mirror.REPO)):
            with self.subTest(repository=repository):
                self.release_repository = repository
                with self.assertRaises((ValueError, KeyError)):
                    self.publish()
                self.assert_publish_commands("graphql")

    def test_publish_rejects_an_inexact_rest_tag(self):
        self.candidate.update(draft=True, tag_name=self.tag + "-other")
        with self.assertRaisesRegex(ValueError, "unexpected release metadata"):
            self.publish()
        self.assert_publish_commands("graphql", "rest")

    def test_failed_publish_writes_are_single_attempt(self):
        self.verify()
        lookup = self.release_repository["release"]
        self.candidate["draft"] = True
        self.candidate["assets"][0].update(state="starter", digest=None, size=0)
        for operations in (("graphql", "create"), ("graphql", "rest", "delete-asset"),
                           ("graphql", "rest", "delete-asset", "upload"),
                           ("graphql", "rest", "delete-asset", "upload", "edit")):
            failed = operations[-1]
            self.release_repository["release"] = None if failed == "create" else lookup

            def fail_write(command):
                return subprocess.CompletedProcess(command, int(command[2] == failed))

            with self.subTest(failed=failed), patch.object(self, "release_write", side_effect=fail_write), \
                 patch("time.sleep") as sleep:
                with self.assertRaises(subprocess.CalledProcessError):
                    self.publish()
                self.assert_publish_commands(*operations)
                sleep.assert_not_called()

    def test_recover_forward_then_repeat(self):
        verified = self.verify()
        self.assertEqual(verified["producer"], self.producer)
        self.promote(verified)
        self.promote(self.verify())
        self.assertEqual(len(self.writes), 1)
        self.assertEqual(self.writes[0]["make_latest"], "true")
        self.assertEqual(self.writes[0]["target_commitish"], "dev")
        self.assertEqual(self.candidate["name"], "Truth · 2026-11-29 · aaaaaaaa")
        for path in (mirror.RECORD, self.archive, f"lean-modules-{self.source}-report"):
            self.assertIn(path, self.candidate["body"])

    def test_recover_existing_mirror_from_other_products(self):
        rows = [dict(tagName=self.tag, source_commit=self.source),
                dict(tagName=self.latest["tag_name"], source_commit=self.old_source)]
        values = self.verify()
        self.enterContext(patch.object(mirror, "truth_history", return_value=rows))
        for product in ("lean-cache-verify-v3-56a0058", "lean-modules-a-report", "scribe-release-b", "other"):
            with self.subTest(product=product):
                self.latest = {"id": 30, "tag_name": product}
                self.writes.clear()
                self.promote(values)
                self.promote(values)
                self.assertEqual(len(self.writes), 1)
                self.assertEqual(self.latest["tag_name"], self.tag)

        self.latest = {"id": 30, "tag_name": "other"}
        self.writes.clear()
        for status in ("behind", "diverged"):
            with self.subTest(status=status):
                self.relation = status
                with self.assertRaises(ValueError):
                    self.promote(values)
                self.assertFalse(self.writes)
        rows.clear()
        with self.assertRaisesRegex(ValueError, "missing"):
            self.promote(values)
        self.assertFalse(self.writes)

    def test_older_snapshot_leaves_latest(self):
        self.relation = "behind"
        self.promote(self.verify())
        self.assertEqual(self.latest["id"], 10)
        self.assertEqual(self.writes[0]["make_latest"], "false")

    def test_same_source_different_release_leaves_latest(self):
        self.old_source = self.source
        self.old_manifest["annotations"]["org.opencontainers.image.revision"] = self.source
        self.old_manifest["annotations"]["org.opencontainers.image.source"] = f"{mirror.URL}/commit/{self.source}"
        self.latest["body"] = f"OCI: {mirror.REGISTRY}@{digest(json.dumps(self.old_manifest).encode())}."
        self.old_record = json.dumps(dict(self.record, release_digest=mirror.release_digest(self.latest["tag_name"]))).encode()
        self.latest["assets"][0].update(digest=digest(self.old_record), size=len(self.old_record))
        self.promote(self.verify())
        self.assertEqual(self.writes[0]["make_latest"], "false")

    def test_changed_latest_source_with_new_asset_digest_cannot_advance_latest(self):
        self.old_record = self.old_record.replace(self.old_source.encode(), b"2"*40)
        self.latest["assets"][0].update(digest=digest(self.old_record))
        with self.assertRaisesRegex(ValueError, "OCI manifest"):
            self.promote(self.verify())
        self.assertFalse(self.writes)

    def test_incomparable_or_off_dev(self):
        values = self.verify()
        for self.dev, self.relation in [("behind", "ahead"), ("ahead", "diverged")]:
            with self.subTest(dev=self.dev, relation=self.relation), self.assertRaises(ValueError):
                self.promote(values)
        self.assertFalse(self.writes)

    def test_newer_release_cannot_substitute_for_original_pin(self):
        for relation in ("ahead", "diverged", "behind"):
            self.relation = relation
            with self.assertRaisesRegex(ValueError, "pinned source"):
                self.verify(self.old_source)

    def test_manifest_substitution(self):
        self.manifest["layers"][0]["digest"] = digest(b"other archive")
        self.candidate["body"] = f"OCI: {mirror.REGISTRY}@{digest(json.dumps(self.manifest).encode())}."
        with self.assertRaisesRegex(ValueError, "OCI manifest"):
            self.verify()

    def test_uncertified_artifact_name_or_producer(self):
        self.subject = "ghcr.io/another/package"
        with self.assertRaisesRegex(ValueError, "no verified"):
            self.verify()
        self.subject = mirror.REGISTRY
        self.workflow = self.workflow.replace(self.producer, self.source)
        with self.assertRaisesRegex(ValueError, "no verified"):
            self.verify()

    def test_failed_attestation_does_not_write_release(self):
        evidence = self.command

        def fail_verification(command):
            if command[:3] == ["gh", "attestation", "verify"]:
                raise subprocess.CalledProcessError(1, command)
            return evidence(command)

        with patch.object(self, "command", side_effect=fail_verification) as commands, \
             self.assertRaises(subprocess.CalledProcessError):
            self.verify()
        calls = [call.args[0][:3] for call in commands.call_args_list]
        self.assertEqual(calls, [["oras", "manifest", "fetch"], ["gh", "attestation", "verify"]])
        self.assertFalse(self.writes)

    def test_failed_latest_update_is_recoverable(self):
        response = self.rest_response

        def deny_edit(command):
            if "PATCH" in command:
                return rest_error(command, "429 Too Many Requests", "gh: HTTP 429", "Retry-After: 2\r\n")
            return response(command)

        values = self.verify()
        with patch.object(self, "rest_response", side_effect=deny_edit) as rest, patch("time.sleep") as sleep:
            with self.assertRaises(subprocess.CalledProcessError):
                self.promote(values)
            self.assertEqual(sum("PATCH" in call.args[0] for call in rest.call_args_list), 1)
            self.assertIn("PATCH", rest.call_args.args[0])
            sleep.assert_not_called()
        self.assertFalse(self.writes)
        self.assertEqual(self.latest["id"], 10)
        self.promote(self.verify())
        self.assertEqual(self.latest["id"], 20)

    def test_latest_read_retries_after_successful_patch(self):
        response = self.rest_response
        endpoint = f"repos/{mirror.REPO}/releases/latest"
        reads = []

        def throttle_readback(command):
            if command[-1] == endpoint:
                reads.append(len(self.writes))
                if reads == [0, 1]:
                    return rest_error(command, "429 Too Many Requests", "gh: HTTP 429", "Retry-After: 2\r\n")
            return response(command)

        values = self.verify()
        with patch.object(self, "rest_response", side_effect=throttle_readback) as rest, \
             patch("time.monotonic", return_value=1000), patch("time.sleep") as sleep:
            self.promote(values)
        self.assertEqual(reads, [0, 1, 1])
        self.assertEqual(len(self.writes), 1)
        self.assertEqual(sum("PATCH" in call.args[0] for call in rest.call_args_list), 1)
        self.assertEqual(self.latest["tag_name"], self.tag)
        sleep.assert_called_once_with(2)

    def test_historical_tag_lookup_retries_rate_limits(self):
        response = self.rest_response
        endpoint = f"repos/{mirror.REPO}/releases/tags/{self.tag}"
        errors = iter([
            ("403 Forbidden", "gh: API rate limit exceeded for installation (HTTP 403)",
             "X-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 1065\r\n"),
            ("429 Too Many Requests", "gh: HTTP 429", "Retry-After: 2\r\n"),
        ])

        def throttle_tag(command):
            error = next(errors, None) if command[-1] == endpoint else None
            return rest_error(command, *error) if error else response(command)

        with patch.object(self, "rest_response", side_effect=throttle_tag) as rest, \
             patch("time.monotonic", return_value=1000), patch("time.time", return_value=1000), \
             patch("time.sleep") as sleep:
            self.assertEqual(self.verify()["source"], self.source)
        self.assertEqual([call.args[0] for call in rest.call_args_list], [
            *([["gh", "api", "--include", endpoint]] * 3),
            ["gh", "api", "--include", f"repos/{mirror.REPO}/git/commits/{self.source}"],
            ["gh", "api", "--include", f"repos/{mirror.REPO}/contents/{mirror.WORKFLOW}?ref={self.signer}"],
        ])
        self.assertEqual([call.args for call in sleep.call_args_list], [(66,), (2,)])

    def test_historical_tag_lookup_fails_closed_on_permission_or_absence(self):
        command = ["gh", "api", "--include", f"repos/{mirror.REPO}/releases/tags/{self.tag}"]
        for status, message in (("403 Forbidden", "gh: Resource not accessible by integration (HTTP 403)"),
                                ("404 Not Found", "gh: Not Found (HTTP 404)")):
            self.process.reset_mock()
            error = rest_error(command, status, message)
            with self.subTest(status=status), patch.object(self, "rest_response", return_value=error), \
                 patch("time.sleep") as sleep:
                with self.assertRaisesRegex(RuntimeError, status[:3]):
                    self.verify()
                self.process.assert_called_once()
                self.assertEqual(self.process.call_args.args[0], command)
                sleep.assert_not_called()
        self.assertFalse(self.writes)

    def test_archive_recovers_from_interrupted_http2_stream(self):
        path = self.assets / self.archive

        def download(command, check):
            if "--http1.1" not in command:
                path.write_bytes(self.files[self.archive][:8])
                raise subprocess.CalledProcessError(92, command)
            self.download(command, check)

        with patch.object(subprocess, "run", side_effect=download) as curl:
            actual = mirror.fetch_asset(self.candidate, self.archive, self.assets)
        self.assertEqual(curl.call_count, 2)
        self.assertEqual(actual, digest(self.files[self.archive]))

    def test_http_error_during_download_propagates(self):
        with patch.object(subprocess, "run", side_effect=subprocess.CalledProcessError(22, ["curl"])) as curl:
            with self.assertRaises(subprocess.CalledProcessError):
                mirror.fetch_asset(self.candidate, self.archive, self.assets)
        curl.assert_called_once()

    def test_archive_needs_one_publication_record(self):
        path = self.assets / self.archive
        record = self.files[mirror.RECORD]
        for count in (0, 2, 1):
            with tarfile.open(path, "w:gz") as bundle:
                for _ in range(count):
                    info = tarfile.TarInfo(mirror.RECORD)
                    info.size = len(record)
                    bundle.addfile(info, io.BytesIO(record))
            if count == 1:
                self.assertEqual(mirror.record_digest(path, record), digest(record)[7:])
            else:
                with self.assertRaisesRegex(ValueError, "publication record"):
                    mirror.record_digest(path, record)
        self.assertFalse(self.writes)

    def test_earlier_mirror_allows_unrelated_extra_assets(self):
        self.candidate["assets"].append(dict(name="legacy.txt", state="uploaded"))
        self.assertEqual(self.verify()["source"], self.source)

    def test_public_record_must_match_the_attested_layer(self):
        value = self.verify()
        self.assertEqual(value["record_sha256"], digest(self.files[mirror.RECORD])[7:])
        alternate = self.files[mirror.RECORD].replace(b'", "', b'",\n"', 1)
        self.assertNotEqual(alternate, self.files[mirror.RECORD])
        self.files[mirror.RECORD] = alternate
        self.candidate["assets"][1].update(digest=digest(alternate), size=len(alternate))
        with self.assertRaisesRegex(ValueError, "record differs"):
            self.verify()
        self.assertFalse(self.writes)

    def test_assets_changed_after_verification(self):
        values = self.verify()
        self.candidate["assets"].pop()
        with self.assertRaisesRegex(ValueError, "changed before"):
            self.promote(values)
        self.assertFalse(self.writes)

    def test_wrong_record_commit_and_unpublished_mirror(self):
        self.files[mirror.RECORD] = json.dumps(dict(self.record, source_commit="dev")).encode()
        self.candidate["assets"][1].update(digest=digest(self.files[mirror.RECORD]), size=len(self.files[mirror.RECORD]))
        with self.assertRaisesRegex(ValueError, "record disagrees"):
            self.verify()
        self.candidate["prerelease"] = True
        with self.assertRaisesRegex(ValueError, "published stable"):
            self.verify()

    def test_rejects_nonliteral_producer_in_signing_workflow(self):
        self.workflow = 'ref: ${{ needs.pin.outputs.producer }}'
        with self.assertRaisesRegex(ValueError, "unrecognized producer selection"):
            self.verify()


if __name__ == "__main__":
    unittest.main()
