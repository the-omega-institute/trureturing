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
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("truth_mirror", Path(__file__).with_name("truth-mirror.py"))
mirror = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mirror)


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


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
        self.files = {"DAG.md": b"DAG", mirror.RECORD: json.dumps(self.record).encode()}
        snapshot = json.dumps({"dag_md_sha256": digest(self.files["DAG.md"])}).encode()
        raw = io.BytesIO()
        with tarfile.open(fileobj=raw, mode="w:gz") as bundle:
            info = tarfile.TarInfo("./source-snapshot.v1.json")
            info.size = len(snapshot)
            bundle.addfile(info, io.BytesIO(snapshot))
        self.files[self.archive] = raw.getvalue()
        self.candidate = dict(id=20, tag_name=self.tag, draft=False, prerelease=False,
                              published_at="2026-11-29T11:20:00Z", name="", body="",
                              assets=[dict(name=k, digest=digest(v), size=len(v), state="uploaded")
                                      for k, v in self.files.items()])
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
        self.mock_api = self.enterContext(patch.object(mirror, "api", side_effect=self.api))
        self.mock_cmd = self.enterContext(patch.object(subprocess, "check_output", side_effect=self.command))
        self.enterContext(patch.object(subprocess, "run", side_effect=self.download))

    def download(self, command, check):
        self.assertEqual(command[0], "curl")
        path = command[command.index("--output") + 1]
        old_url = self.latest["tag_name"] if self.latest["id"] != self.candidate["id"] else None
        raw = self.old_record if old_url and old_url in command[-1] else self.files[path.name]
        path.write_bytes(raw)

    def api(self, endpoint, *options):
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

    def publish(self, view):
        with patch.object(subprocess, "run", return_value=view) as commands:
            mirror.publish(self.assets, f"{mirror.REGISTRY}@sha256:" + "0"*64)
        return [call.args[0] for call in commands.call_args_list]

    def test_create_uses_default_branch_and_uploads_verified_files(self):
        self.verify()
        calls = self.publish(subprocess.CompletedProcess([], 1, "", "release not found\n"))
        self.assertEqual([cmd[2] for cmd in calls], ["view", "create", "upload", "edit"])
        self.assertNotIn("--target", calls[1])
        self.assertEqual(calls[1][3], self.tag)
        self.assertEqual(set(calls[2][4:7]), {self.assets / name for name in self.files})
        self.assertIn("--latest=false", calls[3])

    def test_resume_draft_checks_assets_independently_of_tag_target(self):
        self.verify()
        draft = dict(isDraft=True, targetCommitish=self.source, assets=self.candidate["assets"])
        def resume():
            return self.publish(subprocess.CompletedProcess([], 0, json.dumps(draft), ""))
        calls = resume()
        self.assertEqual([cmd[2] for cmd in calls], ["view", "edit"])
        self.assertEqual(calls[1][calls[1].index("--target") + 1], "dev")
        draft["assets"][0]["state"] = "starter"
        calls = resume()
        self.assertEqual([cmd[2] for cmd in calls], ["view", "delete-asset", "upload", "edit"])
        self.assertEqual(calls[2][4:5], [self.assets / "DAG.md"])
        draft["assets"][0].update(state="uploaded", digest=digest(b"wrong"))
        with self.assertRaisesRegex(ValueError, "conflicting asset"):
            resume()
        draft["isDraft"] = False
        self.assertEqual([cmd[2] for cmd in resume()], ["view"])

    def test_failed_draft_lookup_cannot_create_a_release(self):
        self.verify()
        with self.assertRaisesRegex(RuntimeError, "403"):
            self.publish(subprocess.CompletedProcess([], 1, "", "HTTP 403"))

    def test_recover_forward_then_repeat(self):
        verified = self.verify(self.old_source)
        self.assertEqual(verified["producer"], self.producer)
        self.promote(verified)
        self.promote(self.verify())
        self.assertEqual(len(self.writes), 1)
        self.assertEqual(self.writes[0]["make_latest"], "true")
        self.assertEqual(self.writes[0]["target_commitish"], "dev")
        self.assertEqual(self.candidate["name"], "Truth and DAG · 2026-11-29 · aaaaaaaa")
        for path in ("DAG.md", mirror.RECORD, self.archive, f"lean-modules-{self.source}-report"):
            self.assertIn(path, self.candidate["body"])

    def test_recover_existing_mirror_from_other_products(self):
        rows = [dict(tagName=self.tag, source_commit=self.source),
                dict(tagName=self.latest["tag_name"], source_commit=self.old_source)]
        values = self.verify()
        self.enterContext(patch.dict(mirror.reader, source_history=lambda repo: rows,
                                     compare_sources=lambda repo, base, head: mirror.compare(base, head)))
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

    def test_incomparable_to_original_pin(self):
        self.relation = "diverged"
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
        def fail_verification(command):
            if command[:3] == ["gh", "attestation", "verify"]:
                raise subprocess.CalledProcessError(1, command)
            return self.command(command)

        self.mock_cmd.side_effect = fail_verification
        with self.assertRaises(subprocess.CalledProcessError):
            self.verify()
        calls = [call.args[0][:3] for call in self.mock_cmd.call_args_list]
        self.assertEqual(calls, [["oras", "manifest", "fetch"], ["gh", "attestation", "verify"]])
        self.assertFalse(self.writes)

    def test_failed_latest_update_is_recoverable(self):
        def deny_edit(endpoint, *options):
            if options:
                raise subprocess.CalledProcessError(1, ["gh", "api", endpoint], stderr="403")
            return self.api(endpoint)

        self.mock_api.side_effect = deny_edit
        with self.assertRaises(subprocess.CalledProcessError):
            self.promote(self.verify())
        self.assertFalse(self.writes)
        self.assertEqual(self.latest["id"], 10)
        self.mock_api.side_effect = self.api
        self.promote(self.verify(self.old_source))
        self.assertEqual(self.latest["id"], 20)

    def test_public_mirror_readback_403_is_not_treated_as_absence(self):
        self.mock_api.side_effect = subprocess.CalledProcessError(1, ["gh", "api", "releases/tags/"], stderr="403")
        with self.assertRaises(subprocess.CalledProcessError):
            self.verify()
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

    def test_mirror_dag_must_match_snapshot_even_with_new_github_digest(self):
        self.files["DAG.md"] = b"bad"
        with self.assertRaisesRegex(ValueError, "release digest"):
            self.verify()
        self.candidate["assets"][0]["digest"] = digest(b"bad")
        with self.assertRaisesRegex(ValueError, "DAG differs"):
            self.verify()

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

    def test_producer_from_signed_workflows_repository_pin(self):
        self.workflow = 'ref: ${{ needs.pin.outputs.producer }}\ninstall-tools.py --print-source'
        pin = dict(version=f"v0.1.1-pr.1.1.g{self.producer[:12]}", sha256="1"*64, source_sha=self.producer)
        historical = self.api
        def from_signer(path, *args):
            if path == f"contents/Meta/tools-release.json?ref={self.signer}":
                return {"content": base64.b64encode(json.dumps(pin).encode()).decode()}
            return historical(path, *args)
        self.mock_api.side_effect = from_signer
        self.assertEqual(self.verify()["producer"], self.producer)


if __name__ == "__main__":
    unittest.main()
