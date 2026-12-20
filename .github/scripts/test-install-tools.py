"""Exercise tools pin admission with the GitHub objects seen by the required check."""

import base64
from contextlib import chdir, nullcontext
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import Mock, call, patch
from urllib.error import HTTPError, URLError

spec = importlib.util.spec_from_file_location("installer", Path(__file__).with_name("install-tools.py"))
installer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(installer)

OLD, A, B_OLD, B_NEW, DEV = (letter * 40 for letter in "01234")
ROOT_PIN, A_PIN = (letter * 40 for letter in "ab")
DIGEST = "d" * 64
SIGNED_FIXTURE_URL = "https://assets.example.invalid/tools.tar.gz?token=fixture"


def pin(source, number, run):
    return {"version": f"v0.1.1-pr.{number}.{run}.g{source[:12]}", "source_sha": source, "sha256": DIGEST}


class HistoricalInstall(unittest.TestCase):
    def test_bundle_requests_require_a_selected_archive(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Meta").mkdir()
            (root / "Makefile").write_bytes((installer.ROOT / "Makefile").read_bytes())
            for pinned in (False, True, False):
                pin_file = root / "Meta/tools-release.json"
                if pinned:
                    pin_file.write_text("{}")
                else:
                    pin_file.unlink(missing_ok=True)
                for args in (["install-tools"],
                             ["lean-cache-from-github-without-mathlib", "LEAN_COMPILER_CACHE=bundle"],
                             ["lean-cache-to-github-without-mathlib", "LEAN_CACHE_PUBLISHER=bundle", "FULL_BUILD=1"]):
                    with self.subTest(pinned=pinned, target=args[0]):
                        result = subprocess.run(["make", "-n", *args],
                                                cwd=root, capture_output=True, text=True)
                        self.assertEqual(result.returncode, 0 if pinned else 2, result.stderr)
                        self.assertEqual("scripts/install-tools.py" in result.stdout, pinned)
                        if not pinned:
                            self.assertIn("Meta/tools-release.json", result.stderr)
                            self.assertNotIn("install http:", result.stdout)


class Admission(unittest.TestCase):
    def setUp(self):
        self.objects = {}
        self.legacy = {"version": f"v0.1.1-dev.g{OLD}", "sha256": DIGEST}
        self.a, self.b_old, self.b_new = pin(A, 10, 1), pin(B_OLD, 11, 2), pin(B_NEW, 11, 3)
        self.add_tag(self.legacy["version"], OLD)
        self.add_preview(self.a, ROOT_PIN)
        self.add_preview(self.b_old, ROOT_PIN)
        self.add_preview(self.b_new, A_PIN)
        self.add_ancestry(OLD, A)
        self.add_ancestry(OLD, B_OLD)
        self.add_ancestry(A, B_OLD)  # B was already stacked when it published its old preview.
        self.add_ancestry(A, B_NEW)
        self.add_ancestry(OLD, "dev")
        api = patch.object(installer, "api", side_effect=lambda repo, path, **_: self.objects[repo, path])
        api.start()
        self.addCleanup(api.stop)

    def add_tag(self, version, source):
        self.objects[installer.TOOLS, f"git/ref/tags/{version}"] = {"object": {"type": "commit", "sha": source}}
        self.objects[installer.TOOLS, f"releases/tags/{version}"] = {
            "tag_name": version, "draft": False, "prerelease": "-" in version, "author": {"id": 41898282},
            "assets": [{"name": "trureturing-tools.tar.gz", "state": "uploaded", "digest": f"sha256:{DIGEST}",
                        "uploader": {"id": installer.ACTIONS_BOT}}],
        }

    def add_preview(self, pin, baseline):
        version, source = pin["version"], pin["source_sha"]
        self.add_tag(version, source)
        self.objects[installer.TOOLS, f"git/commits/{source}"] = {
            "message": f"Preview\n\nConsumer-Tools-Base: {baseline}\n",
        }
        number = installer.PR_PREVIEW.fullmatch(version)[1]
        self.objects[installer.TOOLS, f"pulls/{number}"] = {
            "base": {"ref": "dev", "repo": {"full_name": installer.TOOLS}},
            "head": {"repo": {"full_name": installer.TOOLS}, "sha": source, "ref": f"pair-{number}"},
            "draft": False, "state": "open", "merged": False,
        }
        run = {"id": int(number), "run_attempt": 1, "path": ".github/workflows/ci.yml",
               "head_sha": source, "head_branch": f"pair-{number}", "status": "completed",
               "conclusion": "success", "event": "pull_request",
               "head_repository": {"full_name": installer.TOOLS},
               "pull_requests": [{"number": int(number), "head": {"sha": source}}]}
        self.objects[installer.TOOLS, f"actions/workflows/ci.yml/runs?head_sha={source}&status=success&per_page=100"] = [
            {"workflow_runs": [run]}
        ]
        self.objects[installer.TOOLS, f"actions/runs/{number}/attempts/1/jobs?per_page=100"] = {
            "jobs": [
                {"name": name, "conclusion": "success", "steps": [{"name": step, "conclusion": "success"}]}
                for name, step in [
                    ("verify", "Run python3 .github/scripts/test-suites.py standalone"),
                    ("package", "Run python3 package_release.py"),
                    *((f"Consumer fixture {i}", "Exercise candidate tools against the consumer fixture")
                      for i in range(4)),
                ]
            ]
        }

    def add_ancestry(self, base, head, ancestor=None):
        self.objects[installer.TOOLS, f"compare/{base}...{head}?per_page=1"] = {
            "merge_base_commit": {"sha": ancestor or base},
        }

    def test_concurrent_adoption_requires_new_publication_even_for_stacked_head(self):
        self.add_preview(self.b_old, ROOT_PIN)
        installer.verify_adopted_source(self.a, ROOT_PIN, self.legacy, "pull_request")
        installer.verify_adopted_source(self.b_old, ROOT_PIN, self.legacy, "pull_request")
        with self.assertRaisesRegex(ValueError, "publish a new preview"):
            installer.verify_adopted_source(self.b_old, A_PIN, self.a, "pull_request")
        self.add_preview(self.b_new, A_PIN)
        installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")
        installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")

    def test_verify_accepts_the_named_standalone_suite_and_checks_its_result(self):
        jobs = self.objects[installer.TOOLS, "actions/runs/11/attempts/1/jobs?per_page=100"]["jobs"]
        standalone = next(job for job in jobs if job["name"] == "verify")["steps"][0]
        standalone["name"] = "Run standalone suites"
        installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")
        standalone["conclusion"] = "skipped"
        with self.assertRaisesRegex(ValueError, "no successful tools ci.yml"):
            installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")

    def test_reject_wrong_ancestry_target_and_drift_independently(self):
        pull = self.objects[installer.TOOLS, "pulls/11"]
        self.add_ancestry(A, B_NEW, OLD)
        with self.assertRaisesRegex(ValueError, "contain the previous"):
            installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")
        self.add_ancestry(A, B_NEW)
        pull["base"]["ref"] = "main"
        with self.assertRaisesRegex(ValueError, "exact published head"):
            installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")
        pull["base"]["ref"] = "dev"
        pull["head"]["sha"] = B_OLD
        with self.assertRaisesRegex(ValueError, "exact published head"):
            installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")

    def test_ci_requires_the_exact_tested_head_pr_and_successful_package(self):
        endpoint = f"actions/workflows/ci.yml/runs?head_sha={B_NEW}&status=success&per_page=100"
        run = self.objects[installer.TOOLS, endpoint][0]["workflow_runs"][0]
        jobs = self.objects[installer.TOOLS, "actions/runs/11/attempts/1/jobs?per_page=100"]["jobs"]
        for key, value in (("head_sha", B_OLD), ("head_branch", "other"),
                           ("path", ".github/workflows/other.yml"),
                           ("pull_requests", [{"number": 12, "head": {"sha": B_NEW}}])):
            with self.subTest(key=key), patch.dict(run, {key: value}):
                with self.assertRaisesRegex(ValueError, "no successful tools ci.yml"):
                    installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")
        jobs[1]["steps"][0]["conclusion"] = "skipped"
        with self.assertRaisesRegex(ValueError, "no successful tools ci.yml"):
            installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")
        jobs[1]["steps"][0]["conclusion"] = "success"
        with patch.dict(run, {"event": "push", "pull_requests": []}):
            installer.verify_adopted_source(self.b_new, A_PIN, self.a, "pull_request")

    def test_legacy_stable_and_dev_and_pinned_digest_and_source(self):
        installer.verify_adopted_source(self.legacy)
        self.add_tag("v0.2.0", OLD)
        self.add_ancestry(OLD, "main")
        installer.verify_adopted_source({"version": "v0.2.0", "sha256": DIGEST})
        self.assertEqual(installer.parse_pin(json.dumps(self.legacy | {"workflow_sha": DEV})),
                         self.legacy | {"workflow_sha": DEV})
        no_source = {key: value for key, value in self.a.items() if key != "source_sha"}
        with self.assertRaisesRegex(ValueError, "full source_sha"):
            installer.verify_adopted_source(no_source)
        with self.assertRaisesRegex(ValueError, "checksum"):
            installer.verify_adopted_source(self.a | {"sha256": "e" * 64}, ROOT_PIN, self.legacy, "pull_request")
        with self.assertRaisesRegex(ValueError, "full source SHA"):
            installer.verify_adopted_source(self.a | {"source_sha": A[:12] + "f" * 28},
                                            ROOT_PIN, self.legacy, "pull_request")

    def test_print_source_uses_the_repository_pin(self):
        self.add_tag("v0.2.0", OLD)
        self.add_ancestry(OLD, "main")
        for lock, expected in ((self.a, A), (self.legacy, OLD), ({"version": "v0.2.0", "sha256": DIGEST}, OLD)):
            with self.subTest(version=lock["version"]), patch.object(installer, "read_pin", return_value=lock), \
                    patch.object(sys, "argv", ["install-tools.py", "--print-source"]), \
                    patch("sys.stdout", new_callable=io.StringIO) as out, patch("sys.stderr", new_callable=io.StringIO):
                installer.main()
                self.assertEqual(out.getvalue(), expected + "\n")

    def test_legacy_parse_and_malformed_previous_pin(self):
        self.assertEqual(installer.parse_pin(json.dumps(self.legacy)), self.legacy)
        for previous_pin in (None, 0, "a" * 39, "A" * 40, "g" * 40):
            with self.subTest(previous_pin=previous_pin), self.assertRaisesRegex(ValueError, "invalid tools release pin"):
                installer.parse_pin(json.dumps(self.legacy | {"previous_pin": previous_pin}))
        duplicate = json.dumps(self.legacy | {"previous_pin": ROOT_PIN})[:-1] + f', "previous_pin":"{A_PIN}"}}'
        with self.assertRaisesRegex(ValueError, "duplicate field"):
            installer.parse_pin(duplicate)


class Installation(unittest.TestCase):
    workspaces = ("lean-inspector", "lean-inspector-reg", "lean-inspector-interface")

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name) / "checkout"
        self.root.mkdir()
        self.cache = self.root / "build/tools-releases"
        self.other = Path(directory.name) / "unrelated"
        self.other.mkdir()
        self.archive = Path(directory.name) / "tools.tar.gz"
        self.payload = {"tools/Makefile": b"fixture makefile\n"}
        for workspace in self.workspaces:
            config = "lakefile.lean" if workspace == "lean-inspector" else "lakefile.toml"
            self.payload[f"tools/{workspace}/{config}"] = b"fixture config\n"
            self.payload[f"tools/{workspace}/lake-manifest.json"] = b'{"version":"1.3.0","packages":[]}\n'
        with tarfile.open(self.archive, "w:gz") as archive:
            for name, content in self.payload.items():
                entry = tarfile.TarInfo(name)
                entry.size = len(content)
                archive.addfile(entry, io.BytesIO(content))
        self.pin = {"version": "v0.1.0", "sha256": installer.digest(self.archive)}
        pin_path = self.root / installer.PIN
        pin_path.parent.mkdir()
        pin_path.write_text(json.dumps(self.pin))

    def run_installer(self, *args, fetch=None):
        if fetch is None:
            fetch = Mock(side_effect=AssertionError("unexpected download"))
        with (patch.object(installer, "ROOT", self.root), patch.object(installer, "CACHE", self.cache),
              patch.object(sys, "argv", ["install-tools.py", "--archive-only", *args]),
              patch.object(installer.subprocess, "check_output", return_value=b"") as commands,
              patch.object(installer, "urlopen", fetch),
              chdir(self.other)):
            installer.main()
        commands.assert_called_once_with(["git", "-C", self.root, "ls-files", "--", "tools"])

    def assert_release_bytes(self):
        for name, content in self.payload.items():
            self.assertEqual((self.root / name).read_bytes(), content)
        self.assertEqual((self.root / "tools" / installer.STAMP).read_text(), self.pin["sha256"] + "\n")

    def expired_redirect(self):
        return HTTPError(SIGNED_FIXTURE_URL, 618, "jwt:expired", {}, io.BytesIO())

    def handshake_timeout(self):
        return URLError(TimeoutError("_ssl.c:984: The handshake operation timed out"))

    def assert_release_requests(self, fetch, version, count):
        url = f"{installer.RELEASES}/{version}/trureturing-tools.tar.gz"
        requests = [invocation.args[0] for invocation in fetch.call_args_list]
        self.assertEqual(len(requests), count)
        self.assertEqual(requests[0].full_url, url)
        self.assertIsNone(requests[0].get_header("Cache-control"))
        for request in requests[1:]:
            self.assertRegex(request.full_url, rf"^{re.escape(url)}\?retry=[0-9a-f]+$")
            self.assertEqual(request.get_header("Cache-control"), "no-cache")
        self.assertEqual(len({request.full_url for request in requests}), count)

    def prepare_upgrade(self):
        self.run_installer("--archive", str(self.archive))
        version = "v0.1.1"
        (self.root / installer.PIN).write_text(json.dumps({"version": version, "sha256": DIGEST}))
        return version

    def assert_previous_release_preserved(self):
        previous = self.cache / (self.pin["sha256"] + ".tar.gz")
        self.assertEqual(set(self.cache.iterdir()), {self.cache / "install.lock", previous})
        self.assertEqual(previous.read_bytes(), self.archive.read_bytes())
        self.assert_release_bytes()

    def test_expired_redirect_retries_the_pinned_url_and_installs(self):
        expired = self.expired_redirect()
        fetch = Mock(side_effect=[expired, io.BytesIO(self.archive.read_bytes())])
        self.run_installer(fetch=fetch)
        self.assert_release_requests(fetch, self.pin["version"], 2)
        self.assertTrue(expired.fp.closed)
        cached = self.cache / (self.pin["sha256"] + ".tar.gz")
        self.assertEqual(cached.read_bytes(), self.archive.read_bytes())
        self.assert_release_bytes()

    def test_repeated_expiry_preserves_the_previous_release(self):
        version = self.prepare_upgrade()
        fetch = Mock(side_effect=[self.expired_redirect() for _ in range(3)])
        with self.assertRaisesRegex(OSError, r"HTTP Error 618.*after 3 attempts"):
            self.run_installer(fetch=fetch)
        self.assert_release_requests(fetch, version, 3)
        self.assert_previous_release_preserved()

    def test_open_timeout_retries_the_pinned_url_and_installs(self):
        fetch = Mock(side_effect=[self.handshake_timeout(), TimeoutError("response timed out"),
                                  io.BytesIO(self.archive.read_bytes())])
        self.run_installer(fetch=fetch)
        self.assert_release_requests(fetch, self.pin["version"], 3)
        self.assert_release_bytes()

    def test_repeated_open_timeouts_preserve_the_previous_release(self):
        version = self.prepare_upgrade()
        errors = [self.handshake_timeout() for _ in range(3)]
        fetch = Mock(side_effect=errors)
        with self.assertRaises(URLError) as failure:
            self.run_installer(fetch=fetch)
        self.assertIs(failure.exception, errors[-1])
        self.assert_release_requests(fetch, version, 3)
        self.assert_previous_release_preserved()

    def test_archive_after_retry_must_match_the_pinned_digest(self):
        for error in (self.expired_redirect(), self.handshake_timeout()):
            with self.subTest(error=error), patch.object(installer, "unpack") as unpack:
                fetch = Mock(side_effect=[error, io.BytesIO(b"unexpected payload")])
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    self.run_installer(fetch=fetch)
                self.assert_release_requests(fetch, self.pin["version"], 2)
                unpack.assert_not_called()
                self.assertEqual(list(self.cache.iterdir()), [self.cache / "install.lock"])
                self.assertFalse((self.root / "tools").exists())

    def test_other_download_errors_fail_without_retry(self):
        for error, message in (
            (HTTPError(SIGNED_FIXTURE_URL, 503, f"Unavailable: {SIGNED_FIXTURE_URL}", {}, None),
             f"HTTP Error 503 for tools {self.pin['version']}"),
            (URLError("fixture network failure"), "<urlopen error fixture network failure>"),
        ):
            with self.subTest(message=message):
                fetch = Mock(side_effect=error)
                with self.assertRaises(OSError) as failure:
                    self.run_installer(fetch=fetch)
                self.assertEqual(str(failure.exception), message)
                self.assert_release_requests(fetch, self.pin["version"], 1)
        self.assertEqual(list(self.cache.iterdir()), [self.cache / "install.lock"])
        self.assertFalse((self.root / "tools").exists())

    def test_interrupted_transfer_preserves_the_previous_release(self):
        version = self.prepare_upgrade()
        for error in (OSError("fixture transfer failure"), TimeoutError("fixture read timed out")):
            with self.subTest(error=error):
                response = Mock()
                response.read.side_effect = [b"partial download", error]
                fetch = Mock(return_value=nullcontext(response))
                with self.assertRaises(OSError) as failure:
                    self.run_installer(fetch=fetch)
                self.assertIs(failure.exception, error)
                self.assert_release_requests(fetch, version, 1)
                self.assert_previous_release_preserved()

    @unittest.skipUnless(os.environ.get("REG_WORKSPACE_TEST_CONFIG_DIR"), "requires the Reg workspace release")
    def test_direct_install_uses_the_pinned_owner_on_full_and_sparse_sources(self):
        host = Path(__file__).resolve().parents[2]
        config = os.environ["REG_WORKSPACE_TEST_CONFIG_DIR"]
        script = self.root / ".github/scripts/install-tools.py"
        script.parent.mkdir(parents=True)
        script.write_bytes(Path(installer.__file__).read_bytes())
        subprocess.run(["git", "init", "-q", self.root], check=True)

        def install(*args, check=True, controller=config):
            env = os.environ.copy()
            env.pop("TRURETURING_REG_CONFIG_DIR", None)
            trusted = env.get("MISE_TRUSTED_CONFIG_PATHS", "")
            env["MISE_TRUSTED_CONFIG_PATHS"] = os.pathsep.join(
                [trusted, str(self.root), str(config)])
            if controller is not None:
                env["TRURETURING_REG_CONFIG_DIR"] = str(controller)
            return subprocess.run([sys.executable, "-I", "-B", script, *args], cwd=self.other,
                                  env=env, capture_output=True, text=True, check=check)

        def override(workspace):
            return self.root / "tools" / workspace / ".lake/package-overrides.json"

        marker = self.root / ".config/mise/conf.d/reg-interface.toml"
        marker.parent.mkdir(parents=True)
        marker.write_bytes((host / ".config/mise/conf.d/reg-interface.toml").read_bytes())
        (marker.parent / "reg-workspace.toml").write_bytes((Path(config) / "reg-workspace.toml").read_bytes())
        reg = self.root / "Reg"
        reg.mkdir()
        for path in ("lake-manifest.json", "lakefile.toml"):
            (reg / path).write_bytes((host / "Reg" / path).read_bytes())
        manifest = self.root / "lake-manifest.json"
        manifest.write_bytes((host / "lake-manifest.json").read_bytes())
        # Explicit controller inputs must not fall back to the source pin.
        missing = self.other / "missing"
        incomplete = self.other / "incomplete"
        incomplete.mkdir()
        (incomplete / "reg-interface.toml").write_bytes(marker.read_bytes())
        for controller in (missing, incomplete):
            rejected = install("--archive", str(self.archive), check=False, controller=controller)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("missing required Reg workspace pin", rejected.stderr)
            self.assertFalse((self.root / "tools").exists())

        lock = reg / "lakefile.toml"
        original = lock.read_text()
        lock.write_text(original.replace("reg-interface", "wrong-directory"))
        rejected = install("--archive", str(self.archive), check=False)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn("trureturing-reg-workspace", rejected.stderr)
        self.assertFalse((self.root / "tools").exists())
        inode = (self.cache / "install.lock").stat().st_ino
        lock.write_text(original)
        stale = self.root / ".lake/build/lib/lean/OmegaMath.olean"
        stale.parent.mkdir(parents=True, exist_ok=True)
        stale.write_bytes(b"obsolete host import")
        trace = stale.with_suffix(".trace")
        trace.write_bytes(b"obsolete trace")

        install()
        self.assertFalse(stale.exists())
        self.assertFalse(trace.exists())
        for workspace, expected in zip(self.workspaces, (
            {"omegamath", "leanInspectorInterface"}, {"omegamath", "leanInspectorInterface"}, {"omegamath"}
        )):
            packages = json.loads(override(workspace).read_bytes())["packages"]
            self.assertEqual({entry["name"] for entry in packages}, expected)
        self.assertFalse((self.root / ".lake/packages").exists())
        self.assert_release_bytes()

        stamp = self.root / "tools" / installer.STAMP
        stamp_inode = stamp.stat().st_ino
        override(self.workspaces[0]).write_text("{}")
        build = override(self.workspaces[0]).parent / "existing-build"
        build.write_bytes(b"saved compiler output")
        install(controller=None)
        self.assertEqual(build.read_bytes(), b"saved compiler output")
        self.assertEqual((self.cache / "install.lock").stat().st_ino, inode)
        self.assertEqual(stamp.stat().st_ino, stamp_inode)
        self.assertEqual(
            {entry["name"] for entry in json.loads(override(self.workspaces[0]).read_bytes())["packages"]},
            {"omegamath", "leanInspectorInterface"},
        )

        # Cone-sparse source retains its root manifest and uses a declared
        # controller owner, even without the Reg configuration and subtree.
        marker.unlink()
        (marker.parent / "reg-workspace.toml").unlink()
        for path in reg.iterdir():
            path.unlink()
        reg.rmdir()
        install()
        for workspace in self.workspaces:
            packages = json.loads(override(workspace).read_bytes())["packages"]
            self.assertEqual([entry["name"] for entry in packages], ["omegamath"])
        before = [override(workspace).read_bytes() for workspace in self.workspaces]
        # The archive-only bootstrap has no manifest and requires no owner.
        manifest.unlink()
        install("--archive-only", controller=missing)
        self.assertEqual([override(workspace).read_bytes() for workspace in self.workspaces], before)
        self.assertEqual(stamp.stat().st_ino, stamp_inode)

        # On a source without Omega or the registered Reg interface, obsolete
        # overrides disappear on active preparation without reinstalling.
        manifest.write_text(json.dumps({"version": "1.3.0", "packages": []}))
        install()
        self.assertTrue(all(not override(workspace).exists() for workspace in self.workspaces))
        self.assertEqual(stamp.stat().st_ino, stamp_inode)

    def test_reinstall_preserves_the_inspectors_live_report_workspace(self):
        self.run_installer("--archive", str(self.archive))
        tools = self.root / "tools"
        with tempfile.TemporaryDirectory(prefix=".report-workspace-", dir=tools) as directory:
            view = Path(directory)
            manifest = tools / "lean-inspector-reg/lake-manifest.json"
            (view / manifest.name).symlink_to(manifest)
            extra = tools / "local-notes"
            extra.write_text("local")
            self.run_installer()
            self.assertTrue((view / manifest.name).samefile(manifest))
            saved, = self.cache.glob("previous-*/tools/local-notes")
            self.assertEqual(saved.read_text(), "local")

    def test_cache_revision_without_a_pin_never_requests_an_archive(self):
        with (patch.object(installer, "ROOT", self.root), patch.object(installer, "CACHE", self.cache),
              patch.object(sys, "argv", ["install-tools.py", "--cache-revision", OLD]),
              patch.object(installer.subprocess, "check_output", side_effect=[
                  (ROOT_PIN + "\n").encode(), b"",
              ]), patch.object(installer, "cached_archive") as fetch, chdir(self.other)):
            installer.main()
        fetch.assert_not_called()
        self.assertFalse((self.root / "tools").exists())

    def test_cache_revision_only_caches_the_historical_release(self):
        with (patch.object(installer, "ROOT", self.root), patch.object(installer, "CACHE", self.cache),
              patch.object(sys, "argv", ["install-tools.py", "--cache-revision", OLD, "--archive", str(self.archive)]),
              patch.object(installer.subprocess, "check_output", side_effect=[
                  (ROOT_PIN + "\n").encode(),
                  f"100644 blob {A_PIN}\t{installer.PIN}\n".encode(),
                  json.dumps(self.pin).encode(),
              ]) as commands, chdir(self.other)):
            installer.main()
        self.assertEqual(commands.call_args_list, [
            call(["git", "-C", self.root, "rev-parse", "--verify", "--end-of-options", OLD + "^{tree}"]),
            call(["git", "-C", self.root, "ls-tree", "--full-tree", ROOT_PIN, "--", installer.PIN]),
            call(["git", "-C", self.root, "cat-file", "blob", A_PIN]),
        ])
        self.assertFalse((self.root / "tools").exists())
        self.assertEqual(installer.digest(self.cache / (self.pin["sha256"] + ".tar.gz")), self.pin["sha256"])

    def test_failed_archive_activation_preserves_previous_install(self):
        self.run_installer("--archive", str(self.archive))
        target = self.root / "tools"
        # Force a staged upgrade and fail only the activation rename.
        program = target / "Makefile"
        program.write_text("local edit")
        original_rename = Path.rename

        def reject_activation(path, destination):
            if destination == target and path.name == "tools" and path.parent.parent == self.cache and not path.parent.name.startswith("previous-"):
                raise OSError("fixture activation failure")
            return original_rename(path, destination)

        with patch.object(Path, "rename", reject_activation):
            with self.assertRaisesRegex(OSError, "fixture activation failure"):
                self.run_installer()
        self.assertEqual(program.read_text(), "local edit")
        self.assertEqual((target / installer.STAMP).read_text(), self.pin["sha256"] + "\n")


class ConsumerGit(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.repo = Path(directory.name)
        self.git("init", "-b", "dev")
        self.git("config", "user.email", "test@example.invalid")
        self.git("config", "user.name", "Test")
        self.lock = self.repo / installer.PIN
        self.lock.parent.mkdir()
        (self.repo / ".gitattributes").write_bytes((installer.ROOT / ".gitattributes").read_bytes())
        self.before_pin = self.commit()
        self.original_pin = {"version": "v0.1.0", "sha256": DIGEST}
        self.original = self.commit(self.original_pin)
        self.baseline = self.blob(self.original)
        self.a = self.original_pin | {"version": "v0.1.1", "previous_pin": self.baseline}
        self.b = self.original_pin | {"sha256": "b" * 64, "previous_pin": self.baseline}

    def git(self, *args, check=True):
        return subprocess.run(["git", "-C", self.repo, *args], capture_output=True, text=True, check=check)

    def commit(self, lock=None):
        if lock is not None:
            self.lock.write_text(json.dumps(lock, indent=2) + "\n")
        self.git("add", "-A")
        self.git("commit", "--allow-empty", "-m", "Fixture")
        return self.git("rev-parse", "HEAD").stdout.strip()

    def blob(self, commit):
        entry = self.git("ls-tree", commit, "--", installer.PIN).stdout
        return entry.split()[2] if entry else None

    def checkout(self, commit):
        self.git("switch", "--detach", commit)

    def merge(self, ref, *, check=True):
        return self.git("merge", "--no-ff", "-m", "Fixture merge", ref, check=check)

    def api(self, repo, endpoint, **kwargs):
        if endpoint.startswith("compare/"):
            self.assertEqual(kwargs, {"paginate": True})
            base, head = endpoint.split("/")[1].split("?")[0].split("...")
            commits = self.git("rev-list", f"{base}..{head}").stdout.splitlines()
            count = len(commits)
            return [{"base_commit": {"sha": base}, "ahead_by": count,
                     "commits": [{"sha": commit} for commit in page]}
                    for page in (commits[:1], commits[1:]) if page] or [
                        {"base_commit": {"sha": base}, "ahead_by": 0, "commits": []}
                    ]
        if endpoint == "git/ref/heads/dev":
            return {"object": {"sha": self.dev}}
        if endpoint == f"contents/{installer.PIN}?ref={self.dev}":
            return {"sha": self.blob(self.dev)}
        self.fail(f"unexpected API call {repo}/{endpoint}")

    def graphql(self, *args):
        def commit_node(commit):
            tree = self.git("rev-parse", f"{commit}^{{tree}}").stdout.strip()
            return {"oid": commit, "tree": {"oid": tree}}

        query = args[-1]
        objects = {}
        for key, oid in re.findall(r'(o\d+):object\(oid:"([0-9a-f]{40})"\)', query):
            if "... on Commit" in query:
                parents = self.git("show", "-s", "--format=%P", oid).stdout.split()
                objects[key] = commit_node(oid) | {
                    "parents": {"nodes": [commit_node(parent) for parent in parents],
                                "totalCount": len(parents), "pageInfo": {"hasNextPage": False}},
                }
            elif "... on Tree" in query:
                entries = []
                for record in self.git("ls-tree", "-z", oid).stdout.split("\0")[:-1]:
                    fields, name = record.split("\t", 1)
                    mode, _, target = fields.split()
                    entries.append({"nameRaw": base64.b64encode(name.encode()).decode(),
                                    "mode": int(mode, 8), "oid": target})
                objects[key] = {"oid": oid, "entries": entries}
            else:
                self.fail("unexpected GraphQL object selection")
        self.assertTrue(objects)
        return {"data": {"repository": objects}}

    def verify(self, *, event="pull_request", checkout=None, graphql=None):
        with (patch.object(installer, "ROOT", checkout or self.repo),
              patch.object(installer, "api", side_effect=self.api),
              patch.object(installer, "github", side_effect=graphql or self.graphql),
              patch.object(installer, "verify_adopted_source") as source):
            installer.verify_adoption(event, installer.CONSUMER)
            return source

    def test_parallel_disjoint_edits_conflict_as_one_lock_after_both_pass(self):
        a = self.commit(self.a)
        self.checkout(self.original)
        b = self.commit(self.b)
        self.dev = self.original
        for branch in (a, b):
            self.checkout(self.original)
            self.merge(branch)
            self.verify().assert_called_once()
        self.checkout(a)
        merge = self.merge(b, check=False)
        self.assertEqual(merge.returncode, 1, merge.stderr)
        self.assertIn(f"Cannot merge binary files: {installer.PIN}", merge.stdout + merge.stderr)

    def test_clean_stacked_merge_would_reuse_stale_approval(self):
        a = self.commit(self.a)
        # The side parent carries the third pin, so a first-parent scan misses it.
        self.checkout(self.original)
        self.commit(self.b)
        self.git("merge", "--no-ff", "-s", "ours", "-m", "Fixture side merge", a)
        b = self.git("rev-parse", "HEAD").stdout.strip()
        self.checkout(self.original)
        self.dev = self.original
        self.merge(b)
        with self.assertRaisesRegex(ValueError, "intermediate pin edits"):
            self.verify()
        self.git("branch", "tested-merge")
        with tempfile.TemporaryDirectory() as path:
            self.git("clone", "--depth=2", "--branch=tested-merge", self.repo.as_uri(), path)
            shallow = Path(path)
            with patch.object(installer, "ROOT", shallow):
                self.assertNotIn(a, installer.git("rev-list", "HEAD").decode().split())
            with self.assertRaisesRegex(ValueError, "intermediate pin edits"):
                self.verify(checkout=shallow)
        # After A lands as a merge commit, Git takes A as the merge base.
        # Even with -merge, it now merges B cleanly.
        self.checkout(self.original)
        self.merge(a)
        self.dev = self.git("rev-parse", "HEAD").stdout.strip()
        self.assertEqual(self.git("merge-base", self.dev, b).stdout.strip(), a)
        self.merge(b)
        with self.assertRaisesRegex(ValueError, "previous_pin must match"):
            self.verify()
        self.checkout(self.dev)
        refreshed = self.commit(self.b | {"previous_pin": self.blob(self.dev)})
        self.checkout(self.dev)
        self.merge(refreshed)
        self.verify().assert_called_once()
        self.verify().assert_called_once()

    def test_pin_neutral_head_with_intermediate_change_is_rejected(self):
        a = self.commit(self.a)
        b = self.commit(self.original_pin)
        self.checkout(self.original)
        self.dev = self.original
        self.merge(b)
        with self.assertRaisesRegex(ValueError, "intermediate pin edits"):
            self.verify()
        self.checkout(self.original)
        self.merge(a)
        self.merge(b)
        self.assertEqual(self.blob("HEAD"), self.baseline)

    def test_rollback_has_new_generation_and_stale_consumer_conflicts(self):
        a = self.commit(self.a)
        rollback = self.commit(self.original_pin | {"previous_pin": self.blob(a)})
        self.assertNotEqual(self.blob(rollback), self.baseline)
        self.dev = a
        self.checkout(a)
        self.merge(rollback)
        self.verify().assert_called_once()
        self.checkout(self.original)
        stale = self.commit(self.b)
        self.checkout(rollback)
        self.assertEqual(self.merge(stale, check=False).returncode, 1)

    def test_unrelated_updates_preserve_eligibility_and_pin(self):
        a = self.commit(self.a)
        self.checkout(self.original)
        (self.repo / "unrelated").write_text("change")
        unrelated = self.commit()
        self.dev = unrelated
        self.merge(a)
        self.verify().assert_called_once()
        self.checkout(a)
        self.dev = a
        self.merge(unrelated)
        self.verify().assert_not_called()

    def test_content_pr_can_merge_dev_across_a_tools_adoption(self):
        adopted = self.commit(self.a)
        next_adoption = self.commit(self.b | {"previous_pin": self.blob(adopted)})
        self.checkout(self.original)
        (self.repo / "content").write_text("content before adoption")
        self.commit()
        self.merge(adopted)
        (self.repo / "content").write_text("content after adoption")
        content = self.commit()
        self.checkout(next_adoption)
        self.dev = next_adoption
        self.merge(content)
        self.verify().assert_not_called()

    def test_content_pr_can_inherit_absence_before_merging_the_first_pin(self):
        self.checkout(self.before_pin)
        self.lock.parent.mkdir()
        (self.lock.parent / "notes.文").write_text("branch started before tools were pinned")
        (self.lock.parent / "notes").mkdir()
        (self.lock.parent / "notes" / "content").touch()
        self.commit()
        self.commit()
        self.commit()
        self.merge(self.original)
        refreshed = self.git("rev-parse", "HEAD").stdout.strip()
        self.checkout(self.original)
        self.merge(refreshed)
        self.verify().assert_not_called()

    def test_history_rejects_incomplete_or_mismatched_git_objects(self):
        first = self.commit()
        head = self.commit()
        tree = self.git("rev-parse", f"{head}:Meta").stdout.strip()
        self.checkout(self.original)
        self.merge(head)

        def corrupt(query, field, value):
            def response(*args):
                result = self.graphql(*args)
                if query == "errors" and "... on Commit" in args[-1]:
                    result["errors"] = [{"type": "NOT_FOUND"}]
                for key, obj in result["data"]["repository"].items():
                    if query == "tree" and obj["oid"] == tree:
                        if field == "entries" and value == "duplicate":
                            obj["entries"].append(obj["entries"][0])
                        else:
                            obj[field] = value
                    if query == "parents" and obj["oid"] == head:
                        obj["parents"][field] = value
                    if query == "commit" and obj["oid"] == first:
                        result["data"]["repository"][key] = value
                return result
            return response

        for query, field, value, message in (
            ("errors", "", None, "could not inspect"),
            ("commit", "", None, "missing or mismatched"),
            ("parents", "nodes", [], "incomplete consumer parents"),
            ("parents", "pageInfo", {"hasNextPage": True}, "incomplete consumer parents"),
            ("parents", "nodes", [{"oid": first, "tree": {"oid": tree}}], "inconsistent consumer commit tree"),
            ("tree", "oid", ROOT_PIN, "missing or mismatched"),
            ("tree", "entries", None, "missing entries"),
            ("tree", "entries", [], "incomplete or inconsistent entries"),
            ("tree", "entries", "duplicate", "malformed entries"),
        ):
            with self.subTest(query=query, field=field, value=value), self.assertRaisesRegex(ValueError, message):
                self.verify(graphql=corrupt(query, field, value))

    def test_history_rejects_nonregular_pin(self):
        self.lock.unlink()
        self.lock.symlink_to("other.json")
        self.commit()
        self.lock.unlink()
        candidate = self.commit(self.original_pin)
        self.checkout(self.original)
        self.merge(candidate)
        with self.assertRaisesRegex(ValueError, "must be a regular file"):
            self.verify()

    def test_missing_wrong_and_stale_predecessors_are_rejected(self):
        for edited in (self.original_pin | {"version": "v0.1.2"}, self.a | {"previous_pin": ROOT_PIN}):
            self.checkout(self.original)
            candidate = self.commit(edited)
            self.checkout(self.original)
            self.dev = self.original
            self.merge(candidate)
            with self.assertRaisesRegex(ValueError, "previous_pin must match"):
                self.verify()
            with self.assertRaisesRegex(ValueError, "previous_pin must match"):
                self.verify(event="push")
        self.checkout(self.original)
        candidate = self.commit(self.b)
        self.checkout(self.original)
        newer = self.commit(self.a)
        self.dev = newer
        self.checkout(self.original)
        self.merge(candidate)
        with self.assertRaisesRegex(ValueError, "consumer dev changed"):
            self.verify()

    def test_missing_intermediate_pin_and_truncated_compare_are_rejected(self):
        self.lock.unlink()
        self.commit()
        candidate = self.commit(self.b)
        self.checkout(self.original)
        self.dev = self.original
        self.merge(candidate)
        with self.assertRaisesRegex(ValueError, "intermediate pin edits"):
            self.verify()
        with patch.object(installer, "api", return_value=[
            {"base_commit": {"sha": self.original}, "ahead_by": 2, "commits": [{"sha": candidate}]},
        ]):
            with self.assertRaisesRegex(ValueError, "incomplete consumer PR commit range"):
                installer.pr_only_commits(installer.CONSUMER, self.original, candidate)


if __name__ == "__main__":
    unittest.main()
