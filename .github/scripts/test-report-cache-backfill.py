"""Exercise protected report cache backfill after compiler interruption."""

from functools import partial
from importlib import import_module
import hashlib
from http.client import RemoteDisconnected
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import MagicMock, patch
from urllib.error import HTTPError

import report_cache_backfill as job
from lean_module_cache import shard_fingerprint


class ReportCheckoutTests(unittest.TestCase):
    def test_seed_selects_the_pinned_publisher_or_the_archive(self):
        import lean_module_cache
        scripts = Path(__file__).resolve().parent
        readers = Path(lean_module_cache.__file__).resolve().parent
        env = dict(os.environ, PYTHONPATH=os.pathsep.join(map(str, (scripts, readers))))
        command = "import restore_report_progress as seed; print(seed.checkout_targets.__module__)"
        for publisher, expected in (("/publisher", "report_progress_units"), ("", "lean_module_cache")):
            with self.subTest(publisher=publisher):
                env["TRURETURING_REPORT_TARGETS"] = publisher
                result = subprocess.check_output([sys.executable, "-B", "-c", command], env=env, text=True)
                self.assertEqual(result.strip(), expected)

    def test_content_delta_passes_the_same_compiler_base_to_diff_and_scribe(self):
        base = "b" * 40
        plan = dict(source="a" * 40, base_version="lean-modules-" + base)
        paths = b"Blueprint/Updated path.md\0D5/Changed.lean\0Golden/Frozen/state/D5/Owner.lean.json\0"
        with tempfile.TemporaryDirectory() as directory, patch.dict(os.environ, TRURETURING_REPORT_SCRIBE="/bin/scribe"):
            root = Path(directory)
            def output(args, *, cwd):
                self.assertEqual(cwd, root)
                if args[:2] == ["git", "diff"]:
                    self.assertEqual(args[5:], [base, plan["source"], "--", "Blueprint", "D5", "Reg", "Golden"])
                    return paths
                self.assertEqual(args[:4], ["/bin/scribe", "lean-inputs", "--affected", "--paths-from"])
                self.assertEqual(Path(args[4]).read_bytes(), paths)
                self.assertEqual(args[5:], ["--base", base])
                return b'{"targets":["D5.Changed","D5.Owner"]}'
            with patch.object(subprocess, "run") as run, patch.object(subprocess, "check_output", side_effect=output):
                run.return_value.returncode = 0
                self.assertEqual(job.history.content_roots(root, plan), {"D5.Changed", "D5.Owner"})
                self.assertEqual(run.call_count, 1)

    def test_scribe_failure_does_not_retry_without_the_base(self):
        plan = dict(source="a" * 40, base_version="lean-modules-" + "b" * 40)
        paths = b"Golden/Frozen/state/D5/Owner.lean.json\0"
        failure = subprocess.CalledProcessError(1, "/bin/scribe")
        with (tempfile.TemporaryDirectory() as directory,
              patch.dict(os.environ, TRURETURING_REPORT_SCRIBE="/bin/scribe"),
              patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0)),
              patch.object(subprocess, "check_output", side_effect=[paths, failure]) as output):
            with self.assertRaises(subprocess.CalledProcessError):
                job.history.content_roots(Path(directory), plan)
            self.assertEqual(output.call_count, 2)

    def test_empty_delta_skips_scribe_and_missing_pin_stops_changed_delta(self):
        plan = dict(source="a" * 40, base_version="lean-modules-" + "b" * 40)
        with (tempfile.TemporaryDirectory() as directory,
              patch.dict(os.environ, TRURETURING_REPORT_SCRIBE=""),
              patch.object(subprocess, "run") as run,
              patch.object(subprocess, "check_output", side_effect=[b"", b"D5/Changed.lean\0"])):
            run.return_value.returncode = 0
            root = Path(directory)
            self.assertEqual(job.history.content_roots(root, plan), set())
            with self.assertRaisesRegex(ValueError, "pinned Scribe"):
                job.history.content_roots(root, plan)

    def test_pinned_inspector_and_scoped_report_targets(self):
        units = job.progress.report_units
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            module = "tools/lean-inspector/Inspector.lean"
            compiler = {"Inspector": dict(key="a" * 64, deps=[])}
            projected = {"Inspector": dict(key="b" * 64, deps=[], compiler_input="a" * 64, report_inputs=["Inspector"])}
            utility = {"claimModule": "Inspector"}
            def run(args, *, cwd, env=None):
                self.assertEqual(cwd, root)
                if args == ["/reader", "compiler-source-keys"]:
                    self.assertEqual(env["TRURETURING_CACHE_RUNTIME_HOST"], str(root.resolve()))
                    self.assertEqual(env["TRURETURING_CACHE_RUNTIME_FILES"], module)
                    return json.dumps(dict(targets=compiler, modules={"Inspector": dict(
                        package="leanInspector", source=module, build="producer")}))
                self.assertEqual(args[:2], ["/reader", "checkout-report-targets"])
                self.assertEqual(json.loads(args[2].read_bytes()), dict(targets=compiler, requested=["Inspector"],
                                 restore_only=True, scope_roots=["Inspector"]))
                return json.dumps(dict(targets=projected, reported={"Inspector": module},
                                       utilities={module: utility}, scope_roots=["Inspector", "Extra"]))
            with (patch.dict(os.environ, TRURETURING_REPORT_TARGETS="/reader"),
                  patch.object(units.lean_module_cache, "__file__", root / "tools/scripts/worktree/lean_module_cache.py"),
                  patch.object(units, "archive_targets", side_effect=AssertionError("unexpected archive reader")),
                  patch.object(subprocess, "check_output", side_effect=run)):
                roots = {"Inspector"}
                with self.assertRaises(FileNotFoundError):
                    job.progress.checkout_targets(root, kind="report")
                (root / "runtime-files.txt").write_text(module)
                modules, targets = job.progress.checkout_targets(root, kind="report", requested=["Inspector"],
                                                                 scope_roots=roots, restore_only=True)
                self.assertEqual(targets, projected)
                self.assertEqual(modules["Inspector"].source, Path(module))
                self.assertEqual(modules["Inspector"].report_utility, utility)
                self.assertEqual(roots, {"Inspector", "Extra"})


class BackfillTests(unittest.TestCase):
    def setUp(self):
        self.root = Path("/checkout")
        self.source = "a" * 40
        self.version = "lean-modules-" + self.source + "-report"
        self.enterContext(patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"))
        self.publisher = self.enterContext(patch.object(job.progress, "publisher"))
        self.enterContext(patch.object(job.progress, "checkout", return_value=self.source))
        self.remote = self.enterContext(patch.object(job.progress, "Remote")).return_value
        self.remote.version.return_value = self.version
        self.layouts = {}
        self.remote.publication_layout.side_effect = lambda _, name: self.layouts.get(name)
        self.selection = self.enterContext(patch.object(job.progress, "checkout_targets"))
        self.verify = self.enterContext(patch.object(job, "verified_reports"))
        self.migrate = self.enterContext(patch.object(job, "migrate_legacy_reports"))

    def test_older_source_recovery_preserves_the_newer_shared_catalog_and_is_idempotent(self):
        self.enterContext(patch("restore_report_progress.report_fingerprint", partial(shard_fingerprint, kind="report")))
        units = job.progress.report_units
        older, newer = self.source, "d" * 40
        mathlib = "c" * 40
        targets = {n: dict(key=job.progress.digest(n), report_inputs=[n]) for n in ("D5.New", "D5.Old")}
        blob = {}
        requests = []
        def put(root, bridge, op, identity, source, path, sha, size, directory):
            blob[identity] = (source, path.read_bytes())
            return True
        def get(root, bridge, op, identities, directory, source=None):
            identity, = identities
            requests.append((identity, source))
            if identity not in blob or source and blob[identity][0] != source:
                return {}
            origin, data = blob[identity]
            (directory / (identity + ".tar.gz")).write_bytes(data)
            return {identity: dict(source=origin, sha256=hashlib.sha256(data).hexdigest())}
        def publish(source, name, state):
            key = job.progress.digest(name)
            row = units.unit_row(key, [key, key, 3], mathlib, targets, [name])
            return units.publish_catalog(self.root, "bridge", source, mathlib, {key: row}, targets,
                                         present={row["id"]}, fact_keys={}, planned={key: {"members": [name]}}, state=state)
        self.enterContext(patch.object(units, "read_entries", side_effect=get))
        writes = self.enterContext(patch.object(units, "write_entry", side_effect=put))
        self.assertTrue(publish(newer, "D5.New", {}))
        # A new publisher already has a catalog while the previous source is still the Release marker.
        self.remote.marker_source.return_value = older
        self.remote.api.return_value = {"merge_base_commit": {"sha": older}}
        state = job.recovery_catalog(self.root, "bridge", older, self.remote, mathlib)
        self.assertTrue(state["source_only"])
        self.assertTrue(publish(older, "D5.Old", state))
        requests.clear()
        shared = units.read_catalog(self.root, "bridge", mathlib)
        self.assertEqual(len(requests), 1)
        self.assertEqual((shared["source"], set(shared["keys"])), (newer, {"D5.New"}))
        historical = units.read_catalog(self.root, "bridge", mathlib, source=older)
        self.assertEqual((historical["source"], set(historical["keys"])), (older, {"D5.Old"}))
        retry = job.recovery_catalog(self.root, "bridge", older, self.remote, mathlib)
        self.assertTrue(publish(older, "D5.Old", retry))
        self.assertEqual(writes.call_count, 2)
        self.remote.marker_source.return_value = newer
        self.assertEqual(job.recovery_catalog(self.root, "bridge", newer, self.remote, mathlib), {"catalog": shared})

    def test_published_only_refuses_a_legacy_migration(self):
        self.layouts[job.progress.LAYOUT] = {"groups": {}}
        with patch.dict(os.environ, REPORT_PUBLISHED_BACKFILL="true"), self.assertRaisesRegex(ValueError, "coherent"):
            job.backfill(self.root, self.source)
        self.migrate.assert_not_called()

    def test_coherent_backfill_validates_mathlib_once_before_reading_receipts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            plan = dict(schema=job.progress.SCHEMA, kind="compiler", source=self.source, mathlib="b" * 40,
                        mathlib_version="v1.2.3", compiler_dag={"coherent": True, "units": {}},
                        version="lean-modules-" + self.source, targets={})
            self.layouts[job.COMPILER_PLAN] = plan
            self.selection.return_value = ({}, {})
            with (patch.dict(os.environ, TRURETURING_REPORT_PUBLICATION="/pinned/reader"),
                  patch.object(job.progress, "publication_mathlib", side_effect=AssertionError),
                  patch.object(job.progress, "_archive_checks") as reader,
                  patch.object(job.progress, "ReportCompilerInputs") as receipts):
                reader.return_value.return_value = None
                with self.assertRaisesRegex(ValueError, "compiler plan differs"):
                    job.backfill(root, self.source)
                reader.return_value.assert_called_once_with("report-publication", [
                    str(root), self.source, plan["mathlib"], plan["mathlib_version"], None])
                receipts.assert_not_called()

    def test_pending_without_layout_costs_no_target_inventory(self):
        self.assertEqual(job.backfill(self.root, self.source), 0)
        self.publisher.assert_called_once_with("report")
        self.selection.assert_not_called()
        self.verify.assert_not_called()

    def test_rejects_wrong_checkout_before_reading_release(self):
        with self.assertRaisesRegex(ValueError, "exact pinned checkout"):
            job.backfill(self.root, "b" * 40)
        self.remote.publication_layout.assert_not_called()

    def test_exports_only_verified_report_members_under_protected_source(self):
        self.layouts[job.progress.LAYOUT] = {"groups": {}}
        targets = {"Demo.A": {"report_inputs": ["Demo.A"]}, "Demo.B": {}}
        self.selection.return_value = ({"Demo.A": object()}, targets)
        self.verify.return_value = {"Demo.A"}
        shards = {"x": {"members": ["Demo.A"]}}
        selected = {"x": {"Demo.A"}}
        context = MagicMock()
        with (patch.object(job.progress, "publication_mathlib", return_value=("mathlib", "pin")),
              patch.object(job, "matching_groups", return_value=(shards, selected)) as match,
              patch.object(job.progress, "report_cache_batch", return_value=context) as export):
            self.assertEqual(job.backfill(self.root, self.source), 1)
        match.assert_called_once_with(self.layouts[job.progress.LAYOUT], self.source, "mathlib",
                                      {"Demo.A"}, targets)
        plan = dict(kind="report", version=self.version, mathlib="mathlib", shards=shards, source_only=True)
        export.assert_called_once_with(plan, targets)
        self.verify.assert_called_once_with(self.root, self.remote, plan, self.selection.return_value[0],
                                            selected, self.root / job.progress.PROJECT_BUILD,
                                            verified_shard=context.__enter__.return_value)
        self.migrate.assert_called_once_with(self.root, self.remote, self.source, self.layouts[job.progress.LAYOUT],
                                            self.selection.return_value[0], targets, {"Demo.A"})

    def test_final_format_without_legacy_layout_backfills_via_verified_physical_archive(self):
        self.layouts[job.progress.OWNER_LAYOUT] = {"layout_kind": "compiler-owners"}
        targets = {"Demo.A": {"report_inputs": ["Demo.A"]}, "Demo.B": {}}
        self.selection.return_value = ({"Demo.A": object()}, targets)
        context = MagicMock()
        def restore(root, remote, version, owners, source, mathlib, modules, targets_, wanted, verified,
                    *, destination, verified_shard):
            self.assertEqual((root, remote, version, source), (self.root, self.remote, self.version, self.source))
            self.assertEqual(owners, self.layouts[job.progress.OWNER_LAYOUT])
            self.assertEqual((targets_, wanted), (targets, {"Demo.A"}))
            self.assertTrue(destination.is_dir())
            self.assertIs(verified_shard, context.__enter__.return_value)
            verified.update(wanted)
        with (patch.object(job.progress, "publication_mathlib", return_value=("mathlib", "pin")),
              patch.object(job, "restore_owner_reports", side_effect=restore),
              patch.object(job.progress, "report_cache_batch", return_value=context)):
            self.assertEqual(job.backfill(self.root, self.source), 1)
        self.verify.assert_not_called()


class UnitBackfillTests(unittest.TestCase):
    def test_unpublished_backfill_checks_selection_independently_of_receipts(self):
        for runtime in ("", "/pinned/reader"):
            with self.subTest(runtime=runtime):
                self.check_unpublished_receipts(runtime)

    def check_unpublished_receipts(self, runtime):
        source = "a" * 40
        reports = MagicMock()
        reports.published.return_value = None
        reports._report_unit_listing = (0, "", {})
        units = {n: dict(id=n, members=[n], facts={n: "key"}, fingerprint=n) for n in "ABC"}
        plan = dict(mathlib="f" * 40, compiler_dag=dict(units={}))
        cases = [
            ([], set(), True),
            ([[0, 1, 2]], {"A", "B", "C"}, True),
            ([[0, 1]], {"A"}, True),
            ([[0, 1]], {"A", "B"}, False),
            ([[0, 1, 2]], {"A", "B"}, False),
        ]
        if runtime:
            cases.append((dict(batches=[], error_at=2), {"A", "B"}, False))
        for selected, receipts, error in cases:
            with (self.subTest(selected=selected, receipts=receipts),
                  patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge", REPORT_PUBLISHED_BACKFILL="false",
                             TRURETURING_REPORT_BACKFILL_UNITS=runtime,
                             TRURETURING_REPORT_UNIT_WRITES="/pinned/reader"),
                  patch.object(job.progress, "check_inputs"),
                  patch.object(job.progress, "ReportCompilerInputs"),
                  patch.object(job.progress, "compiler_report_units", return_value=units),
                  patch.object(job.progress, "cached_report_addresses", return_value={}),
                  patch.object(job, "restore_actions", return_value=set("ABC")),
                  patch.object(job.progress.report_units, "producer_fact_graph", return_value=({}, {})),
                  patch.object(job.progress.report_units, "compose_unit_facts", return_value={"A", "B"}),
                  patch("restore_report_progress._archive_checks") as reader,
                  patch.object(job.progress.report_units, "pack_shard", return_value=dict(sha256="a" * 64, bytes=5)),
                  patch.object(job.progress.report_units, "write_entries", return_value=receipts),
                  patch.object(job.progress.report_units, "publish_catalog", return_value=True) as publish):
                expected = None if isinstance(selected, dict) else [0, 1]
                reader.return_value.return_value = dict(plan=selected, expected=expected) if runtime else selected
                args = (Path("/checkout"), source, reports, MagicMock(), plan, {}, {}, None, None)
                if error:
                    with self.assertRaisesRegex(RuntimeError, "unconfirmed units"):
                        job.backfill_units(*args)
                else:
                    self.assertEqual(job.backfill_units(*args), 2)
                reader.return_value.assert_called_once()
                self.assertEqual(reader.return_value.call_args.args[0],
                                 "report-backfill-units" if runtime else "report-unit-writes")
                if receipts:
                    self.assertEqual(publish.call_args.kwargs["present"], receipts)
                else:
                    publish.assert_not_called()

    def test_inventory_page_retry_budget_and_deadline(self):
        source, key, identity = "a" * 40, "b" * 64, "c" * 64
        plan = dict(mathlib="d" * 40, compiler_dag={"units": {}})
        units = {key: dict(id=identity, members=["D5.A"])}
        address = f"lean-report-unit-v1-{identity}-{'e' * 64}-123-{source}"
        row = dict(key=address, version=hashlib.sha256(b"lean-report-unit-v1/raw-unit-tar.gz").hexdigest(),
                   ref="refs/heads/dev", size_in_bytes=123, created_at="now")
        url = (f"https://api.github.com/repos/{job.progress.host.REPO}/actions/caches?"
               "ref=refs%2Fheads%2Fdev&key=lean-report-unit-v1-&sort=created_at&direction=desc&per_page=100&page=")
        for outcome, sleeps in (("recovered", [1]), ("exhausted", [1, 2, 4]), ("expired", []), ("forbidden", [])):
            with self.subTest(outcome=outcome):
                now = 100
                remote = job.progress.Remote(Path("/checkout"), kind="report", deadline=120)
                remote.http.token = "test-token"
                prior = (0, "previous", {"previous": "existing-address"})
                remote._report_unit_listing = prior
                disconnect = RemoteDisconnected("Remote end closed connection without response")
                page_two_reads = 0

                def open_page(request, *, timeout):
                    nonlocal now, page_two_reads
                    if request.full_url == url + "1":
                        return io.BytesIO(json.dumps({"actions_caches": [row] * 100}).encode())
                    self.assertEqual(request.full_url, url + "2")
                    page_two_reads += 1
                    if outcome == "recovered" and page_two_reads == 2:
                        return io.BytesIO(b'{"actions_caches":[]}')
                    if outcome == "forbidden":
                        raise HTTPError(request.full_url, 403, "Forbidden", {}, io.BytesIO(b"denied"))
                    if outcome == "expired":
                        now += timeout
                    raise disconnect

                with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge", REPORT_PUBLISHED_BACKFILL="true"),
                      patch.object(job.progress, "check_inputs"),
                      patch.object(remote, "published", return_value={"source": source}),
                      patch.object(job, "recovery_catalog", return_value={}),
                      patch.object(job.progress.report_units, "producer_fact_graph", return_value=({}, {})),
                      patch.object(job.progress, "compiler_report_units", return_value=units),
                      patch.object(job.progress.report_units, "publish_catalog", return_value=True) as publish,
                      patch.object(job.progress.report_units, "save_units") as save,
                      patch.object(remote.http.opener, "open", side_effect=open_page) as request,
                      patch.object(job.progress.time, "monotonic", side_effect=lambda: now),
                      patch.object(job.progress.time, "sleep") as sleep):
                    args = (remote.root, source, remote, MagicMock(), plan, {}, {}, None, None)
                    if outcome == "recovered":
                        self.assertEqual(job.backfill_units(*args), 0)
                        self.assertEqual(remote._report_unit_listing[2], {identity: address})
                        self.assertEqual(publish.call_args.kwargs["present"], {identity})
                    else:
                        with self.assertRaises(job.progress.host.GitHubCommandError) as raised:
                            job.backfill_units(*args)
                        if outcome == "forbidden":
                            self.assertEqual(raised.exception.stderr, "HTTP 403: denied")
                        else:
                            self.assertIs(raised.exception.__cause__, disconnect)
                        self.assertIs(remote._report_unit_listing, prior)
                        self.assertEqual(prior[2], {"previous": "existing-address"})
                        publish.assert_not_called()
                    save.assert_not_called()
                self.assertEqual([(c.args[0].get_method(), c.args[0].full_url) for c in request.call_args_list],
                                 [("GET", url + "1")] + [("GET", url + "2")] * (len(sleeps) + 1))
                self.assertEqual([c.args[0] for c in sleep.call_args_list], sleeps)

    def test_shared_official_shard_survives_batch_cleanup_and_respects_disk_reserve(self):
        row = dict(version="source", asset="physical", key="physical", sha256="a" * 64, bytes=3)
        remote = MagicMock()
        def get(row, stage):
            stage.write_bytes(b"zip")
            return "actions-cache"
        remote.download.side_effect = get
        with tempfile.TemporaryDirectory() as directory:
            reader = job.ReportArchiveReader(remote, directory)
            stage = Path(directory) / "batch"
            reader.archives.reserve = 0
            for source in ("actions-cache", "local"):
                self.assertEqual(reader.download(row, stage), source)
                self.assertEqual(stage.read_bytes(), b"zip")
                stage.unlink()
            reader.archives.reserve = 2**60
            self.assertEqual(reader.download(row, stage), "actions-cache")
            self.assertEqual(stage.read_bytes(), b"zip")
        self.assertEqual(remote.download.call_count, 2)

    def test_backfill_assembles_one_complete_unit_from_two_final_shards(self):
        self.enterContext(patch("restore_report_progress.report_fingerprint", partial(shard_fingerprint, kind="report")))
        from pathlib import Path
        from unittest.mock import Mock
        source = "a" * 40
        compiler = Mock()
        reports = Mock()
        reports._report_unit_listing = (0, "", {})
        reports.version.return_value = f"lean-modules-{source}-report"
        compiler.version.return_value = f"lean-modules-{source}"
        parent = {"source": source}
        official = dict(source=source, shards={"one": {"members": ["D.A"]}, "two": {"members": ["D.B"]}})
        reports.published.return_value = official
        compiler.published.return_value = parent
        key, present = "1" * 64, "2" * 64
        plan = dict(mathlib="f" * 40, compiler_dag={"units": {
            key: {"members": ["D.A", "D.B", "Reg"]}, present: {"members": ["D.C"]}}})
        targets = {n: dict(key=job.progress.digest(n), report_inputs=[n]) for n in ("D.A", "D.B", "D.C")}
        targets["Reg"] = {"key": "c" * 64}
        root = Path("/root-fixture")
        receipt = dict(cache_id="5" * 64, sha256="6" * 64, bytes=123)
        def current(_, remote, *, unit_receipts):
            unit_receipts.update({key: receipt, present: receipt})
        def read(root_, modules, local, index, wanted, remote, destination, kind, *, restored):
            self.assertEqual(wanted, {"D.A", "D.B"})
            self.assertIs(index, official)
            restored.update(wanted)
        with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch.object(job.progress, "check_inputs"),
              patch.object(job.progress, "ReportCompilerInputs"),
              patch.object(job.progress, "current_compilers", side_effect=current),
              patch.object(job.progress.report_units, "publish_catalog", return_value=True),
              patch.object(job.progress, "cached_report_addresses", return_value={present: "published"}),
              patch.object(job.progress, "validate_report_pair") as pair,
              patch.object(job.progress, "restore_artifacts", side_effect=read) as artifacts,
              patch.object(job.progress.report_units, "pack_shard", return_value=dict(sha256="a" * 64, bytes=5)),
              patch.object(job.progress.report_units, "write_entries",
                           side_effect=lambda *args: {row["id"] for row in args[3]}) as upload,
              patch.object(job.progress.report_units, "save_units", wraps=job.progress.report_units.save_units) as save):
            self.assertEqual(job.backfill_units(root, source, reports, compiler, plan, {}, targets, None, None), 2)
            pair.assert_called_once_with(official, parent)
            self.assertEqual(set(save.call_args.args[4]), {key})
            self.assertEqual(save.call_args.args[4][key]["members"], ["D.A", "D.B"])
            self.assertEqual(save.call_args.args[5], {"D.A", "D.B"})
            upload.side_effect = None
            upload.return_value = set()
            with self.assertRaisesRegex(RuntimeError, "unconfirmed"):
                job.backfill_units(root, source, reports, compiler, plan, {}, targets, None, None)

            # A published raw ancestor can sit outside the missing unit and its cached peers.
            targets["D.Leaf"] = dict(key=job.progress.digest("D.Leaf"), report_inputs=["D.Leaf"])
            deps = {"D.A": {"D.C"}, "D.B": {"D.Leaf"}, "D.Leaf": set(), "D.C": set()}
            keys = {n: job.progress.digest(["fact", n]) for n in deps}
            ready = set()
            def restore_parent(*args, addresses, trusted_report_cache, downloads):
                self.assertTrue(trusted_report_cache)
                self.assertEqual(list(addresses.values()), ["published"])
                self.assertEqual(args[4], {"D.C", "D.Leaf"})
                ready.add("D.C")
                return {"D.C"}
            def raw(root_, modules, local, index, names, remote, destination, kind, *, restored):
                self.assertIs(index, official)
                restored.update(names)
            def compose(build, name, input_key, parents):
                self.assertEqual(parents, {n: keys[n] for n in deps[name]})
                self.assertTrue(deps[name] <= ready)
                ready.add(name)
                return True
            inspector = Mock(available=lambda build, name, value: name in ready, compose=compose)
            artifacts.reset_mock()
            artifacts.side_effect = raw
            upload.side_effect = lambda *args: {row["id"] for row in args[3]}
            with (patch.object(job.progress.report_units, "producer_fact_graph", return_value=(keys, deps)),
                  patch.object(job.progress.report_units, "inspector_publication", return_value=inspector),
                  patch.object(job.progress.report_units, "restore_units", side_effect=restore_parent) as restore):
                self.assertEqual(job.backfill_units(root, source, reports, compiler, plan, {}, targets, None, None), 2)
            self.assertEqual([call.args[4] for call in artifacts.call_args_list], [{"D.A", "D.B"}, {"D.Leaf"}])
            restore.assert_called_once()
            self.assertEqual(save.call_args.kwargs["prepared_facts"], set(deps))


class HistoricalCatalogBridgeTests(unittest.TestCase):
    def test_shared_walk_uses_normal_strict_bridge_and_leaves_publication_fresh(self):
        units = job.progress.report_units
        bridge = Path(__file__).resolve().parents[1] / "actions/lean-report-cache/run.mjs"
        ref, repo = "refs/heads/dev", "the-omega-institute/trureturing"
        early, late, modern, absent, mathlib = (c * 40 for c in "abcde")
        sources = [early, late, modern, absent]
        common = units.digest([units.CATALOG_SCHEMA, mathlib])
        specific = units.digest([units.CATALOG_SCHEMA, mathlib, modern])
        version = hashlib.sha256(b"lean-report-catalog-v1/raw-json").hexdigest()
        blobs = {}

        def catalog(identity, source, marker, *, payload_source=None):
            data = json.dumps(dict(schema=units.CATALOG_SCHEMA, mathlib=mathlib, source=payload_source or source,
                                   units={}, keys={}, marker=marker))
            key = f"lean-report-catalog-v1-{identity}-{hashlib.sha256(data.encode()).hexdigest()}-{len(data)}-{source}"
            blobs[key] = data
            return dict(key=key, version=version, ref=ref, size_in_bytes=len(data))

        newest = catalog(common, early, "early")
        late_row = catalog(common, late, "late")
        fresh = catalog(common, modern, "fresh base")
        modern_row = catalog(specific, modern, "source-specific")
        filler = catalog(common, "f" * 40, "unrequested")
        legacy = [dict(late_row, ref="refs/pull/1/merge"), dict(late_row, version="untrusted"),
                  dict(late_row, size_in_bytes=0), modern_row, newest, catalog(common, early, "older")]
        legacy.extend([filler] * (1823 - len(legacy) - 1))
        legacy.append(late_row)

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            preload, fixture, trace = (root / name for name in ("fetch.mjs", "fixture.json", "trace.jsonl"))
            preload.write_text("""
import assert from 'node:assert/strict';
import {appendFileSync, readFileSync} from 'node:fs';
const {legacy, common, modern, specific, blobs, version, fault} = JSON.parse(readFileSync(process.env.REPORT_TEST_FIXTURE));
const record = (...event) => appendFileSync(process.env.REPORT_TEST_TRACE, JSON.stringify(event) + '\\n');
globalThis.fetch = async (url, options) => {
  if (url.host === 'api.github.com') {
    assert.equal(url.searchParams.get('ref'), 'refs/heads/dev');
    assert.equal(url.searchParams.get('sort'), 'created_at');
    assert.equal(url.searchParams.get('direction'), 'desc');
    assert.equal(url.searchParams.get('per_page'), '100');
    const prefix = url.searchParams.get('key');
    const id = prefix.slice('lean-report-catalog-v1-'.length, -1);
    const page = Number(url.searchParams.get('page'));
    record('GET', id, page);
    if (id === common && page === 2 && fault?.status) {
      return new Response('private fixture body', {status: fault.status, headers: fault.headers});
    }
    if (id === common && page === 2 && fault?.malformed) return Response.json({actions_caches: ''});
    const rows = id === common ? legacy : id === specific ? [modern] : [];
    return Response.json({total_count: rows.length, actions_caches: rows.slice((page - 1) * 100, page * 100)});
  }
  if (url.host === 'results.test') {
    assert.equal(url.pathname.split('/').at(-1), 'GetCacheEntryDownloadURL');
    const {key, ...args} = JSON.parse(options.body);
    assert.deepEqual(args, {version});
    assert.ok(Object.hasOwn(blobs, key));
    record('RPC', key);
    if (key === fault?.evicted) return Response.json({ok: false});
    return Response.json({ok: true, matched_key: key, signed_download_url: 'https://blob.test/' + key});
  }
  assert.equal(url.host, 'blob.test');
  const key = url.pathname.slice(1);
  record('BLOB', key);
  return new Response(key === fault?.corrupt ? 'corrupt' : blobs[key]);
};
""")
            def snapshot(rows=legacy, **fault):
                fixture.write_text(json.dumps(dict(legacy=rows, common=common, modern=modern_row, specific=specific,
                                                   blobs=blobs, version=version, fault=fault)))
                trace.write_text("")

            def calls():
                return [json.loads(line) for line in trace.read_text().splitlines()]

            def common_pages():
                return [row[2] for row in calls() if row[:2] == ["GET", common]]

            def history():
                return dict(units.read_historical_catalogs(root, str(bridge), mathlib, sources))

            def read(source=None):
                return units.read_catalog(root, str(bridge), mathlib, source=source, for_publication=True)

            real_run = subprocess.run

            def capture(command, **kwargs):
                self.assertEqual(kwargs["timeout"], 120)
                return real_run(command, capture_output=True, text=True, **kwargs)

            with (patch.dict(os.environ, NODE_OPTIONS=f"--import={preload.as_uri()}",
                             REPORT_TEST_FIXTURE=str(fixture), REPORT_TEST_TRACE=str(trace),
                             GH_TOKEN="test-gh", ACTIONS_RUNTIME_TOKEN="test-runtime", ACTIONS_RESULTS_URL="https://results.test/",
                             GITHUB_REPOSITORY=repo, GITHUB_REF=ref, GITHUB_REF_PROTECTED="true",
                             GITHUB_WORKFLOW_REF=repo + "/.github/workflows/report-release-publish.yml@" + ref,
                             STRATALINT_CACHE_WRITES="true", GITHUB_EVENT_NAME="workflow_dispatch"),
                  patch.object(units.subprocess, "run", side_effect=capture)):
                snapshot()
                baseline = {source: data for source in sources if (data := read(source)) is not None}
                self.assertEqual([row["marker"] for row in baseline.values()], ["early", "late", "source-specific"])
                self.assertEqual(common_pages(), [1] + list(range(1, 20)) * 2)
                self.assertEqual(len([row for row in calls() if row[0] == "GET"]), 43)
                snapshot()
                self.assertEqual(history(), baseline)
                self.assertEqual(common_pages(), list(range(1, 20)))
                self.assertEqual(len([row for row in calls() if row[0] == "GET"]), 23)
                for operation in ("RPC", "BLOB"):
                    self.assertCountEqual([key for op, key, *rest in calls() if op == operation],
                                          [r["key"] for r in (newest, late_row, modern_row)])

                snapshot([fresh, *legacy])
                self.assertEqual(read()["marker"], "fresh base")
                self.assertEqual(common_pages(), [1])

                for status, headers, indicator in (
                    (403, {}, "page 2)"),
                    (403, {"x-ratelimit-remaining": "0"}, "x-ratelimit-remaining=0"),
                    (429, {"retry-after": "60"}, "retry-after present"),
                ):
                    with self.subTest(status=status, indicator=indicator):
                        snapshot(status=status, headers=headers)
                        with self.assertRaises(subprocess.CalledProcessError) as failure:
                            history()
                        self.assertIn(f"HTTP {status}", failure.exception.stderr)
                        self.assertIn(indicator, failure.exception.stderr)
                        self.assertNotIn("private fixture body", failure.exception.stderr)
                        self.assertEqual(common_pages(), [1, 2])
                        self.assertEqual([key for op, key, *rest in calls() if op == "RPC"], [modern_row["key"]])

                snapshot(malformed=True)
                with self.assertRaises(subprocess.CalledProcessError) as failure:
                    history()
                self.assertIn("Invalid protected inventory page 2", failure.exception.stderr)

                snapshot(evicted=newest["key"])
                with self.assertRaises(subprocess.CalledProcessError) as failure:
                    history()
                self.assertIn("Listed protected catalog unavailable", failure.exception.stderr)
                snapshot(corrupt=newest["key"])
                with self.assertRaises(subprocess.CalledProcessError) as failure:
                    history()
                self.assertIn("differs from its protected digest or size", failure.exception.stderr)

                invalid = catalog(common, early, "wrong source", payload_source=modern)
                snapshot([invalid, *legacy])
                with self.assertRaisesRegex(ValueError, "catalog differs from its protected source"):
                    history()


class InheritedUnitTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch("restore_report_progress.report_fingerprint", partial(shard_fingerprint, kind="report")))
        self.source, self.origin, self.mathlib = ("a" * 40, "b" * 40, "c" * 40)
        self.tag = "lean-modules-" + self.origin
        self.key, self.other = ("1" * 64, "2" * 64)
        self.receipt = ["3" * 64, "4" * 64, 100]
        self.modules = {n: {"key": job.progress.digest(n), "report_inputs": [n]} for n in ("D.A", "D.B")}
        self.modules["Internal"] = {"key": "5" * 64}
        old_targets = {n: {"key": row["key"]} for n, row in self.modules.items()}
        self.units = {self.key: {"members": ["D.A", "Internal"]}, self.other: {"members": ["D.B"]}}
        self.owner = dict(source=self.origin, version=self.tag, kind="compiler", mathlib=self.mathlib, mathlib_version="pin",
                          compiler_dag=dict(coherent=True, units=self.units, seeds={}), targets=old_targets)
        self.seeds = {"rows": {"one": dict(version=self.tag, members=["D.A", "D.B"], assembly="first", asset="one", sha256="e" * 64, bytes=100),
                               "two": dict(version=self.tag + "-part-2", members=["Internal"], assembly="second", asset="two", sha256="f" * 64, bytes=200)},
                      "owners": {"D.A": "one", "D.B": "one", "Internal": "two"}}
        self.plan = dict(source=self.source, mathlib=self.mathlib,
                         targets={n: dict(row) for n, row in old_targets.items()},
                         compiler_dag=dict(units={}, seeds=self.seeds))
        self.old = {k: job.progress.report_units.unit_row(k, self.receipt, self.mathlib, self.modules, [n])
                    for k, n in [(self.key, "D.A"), (self.other, "D.B")]}
        self.catalog = dict(units=self.old, keys={n: row["key"] for n, row in self.modules.items()})
        self.facts = {"D.A": "6" * 64, "D.B": "7" * 64}
        self.compiler = MagicMock()
        self.compiler.version.return_value = self.tag
        self.compiler.api.return_value = {"ref": "refs/tags/" + self.tag, "object": {"type": "commit", "sha": self.origin}}
        self.compiler.publication_layout.return_value = self.owner
        self.historical = self.enterContext(patch.object(job.progress.report_units, "read_historical_catalogs",
                                                       return_value=[(self.origin, self.catalog)]))
        self.read = self.enterContext(patch.object(job.progress.report_units, "read_catalog", return_value=self.catalog))
        self.origins = self.enterContext(patch.object(job.history, "seed_origins", return_value=dict.fromkeys(self.units, self.receipt)))

    def candidates(self):
        return job.inherited_unit_upgrades(Path("/checkout"), "bridge", self.compiler, self.plan, self.modules, self.facts)

    def test_complete_split_compiler_unit_with_shared_asset_is_inherited_under_its_origin(self):
        groups, raw = self.candidates()
        rows = groups[self.origin]
        self.assertEqual(set(rows), {self.key, self.other})
        self.assertEqual(set(raw), {r["id"] for r in self.old.values()})
        self.assertEqual(self.origins.call_count, 2)
        self.compiler.publication_layout.assert_called_once()
        self.historical.assert_called_once_with(Path("/checkout"), "bridge", self.mathlib, [self.origin])
        self.assertEqual(rows[self.key]["members"], ["D.A"])
        self.assertEqual(rows[self.key]["compiler_receipt"], self.receipt)
        self.assertNotEqual(rows[self.key]["id"], self.old[self.key]["id"])
        present = {rows[self.key]["id"], self.old[self.other]["id"]}
        previous = dict(self.catalog, source=self.origin)
        units = job.progress.report_units
        catalog = units.merge_catalog(self.source, self.mathlib, {}, self.modules, previous, present,
                                      self.facts, {}, upgrades=groups)
        self.assertEqual(catalog["units"], {})
        inherited = {key: row for _, batch in catalog["inherited"] for key, row in batch.items()}
        self.assertEqual(inherited, {self.key: rows[self.key], self.other: self.old[self.other]})
        self.assertEqual(units.merge_catalog(self.source, self.mathlib, {}, self.modules, catalog, present,
                                            self.facts, {}, upgrades=groups), catalog)

    def test_different_compiler_output_in_one_split_and_changed_report_key(self):
        self.origins.side_effect = lambda _, owner, seed: ({self.key: ["8" * 64, "9" * 64, 130]}
                                                            if seed["assembly"] == "second"
                                                            else {self.key: self.receipt, self.other: self.receipt})
        self.modules["D.B"]["key"] = "0" * 64
        self.assertEqual(self.candidates(), ({}, {}))

    def test_missing_non_report_member_or_changed_compiler_input_does_not_shrink_unit(self):
        self.plan["targets"]["Internal"]["key"] = "8" * 64
        self.plan["compiler_dag"]["units"][self.other] = self.units[self.other]
        self.assertEqual(self.candidates(), ({}, {}))
        self.plan["targets"]["Internal"] = self.owner["targets"]["Internal"]
        self.seeds["owners"].pop("Internal")
        self.assertEqual(self.candidates(), ({}, {}))
        self.origins.assert_not_called()

    def test_demand_follows_seed_past_reassembly_and_requires_same_receipt_for_every_member(self):
        middle = "c" * 40
        current = dict(self.plan, compiler_dag=dict(self.plan["compiler_dag"], seeds={
            "owners": {"D.A": "outer", "D.B": "outer", "Internal": "outer"}, "rows": {
                "outer": dict(version="lean-modules-" + middle, members=["D.A", "D.B", "Internal"],
                              asset="outer", sha256="a" * 64, bytes=10, assembly="outer")}}))
        middle_plan = dict(self.owner, source=middle, compiler_dag=dict(units=self.units, seeds=self.seeds))
        direct_plan = dict(self.owner, compiler_dag=dict(units=self.units, seeds={"owners": {}, "rows": {}}))
        # Both D.A and D.B are roots in one old unit. Only D.B has current facts.
        direct_plan["compiler_dag"]["units"] = {self.key: {"members": ["D.A", "D.B", "Internal"]}}
        reader = job.history.OriginReader(self.compiler, current)
        reader.plans.update({middle: middle_plan, self.origin: direct_plan})
        self.origins.side_effect = lambda _, owner, seed: {} if seed["asset"] == "outer" else {self.key: self.receipt}
        groups = job.history.demanded_units(reader, {"D.A", "D.B"}, self.modules,
                                            {"D.B": self.facts["D.B"]}, set())
        self.assertEqual(groups[self.origin][self.key]["members"], ["D.A", "D.B"])
        self.assertEqual(groups[self.origin][self.key]["facts"], {"D.B": self.facts["D.B"]})
        self.assertEqual(len(reader.headers), 3)
        self.assertEqual(set(reader.resolved), {"D.A", "D.B", "Internal"})
        self.assertEqual(job.history.demanded_units(reader, {"D.A", "D.B"}, self.modules, self.facts, {"D.A", "D.B"}), {})
        self.assertEqual(self.origins.call_count, 3)
        reader.headers.clear()
        reader.resolved.clear()
        reader.native.add("Internal")
        self.assertEqual(job.history.demanded_units(reader, {"D.B"}, self.modules, self.facts, set()), {})

    def test_evicted_raw_unit_uses_same_source_reports_and_partial_write_remains_discoverable(self):
        groups, raw = self.candidates()
        upgraded = groups[self.origin]
        self.compiler.published.return_value = {"source": self.source}
        reports = MagicMock()
        reports.published.return_value = {"source": self.source}
        raw_id = self.old[self.key]["id"]
        reports._report_unit_listing = (0, "", {raw_id: "exact protected raw address"})
        def restore(_, modules, targets, official, names, remote, destination, kind, *, restored):
            self.assertEqual(names, {"D.B"})
            restored.update(names)
        with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch.object(job.progress, "check_inputs"),
              patch.object(job.progress, "validate_report_pair"),
              patch.object(job.progress.report_units, "producer_fact_graph", return_value=(self.facts, {})),
              patch.object(job, "inherited_unit_upgrades", return_value=(groups, raw)),
              patch.object(job.progress, "cached_report_addresses", return_value={}),
              patch.object(job.progress.report_units, "restore_units", return_value={"D.A"}) as read,
              patch.object(job.progress, "restore_artifacts", side_effect=restore),
              patch.object(job.progress.report_units, "compose_unit_facts", return_value={"D.A", "D.B"}),
              patch.object(job.progress.report_units, "pack_shard", return_value=dict(sha256="a" * 64, bytes=5)),
              patch.object(job.progress.report_units, "write_entries", return_value={upgraded[self.key]["id"]}),
              patch.object(job.progress.report_units, "publish_catalog", return_value=True) as publish):
            with self.assertRaisesRegex(RuntimeError, "unconfirmed units"):
                job.backfill_units(Path("/checkout"), self.source, reports, self.compiler,
                                   self.plan, {}, self.modules, None, None)
        self.assertEqual(read.call_args.kwargs["addresses"], {raw_id: "exact protected raw address"})
        self.assertEqual(publish.call_args.kwargs["present"], {raw_id, upgraded[self.key]["id"]})

    def test_demand_is_checkpointed_before_bulk_and_retry_only_restores_the_missing_units(self):
        names = [f"D.Bulk{i:02}" for i in range(35)] + ["D.Direct", "D.Discovered"]
        keys = {n: job.progress.digest(["unit", n]) for n in names}
        targets = {n: dict(key=job.progress.digest(n), report_inputs=[n]) for n in names}
        facts = {n: job.progress.digest(["fact", n]) for n in names}
        units = {n: job.progress.report_units.unit_row(keys[n], self.receipt, self.mathlib, targets, [n],
                                                       facts={n: facts[n]}) for n in names}
        inherited = {self.origin: {keys[n]: units[n] for n in names[:-1]}}
        live = {}
        catalogs = []
        writes = []
        fail_after = 3
        def addresses(remote, identities, *, units, read_page):
            remote._report_unit_listing = (0, None, dict(live))
            return {k: live[v] for k, v in identities.items() if v in live}
        def raw(_, modules, targets, official, names, remote, destination, kind, *, restored):
            restored.update(names)
        by_id = {row["id"]: name for name, row in units.items()}
        def save(_, bridge, operation, rows, directory):
            self.assertEqual(operation, "put-unit")
            if len(writes) == fail_after:
                raise TimeoutError("interrupted bulk")
            ids = {row["id"] for row in rows}
            writes.append({by_id[i] for i in ids})
            live.update({i: i for i in ids})
            return ids
        def catalog(_, bridge, operation, identity, source, path, *args):
            catalogs.append(json.loads(path.read_bytes()))
            return True
        def discover(reader, roots, *args):
            self.assertEqual(roots, {"D.Discovered"})
            return {self.origin: {keys["D.Discovered"]: units["D.Discovered"]}}
        self.compiler.published.return_value = {"source": self.source}
        reports = MagicMock()
        reports.published.return_value = {"source": self.source}
        self.read.side_effect = lambda *args, **kwargs: catalogs[-1] if catalogs else None
        with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch.object(job.progress, "check_inputs"), patch.object(job.progress, "validate_report_pair"),
              patch.object(job, "inherited_unit_upgrades", return_value=(inherited, {})),
              patch.object(job.history, "content_roots", return_value={"D.Direct", "D.Discovered"}),
              patch.object(job.history, "demanded_units", side_effect=discover) as discovery,
              patch.object(job.progress.report_units, "producer_fact_graph", return_value=(facts, {})),
              patch.object(job.progress, "cached_report_addresses", side_effect=addresses),
              patch.object(job.progress, "restore_artifacts", side_effect=raw),
              patch.object(job.progress.report_units, "compose_unit_facts", side_effect=lambda root, writes, graph, raw, *args: raw),
              patch.object(job.progress.report_units, "pack_shard", return_value=dict(sha256="a" * 64, bytes=5)),
              patch.object(job.progress.report_units, "write_entries", side_effect=save),
              patch.object(job.progress.report_units, "write_entry", side_effect=catalog)):
            def run():
                return job.backfill_units(Path("/checkout"), self.source, reports, self.compiler, self.plan,
                                          {}, targets, None, None)
            with self.assertRaisesRegex(TimeoutError, "interrupted bulk"):
                run()
            self.assertEqual(writes[:2], [{"D.Direct"}, {"D.Discovered"}])
            self.assertEqual([len(c["keys"]) for c in catalogs], [1, 2, 18])
            first = next(iter(writes[2]))
            del live[units[first]["id"]]
            writes.clear()
            fail_after = None
            self.assertEqual(run(), 20)
            self.assertEqual({n for batch in writes for n in batch}, (set(names[:-2]) - set(catalogs[2]["keys"])) | {first})
            self.assertEqual(set(catalogs[-1]["keys"]), set(names))
            self.assertEqual(len(live), 37)
            discovery.assert_called_once()

    def test_current_fact_addresses_skip_raw_reads_even_without_any_new_compiler_unit(self):
        groups, raw = self.candidates()
        reports = MagicMock()
        reports.published.return_value = {"source": self.source}
        outputs = {k: r["id"] for rows in groups.values() for k, r in rows.items()}
        reports._report_unit_listing = (0, "", dict.fromkeys(outputs.values(), "protected-address"))
        with (patch.dict(os.environ, LEAN_REPORT_CACHE_BRIDGE="bridge"),
              patch.object(job.progress, "check_inputs"),
              patch.object(job.progress, "current_compilers") as current,
              patch.object(job.progress.report_units, "producer_fact_graph", return_value=(self.facts, {})),
              patch.object(job, "inherited_unit_upgrades", return_value=(groups, raw)),
              patch.object(job.progress, "cached_report_addresses", return_value=outputs),
              patch.object(job.progress.report_units, "save_units") as save,
              patch.object(job.progress.report_units, "restore_units") as restore,
              patch.object(job.progress.report_units, "publish_catalog", return_value=True) as publish):
            self.assertEqual(job.backfill_units(Path("/checkout"), self.source, reports, self.compiler, self.plan,
                                                {}, self.modules, None, None), 0)
        self.assertEqual(publish.call_args.kwargs["upgrades"], groups)
        current.assert_not_called()
        restore.assert_not_called()
        save.assert_not_called()


class MigrationTests(unittest.TestCase):
    def setUp(self):
        fixture = import_module("test-report-progress").ProgressTest()
        self.addCleanup(fixture.doCleanups)
        fixture.setUp()
        self.f = fixture
        self.plan = fixture.compiler
        self.layout = job.progress.make_layout(self.plan, fixture.targets, 1)
        self.plan["compiler_dag"] = {"coherent": True}
        self.layout.update(compiler_plan_digest=job.progress.digest(self.plan), compiler_parent={"run": 123, "attempt": 2})
        compiler = job.progress.Remote(fixture.root, deadline=job.progress.time.monotonic() + 60)
        compiler.http.token = "test-token"
        self.enterContext(patch.object(job.progress, "Remote", return_value=compiler))
        self.confirmed = self.enterContext(patch.object(compiler, "confirmed", side_effect=dict))
        self.enterContext(patch.object(compiler, "publication_layout", return_value=self.plan))
        repo = {"full_name": job.progress.host.REPO}
        self.row = dict(id=123, run_attempt=2, status="completed", conclusion="failure", event="schedule",
                        path=".github/workflows/cache-release-publish.yml", head_branch="dev",
                        repository=repo, head_repository=repo, extra=[None, True, "α"])
        self.get = self.enterContext(patch.object(compiler.http.opener, "open"))
        self.get.side_effect = lambda request, timeout: io.BytesIO(json.dumps(self.row).encode())
        self.enterContext(patch.object(job, "check_tag"))
        self.enterContext(patch.dict(os.environ, TRURETURING_REPORT_COMPILER="/protected/compiler"))
        self.verify = self.enterContext(patch.object(job, "subprocess")).run
        self.verify.return_value = subprocess.CompletedProcess([], 0, "null\n", "")

        def current(plan, remote, *, physical_rows):
            self.assertIs(remote, compiler)
            physical_rows.update({g: dict(row, sha256=job.progress.digest(g), version=self.plan["version"])
                                  for g, row in self.plan["shards"].items()})
            return {n: row for row in physical_rows.values() for n in row["members"]}
        self.observe = self.enterContext(patch.object(job.progress, "current_compilers", side_effect=current))
        self.extract = self.enterContext(patch.object(job.progress, "materialize", side_effect=AssertionError))
        self.enterContext(patch("lean_module_shards.verify_backend_hashes"))
        self.enterContext(patch("restore_report_progress._report_traces", return_value=[]))

    def migrate(self, names):
        f = self.f
        job.migrate_legacy_reports(f.root, f.remote, f.source, self.layout, f.modules, f.targets, set(names))

    def write_group(self):
        for path in import_module("lean_module_shards").report_paths("D5.A"):
            file = self.f.root / job.progress.PROJECT_BUILD / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(b"verified old report")

    def test_complete_groups_are_verified_reused_and_partial_groups_are_never_extracted(self):
        f = self.f
        self.write_group()
        self.migrate(["D5.A"])
        uploads = f.service.uploads
        version = f.remote.version(f.source)
        group = "v1.2.3-D5.A.tar.gz-report"
        self.assertEqual({asset for tag, asset in f.service.files if tag == version}, {job.progress.OWNER_LAYOUT, group})
        self.assertEqual(uploads, 2)
        self.migrate(["D5.A"])
        self.assertEqual(f.service.uploads, uploads)
        self.extract.assert_not_called()

    def test_inherited_compiler_owner_supplies_its_confirmed_physical_identity(self):
        group = "D5.A"
        inherited = dict(self.plan["shards"][group], sha256="d" * 64, bytes=123, version="old-compiler")
        self.plan["inherited"] = {group: inherited}
        self.layout["compiler_plan_digest"] = job.progress.digest(self.plan)
        self.observe.side_effect = None
        self.observe.return_value = {}
        self.write_group()
        self.migrate([group])
        self.confirmed.assert_called_once_with({group: inherited})
        self.assertIn((self.f.remote.version(self.f.source), "v1.2.3-D5.A.tar.gz-report"), self.f.service.files)

    def test_missing_pin_blocks_writes_until_the_same_recorded_attempt_recovers(self):
        self.write_group()
        missing = "compiler run 123 has no recorded source pin"
        self.verify.side_effect = [subprocess.CompletedProcess([], 1, "", missing), self.verify.return_value]
        with self.assertRaisesRegex(ValueError, "verify-report-parent.*attempt 2.*" + missing):
            self.migrate(["D5.A"])
        self.confirmed.assert_not_called()
        self.observe.assert_not_called()
        self.assertEqual(self.f.service.uploads, 0)
        self.migrate(["D5.A"])
        self.assertEqual(self.f.service.uploads, 2)
        self.assertEqual(self.get.call_count, 2)
        url = f"https://api.github.com/repos/{job.progress.host.REPO}/actions/runs/123/attempts/2"
        for get, verify in zip(self.get.call_args_list, self.verify.call_args_list, strict=True):
            request, = get.args
            self.assertEqual(request.get_method(), "GET")
            self.assertEqual(request.full_url, url)
            self.assertEqual(verify.args[0], ["/protected/compiler", "verify-report-parent", self.f.source, "123", "2"])
            self.assertEqual(json.loads(verify.kwargs["input"]), self.row)
            self.assertTrue(0 < verify.kwargs["timeout"] <= get.kwargs["timeout"] <= 60)

    def test_verifier_receives_the_recorded_attempt_and_unmodified_conflicting_row(self):
        self.row["run_attempt"] = 3
        self.verify.return_value = subprocess.CompletedProcess([], 1, "", "")
        with self.assertRaisesRegex(ValueError, "verify-report-parent.*attempt 2.*exit 1"):
            self.migrate(["D5.A"])
        self.verify.assert_called_once()
        self.assertEqual(self.verify.call_args.args[0][-2:], ["123", "2"])
        self.assertEqual(json.loads(self.verify.call_args.kwargs["input"]), self.row)
        self.confirmed.assert_not_called()
        self.assertEqual(self.f.service.uploads, 0)

    def test_wrong_attempt_source_does_not_fall_back(self):
        self.verify.return_value = subprocess.CompletedProcess([], 1, "", "source pin differs from backfill source")
        with self.assertRaisesRegex(ValueError, "source pin differs"):
            self.migrate(["D5.A"])
        self.verify.assert_called_once()
        self.confirmed.assert_not_called()
        self.assertEqual(self.f.service.uploads, 0)

    def test_attempt_timeout_stops_before_verification(self):
        self.get.side_effect = TimeoutError
        with self.assertRaises(job.progress.host.GitHubCommandError):
            self.migrate(["D5.A"])
        self.get.assert_called_once()
        self.verify.assert_not_called()
        self.confirmed.assert_not_called()
        self.assertEqual(self.f.service.uploads, 0)

    def test_migration_requires_the_absolute_compiler_path(self):
        for path in ("", "compiler"):
            with self.subTest(path=path), patch.dict(os.environ, TRURETURING_REPORT_COMPILER=path):
                with self.assertRaisesRegex(ValueError, "TRURETURING_REPORT_COMPILER"):
                    self.migrate(["D5.A"])
        self.get.assert_not_called()
        self.verify.assert_not_called()
        self.assertEqual(self.f.service.uploads, 0)

    def test_mismatched_plan_skips_parent_reads_and_writes(self):
        self.layout["compiler_plan_digest"] = "0" * 64
        self.migrate(["D5.A"])
        self.get.assert_not_called()
        self.verify.assert_not_called()
        self.observe.assert_not_called()
        self.assertEqual(self.f.service.uploads, 0)


if __name__ == "__main__":
    unittest.main()
