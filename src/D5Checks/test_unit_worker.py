"""Exercise the single-module Omega compiler and audit receipt contract."""
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import Mock, patch

import omega_package
import unit_worker as worker


class WorkerTests(unittest.TestCase):
    def setUp(self):
        self.directory = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.store = worker.Store(self.directory / "store", False)

    def test_dependent_worker_reuses_the_official_selection_in_a_skipped_receipt(self):
        name = "D5.Example"
        unit = dict(kind="compile", backend="strict", module=name, deps=[], key="unit",
                    asset="unit.tar.gz", fingerprint="key", members=[name], artifact_kind="compiler")
        plan = {"compiler_dag": {"units": {"key": unit}}}
        report = {"mathlibOnly": {name: [name]}, "declarations": [
            {"module": name, "name": "Example.proof", "axioms": ["propext", "Quot.sound"]}]}
        blob = self.directory / "payload"
        worker.put_json(blob, report)
        producer_dir = self.directory / "producer"
        producer_dir.mkdir()
        with patch.object(worker, "upstream_portable"):
            producer = worker.Worker(plan, {}, producer_dir, self.store)
            receipt = producer.complete("key", blob, "skipped")
            receiver = worker.Worker(plan, {"key": receipt}, self.directory, self.store)
        receiver.install("key")
        self.assertEqual(receiver.selections[name], report)
        with patch.object(receiver, "compute", side_effect=AssertionError("repeated selection")):
            receiver.select_many([name])

        receiver.installed.clear()
        receiver.selections[name] = {"mathlibOnly": {}, "declarations": []}
        with self.assertRaisesRegex(ValueError, "conflicting backend selections"):
            receiver.install("key")

    def test_worker_rejects_module_source_that_changed_after_planning(self):
        root = self.directory
        (root / "lean-toolchain").write_text("lean\n")
        module = root / "A.lean"
        module.write_text("def a := 1\n")
        context = ["compile", "product", "A"]
        key = worker.unit_key("lean", {"A.lean": worker.sha256(module)}, context)
        paths = [root / name for name in ("plan", "assignment", "receipts", "result")]
        worker.put_json(paths[0], {"compiler_dag": {"units": {key: {"source": "A.lean", "context": context}}}})
        worker.put_json(paths[1], [key])
        worker.put_json(paths[2], {})
        module.write_text("def a := 2\n")
        with patch.object(worker, "ROOT", root), self.assertRaisesRegex(ValueError, "source differs"):
            worker.assigned(*paths)
        self.assertFalse(paths[3].exists())

    def test_projection_only_reads_the_foundations_assigned_to_its_unit(self):
        source = self.directory / "input"
        (source / "OmegaInit").mkdir(parents=True)
        for name in ("Core.olean", "Core.olean.private", "Unrelated.olean"):
            (source / "OmegaInit" / name).write_text(name)
        target = self.directory / "staging"
        with patch("host_lake.upstream_portable") as helper:
            helper.return_value.PARTS = (".olean", ".olean.private")
            worker.stage_foundations(source, target, ["OmegaInit.Core"])
            with self.assertRaisesRegex(FileNotFoundError, "OmegaInit.Missing"):
                worker.stage_foundations(source, target, ["OmegaInit.Missing"])
        self.assertEqual(sorted(p.name for p in (target / "OmegaInit").iterdir()), ["Core.olean", "Core.olean.private"])

    def test_transfer_checks_bytes_and_binds_all_payloads_to_the_selected_run(self):
        blob = self.directory / "blob"
        blob.write_bytes(b"compiler output")
        sha, size = self.store.publish(blob)
        receipt = dict(sha256=sha, bytes=size)
        self.assertEqual(self.store.get(receipt).read_bytes(), b"compiler output")
        (self.store.directory / sha).write_bytes(b"damaged")
        with self.assertRaisesRegex(ValueError, "damaged"):
            self.store.get(receipt)
        with patch.dict(worker.os.environ, {"GITHUB_RUN_ID": "17", "GITHUB_SHA": "f"*40}), patch.object(worker.subprocess, "run") as run:
            worker.cache_transfer("put", sha, blob)
        self.assertEqual(run.call_args.args[0][-3:], ["omega-run-17-"+"f"*40+"-"+sha, sha, blob.resolve()])

    def test_lake_uses_the_requested_profile_module_source_and_olean(self):
        lib = self.directory / "lib/lean"
        source = self.directory / "A.lean"
        with patch.object(worker, "lake_layout", return_value=(["lake", "-f", "strict"], {"": lib})), patch.object(worker, "upstream_portable") as package:
            compiler = worker.Compiler(dict(module="A", backend="strict", source=str(source)))
            with patch.object(worker.subprocess, "check_output", return_value=str(source)+"\n"+str(lib / "B.olean")+"\n") as query:
                with self.assertRaisesRegex(ValueError, "different source or artifact"):
                    worker.Compiler.build([compiler], self.directory, {})
            self.assertEqual(query.call_args.args[0], ["lake", "-f", "strict", "query", "+A:lean", "+A:olean"])

    def test_hosted_package_collects_c_from_the_witness_build(self):
        view = self.directory / "projection"
        build = self.directory / "witness-build"
        descriptor = self.directory / "package.toml"
        layout = (["lake"], {"": self.directory / "host/lib/lean", "OmegaBuild": view})
        with patch.object(worker, "unit_layout", return_value=layout), patch.object(
                worker, "hosted_package_config", return_value=descriptor):
            for setting, subdir in [("", "ir"), ('irDir = "generated"', "generated")]:
                with self.subTest(subdir=subdir):
                    descriptor.write_text(f'buildDir = "{build}"\n{setting}\n')
                    compiler = worker.Compiler(dict(module="OmegaBuild.Commands", backend="hosted",
                                                    source="src/OmegaBuild/Commands.lean"), (view, "basis"))
                    facets = dict(compiler.facets())
                    self.assertEqual(facets[Path("lib/lean/OmegaBuild/Commands.olean")],
                                     view / "OmegaBuild/Commands.olean")
                    self.assertEqual(facets[Path("ir/OmegaBuild/Commands.c")], build / subdir / "OmegaBuild/Commands.c")

    def test_ci_build_charges_both_native_and_olean_lake_queries(self):
        source = self.directory / "Native.lean"
        library = self.directory / "lib/lean"
        with patch.object(worker, "unit_layout", return_value=(["lake", "-f", "strict"], {"": library})):
            compiler = worker.Compiler(dict(module="Native", backend="strict", source=str(source), facet="shared"))
        budget = ["chrono-ci", "run-budget", "one-balance", "21600", "STRATALINT_CI_COMPUTE_ACTIVE", "--"]
        with patch.object(worker.subprocess, "check_output", side_effect=["libNative.so", "wrong"]) as query:
            with self.assertRaisesRegex(ValueError, "different source or artifact"):
                worker.Compiler.build([compiler], self.directory, {}, budget)
        self.assertEqual([call.args[0] for call in query.call_args_list], [
            [*budget, "lake", "-f", "strict", "query", "Native:shared"],
            [*budget, "lake", "-f", "strict", "query", "+Native:lean", "+Native:olean"]])

    def test_only_opted_in_product_and_hosted_batches_get_bounded_lake_threads(self):
        for backend, count, configured, expected in [
            ("product", 2, "2", "2"), ("product", 2, "4", "4"), ("product", 1, "4", "1"),
            ("product", 2, "8", "1"), ("product", 2, None, "1"),
            ("hosted", 2, "4", "4"), ("hosted", 1, "4", "1"), ("hosted", 2, None, "1"),
            ("strict", 2, "4", "1"), ("reference", 2, "4", "1"),
        ]:
            with self.subTest(backend=backend, count=count, configured=configured), \
                 patch.object(worker, "unit_layout", return_value=(["lake"], {"": self.directory})), \
                 patch.object(worker.subprocess, "check_output", side_effect=["native.so", "wrong"]) as query:
                environment = {"LEAN_NUM_THREADS": "1"}
                if configured is not None:
                    environment["OMEGA_LAKE_THREADS"] = configured
                compilers = [worker.Compiler(dict(module=name, backend=backend, source=name + ".lean",
                                                  facet="shared" if name == "A" else "olean"))
                             for name in ("A", "B")[:count]]
                with self.assertRaisesRegex(ValueError, "different source or artifact"):
                    worker.Compiler.build(compilers, self.directory, environment)
                native, modules = query.call_args_list
                self.assertEqual(native.kwargs["env"]["LEAN_NUM_THREADS"], "1")
                self.assertEqual(modules.kwargs["env"]["LEAN_NUM_THREADS"], expected)
                self.assertEqual(environment["LEAN_NUM_THREADS"], "1")

    def test_ci_worker_charges_producers_and_leaves_transport_outside_the_allowance(self):
        root = self.directory
        (root / ".lake").mkdir()
        (root / "lean-toolchain").write_text("test")
        source = root / "Audit.lean"
        source.write_text("fixture")
        context = ["tool", "product", "Audit"]
        key = worker.unit_key("test", {source.name: worker.sha256(source)}, context)
        unit = dict(key=key, source=source.name, context=context, kind="tool", module="Audit",
                    backend="product", asset=key, fingerprint=key, members=["Audit"], artifact_kind="compiler", deps=[])
        plan, assignment, receipts, result = [root / name for name in ("plan", "assignment", "receipts", "result")]
        worker.put_json(plan, {"compiler_dag": {"units": {key: unit}}})
        worker.put_json(assignment, [key])
        worker.put_json(receipts, {})
        worker.put_json(root / "export-keys.json", [key])
        executable = root / "audit"
        events = []
        inner = False
        status = 0

        def run_budget(argv, *, cwd, env, check):
            nonlocal inner
            self.assertTrue(check)
            self.assertEqual(cwd, root)
            self.assertEqual(env["STRATALINT_CI_COMPUTE_BUDGET"], "one-balance")
            prefix = ["chrono-ci", "run-budget", "one-balance", "21600", "STRATALINT_CI_COMPUTE_ACTIVE", "--"]
            self.assertEqual(argv[:len(prefix)], prefix)
            python, flag, script, *args = argv[len(prefix):]
            self.assertEqual([python, flag, script, *args[:2]],
                             [worker.sys.executable, "-B", worker.__file__, "--produce", "tool"])
            if status:
                raise worker.subprocess.CalledProcessError(status, argv)
            inner = True
            try:
                worker.main(args)
            finally:
                inner = False

        def link(environment):
            events.append(("link", inner))
            executable.write_bytes(b"linked")

        def transfer(operation, digest, file):
            events.append((operation, inner))
            self.assertTrue(file.is_file())

        with patch.object(worker, "ROOT", root), patch.object(worker, "UPSTREAM", root), \
             patch.object(worker.portable, "AUDIT", executable), patch.object(worker, "upstream_portable") as package, \
             patch.dict(worker.os.environ, {"RUNNER_TEMP": str(root)}, clear=True), \
             patch.object(worker.Worker, "overlay", side_effect=lambda op, keys: events.append((op, inner))), \
             patch.object(worker.subprocess, "run", side_effect=run_budget), \
             patch.object(worker.portable, "build_audit", side_effect=link), \
             patch.object(worker, "cache_transfer", side_effect=transfer):
            package.return_value.clean_environment.return_value = {"STRATALINT_CI_COMPUTE_BUDGET": "one-balance"}
            args = ["--ci", *map(str, (plan, assignment, receipts, result))]
            worker.main(args)
            self.assertEqual(events, [("restore", False), ("link", True), ("put", False), ("publish", False)])
            self.assertIn(key, worker.json.loads(result.read_text()))
            result.unlink()
            events.clear()
            status = 124
            with self.assertRaises(worker.subprocess.CalledProcessError) as error:
                worker.main(args)
            self.assertEqual(error.exception.returncode, status)
            self.assertEqual(events, [("restore", False)])
            self.assertFalse(result.exists())

    def test_one_sdk_transfer_per_batch_retains_individual_content_checks(self):
        requests = []
        wire = self.directory / "wire"
        wire.mkdir()
        def transport(operation, digest, path):
            requests.append(operation)
            if operation == "put":
                (wire / digest).write_bytes(path.read_bytes())
            else:
                path.write_bytes((wire / digest).read_bytes())
        producer = worker.Store(self.directory / "producer", True)
        consumer = worker.Store(self.directory / "consumer", True)
        rows = {}
        with patch.object(worker, "cache_transfer", side_effect=transport):
            path = self.directory / "payload"
            for name in ("one", "two"):
                path.write_text(name)
                sha, size = producer.publish(path)
                rows[name] = {"sha256": sha, "bytes": size}
            producer.publish_batch(rows)
            self.assertEqual([consumer.get(rows[n]).read_text() for n in rows], ["one", "two"])
            self.assertEqual(requests, ["put", "get"])
            bad = dict(rows["one"], sha256="1"*64)
            with self.assertRaisesRegex(ValueError, "member differs"):
                consumer.get(bad)

    def test_foundation_audits_share_one_comparison_and_keep_their_receipts(self):
        ports = ["OmegaInit.Core", "OmegaInit.Data.Bool", "OmegaMathlib.Data.Nat.Fib.Basic"]
        units = [(f"basis-{index}", {"module": name, "basis_only": True, "owners": [],
                                   "basis": [name], "comparisons": ["strict"]})
                 for index, name in enumerate(ports)]
        # Two ports can share an upstream module and can import other ports.
        # The collector consumes the union of their official declaration rows.
        rows = [{"module": "Init.Core", "name": "Bool", "axioms": []},
                {"module": "Init.Core", "name": "Nat", "axioms": []},
                {"module": "Mathlib.Data.Nat.Fib.Basic", "name": "Nat.fib", "axioms": []}]
        paths = {"strict": "strict-path", "reference": "reference-path"}
        executable = self.directory / "omegaAudit"

        def compare(strict, reference, clients, basis, env, *, report, **kwargs):
            self.assertEqual((strict, reference), ("strict-path", "reference-path"))
            self.assertEqual(clients, [])
            self.assertEqual(basis, ports)
            worker.put_json(report, {"declarations": rows})

        with patch.object(worker.portable, "compare_consumers", side_effect=compare) as audit:
            worker.write_audits(units, {}, paths, self.directory, executable, None, {})

        audit.assert_called_once()
        receipts = [worker.json.loads((self.directory / key).read_text()) for key, _ in units]
        self.assertTrue(all(receipt["consumerModules"] == [] for receipt in receipts))
        self.assertCountEqual([row for receipt in receipts for row in receipt["declarations"]], rows)

    def test_audits_group_compatible_foundations_and_keep_native_init_separate(self):
        specs = [
            ("D5.First", ("OmegaInit.Core",), ["strict", "hosted"]),
            ("D5.Second", ("OmegaInit.Data.Bool",), ["strict", "hosted"]),
            ("D5.Native", (), ["strict"]),
            ("D5.Mixed", ("OmegaInit.Core",), ["hosted"]),
        ]
        units = [(name, {"module": name, "basis": list(basis), "comparisons": backends,
                         "owners": [name]}) for name, basis, backends in specs]
        found = {}

        def compare(search, reference, clients, basis, env, *, report, hosted, executable):
            identity = (search, tuple(clients))
            self.assertNotIn(identity, found)
            found[identity] = basis
            worker.put_json(report, {"declarations": [
                {"module": name, "name": name + ".proof", "axioms": []} for name in clients
            ]})

        paths = {"strict": "strict", "hosted": "hosted", "reference": "reference"}
        selections = {name: {} for name, _ in units}
        with patch.object(worker.portable, "compare_consumers", side_effect=compare):
            worker.write_audits(units, selections, paths, self.directory, "audit", ("raw", "view"), {})

        self.assertEqual(found, {
            ("strict", ("D5.First", "D5.Second")): ["OmegaInit.Core", "OmegaInit.Data.Bool"],
            ("strict", ("D5.Native",)): [],
            ("hosted", ("D5.First", "D5.Mixed", "D5.Second")): ["OmegaInit.Core", "OmegaInit.Data.Bool"],
        })
        for name, _ in units:
            receipt = worker.json.loads((self.directory / name).read_bytes())
            self.assertEqual(receipt["consumerModules"], [name])
            self.assertEqual(receipt["declarations"], [
                {"module": name, "name": name + ".proof", "axioms": []}
            ])

    def test_audit_preserves_shared_foundation_and_checks_all_planned_views(self):
        name = "D5.M"
        row = {"module": "Init.Core", "name": "Nat", "values": []}
        out = self.directory / "report.json"
        with patch.object(worker, "upstream_portable") as package:
            package.return_value.clean_environment.return_value = {"STRATALINT_CI_COMPUTE_BUDGET": "one-balance"}
            instance = worker.Worker({"compiler_dag":{"units":{}}}, {}, self.directory, self.store, budgeted=True)
        instance.external = []
        operations = []
        cache = self.directory / "audit-cache"
        record = "a" * 64 + ".json"

        def dispatch(argv, **kwargs):
            self.assertEqual(argv[:len(instance.budget)], instance.budget)
            args = argv[len(instance.budget) + 3:]
            operations.append(args[1])
            worker.main(args)

        def compare(search, ref, clients, basis, env, *, report, hosted, executable):
            self.assertEqual(executable, instance.audit_executable)
            self.assertEqual(clients, ["D5.Dependency", name])
            self.assertEqual(basis, ["OmegaInit.Core"])
            if hosted is None:
                (cache / "produced").mkdir(parents=True)
                worker.put_json(cache / "produced" / record, {"successful": True})
            else:
                restored = cache / "restored" / record
                self.assertEqual(worker.json.loads(restored.read_bytes()), {"successful": True})
            worker.put_json(report, {"declarations": [row, {"module": "D5.Dependency", "name": "helper"}]})
        unit = {"module":name, "owners":["D5.Dependency", name], "basis":["OmegaInit.Core"], "comparisons":["strict","hosted"]}
        with patch.object(worker.portable, "build_audit", side_effect=AssertionError("unexpected relink")), \
             patch.object(worker.portable, "compare_consumers", side_effect=compare) as audit, \
             patch.object(worker.portable, "backend_plan", return_value={"mathlibOnly": {}, "declarations": []}), \
             patch.object(worker, "upstream_portable") as package, patch.object(worker.subprocess, "run", side_effect=dispatch):
            package.return_value.clean_environment.return_value = {"OMEGA_AUDIT_CACHE": str(cache)}
            instance.units["report.json"] = unit
            instance.select_many([name])
            instance.select_many([name])
            instance.audits(["report.json"], self.directory)
            instance.compute("projection", self.directory, source=str(self.directory / "strict"))
            package.return_value.make_view.assert_called_once()
        self.assertEqual(operations, ["select", "audit", "projection"])
        self.assertEqual(audit.call_count, 2)
        self.assertEqual(worker.json.loads(out.read_text())["declarations"], [row])


    def test_linked_audit_tool_is_verified_and_materialized_without_rebuilding_its_imports(self):
        parent, tool = "1" * 64, "2" * 64
        module = "OmegaChecks.Audit"
        units = {key: dict(key=key, asset=key, fingerprint=key, members=[module],
                           artifact_kind="compiler", kind=kind, backend="product", module=module, deps=deps)
                 for key, kind, deps in ((parent, "compile", []), (tool, "tool", [parent]))}
        plan = {"compiler_dag": {"units": units}}
        source = self.directory / "linked"
        source.write_bytes(b"linked Omega audit")
        for who in ("producer", "consumer"):
            (self.directory / who).mkdir()
        with patch.object(worker, "upstream_portable"):
            producer = worker.Worker(plan, {}, self.directory / "producer", self.store)
            # The native Lake link consumes the already installed compiler output.
            producer.receipts[parent] = {"cache_id": "3" * 64, "sha256": "4" * 64}
            producer.installed.add(parent)
            with patch.object(worker.portable, "AUDIT", source), patch.object(worker.portable, "build_audit") as link:
                producer.execute([tool])
                link.assert_called_once_with(producer.environment)
            consumer = worker.Worker(plan, producer.receipts, self.directory / "consumer", self.store)
            consumer.install(tool)
            self.assertEqual(consumer.audit_executable.read_bytes(), source.read_bytes())
            self.assertTrue(consumer.audit_executable.stat().st_mode & 0o100)
            self.assertEqual(consumer.installed, {tool})
            consumer.installed.clear()
            blob = self.store.get(consumer.receipts[tool])
            blob.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "damaged"):
                consumer.install(tool)

    def test_projection_archive_allows_only_the_expected_foundation_files(self):
        raw = self.directory / "strict"; raw.mkdir()
        view = self.directory / "view"; view.mkdir()
        (raw / "OmegaInit.olean").write_bytes(b"strict")
        (view / "OmegaInit.olean").write_bytes(b"projected")
        # Hosted OmegaInit modules import the syntax modules that the projector copies beside them.
        syntax = Path(omega_package.HOSTED_SYNTAX) / "BinderSyntax.olean"
        (view / syntax).parent.mkdir(parents=True)
        (view / syntax).write_bytes(b"syntax")
        bundle = self.directory / "projection.tar"
        with patch.object(worker, "upstream_portable") as package:
            upstream = package.return_value
            upstream.syntax_members.return_value = {syntax.as_posix()}
            upstream.syntax_files.side_effect = omega_package.syntax_files
            upstream.foundation_files.side_effect = lambda tree: sorted(tree.glob("*.olean"))
            upstream.fingerprint.return_value = "selected-basis"
            worker.produce("projection", self.directory, {"source": str(raw)}, {})
            worker.pack_projection(view, bundle)
            target = self.directory / "target"
            self.assertEqual(worker.install_projection(raw, target, bundle), "selected-basis")
            self.assertEqual((target / "OmegaInit.olean").read_bytes(), b"projected")
            self.assertEqual((target / syntax).read_bytes(), b"syntax")
            (raw / "OmegaMath.olean").write_bytes(b"missing")
            with self.assertRaisesRegex(ValueError, "incomplete"):
                worker.install_projection(raw, self.directory / "incomplete", bundle)
            (raw / "OmegaMath.olean").unlink()
            upstream.syntax_members.return_value = {syntax.as_posix(), syntax.as_posix() + ".private"}
            with self.assertRaisesRegex(ValueError, "incomplete"):
                worker.install_projection(raw, self.directory / "syntax", bundle)
            for name in ("OmegaChecks/Audit.olean", "OmegaChecks/InitCompiler/Proofs.olean"):
                with self.subTest(name=name):
                    with tarfile.open(bundle, "w") as archive:
                        archive.addfile(tarfile.TarInfo(name))
                    with self.assertRaisesRegex(ValueError, "unexpected hosted projection member"):
                        worker.install_projection(raw, self.directory / "unexpected", bundle)

    def test_syntax_members_are_the_modules_that_the_projector_copies(self):
        listed = self.directory / omega_package.HOSTED_SYNTAX / "AutoParam.lean"
        listed.parent.mkdir(parents=True)
        listed.write_text("public def hostedModules := #[`OmegaChecks.InitCompiler.BinderSyntax,\n"
                          "  `OmegaChecks.InitCompiler.HostedBitVec]\n")
        with patch.object(omega_package, "SRC", self.directory):
            members = omega_package.syntax_members({"OmegaInit/Tactics.olean"})
            self.assertEqual(omega_package.syntax_members({"OmegaInit/Prelude.olean"}), set())
        self.assertEqual(members, {f"OmegaChecks/InitCompiler/{name}{part}"
                                   for name in ("BinderSyntax", "HostedBitVec")
                                   for part in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")})

    def test_hosted_view_keeps_projected_syntax_modules_beside_the_other_checks(self):
        source, view = self.directory / "strict", self.directory / "view"
        for tree, files in ((source, ("OmegaInit.olean", "OmegaChecks/InitCompiler/BinderSyntax.olean",
                                      "OmegaChecks/InitCompiler/Proofs.olean", "OmegaChecks/Audit.olean")),
                            (view, ("OmegaChecks/InitCompiler/BinderSyntax.olean",))):
            for name in files:
                (tree / name).parent.mkdir(parents=True, exist_ok=True)
                (tree / name).write_text(f"{tree.name} {name}")
        omega_package.link_other_roots(source, view)
        omega_package.link_other_roots(source, view)
        checks = view / "OmegaChecks"
        self.assertEqual((checks / "InitCompiler/BinderSyntax.olean").read_text(),
                         "view OmegaChecks/InitCompiler/BinderSyntax.olean")
        self.assertEqual((checks / "InitCompiler/Proofs.olean").read_text(),
                         "strict OmegaChecks/InitCompiler/Proofs.olean")
        self.assertEqual((checks / "Audit.olean").read_text(), "strict OmegaChecks/Audit.olean")
        self.assertFalse((view / "OmegaInit.olean").exists())

    def test_native_facet_uses_package_library_and_binds_linked_object_to_its_trace(self):
        native = self.directory / "lib/libomegamath_OmegaChecks_InitCompiler.so"
        native.parent.mkdir()
        obj = self.directory / "ir/OmegaChecks/InitCompiler/Proofs.c.o.export"
        obj.parent.mkdir(parents=True)
        trace = {"inputs": [["linkObjs", [[str(obj), "a"*16]]]]}
        Path(str(native) + ".trace").write_text(worker.json.dumps(trace))
        Path(str(obj) + ".hash").write_text("a"*16)
        compiler = object.__new__(worker.Compiler)
        lib = str(native.relative_to(self.directory))
        self.assertEqual(compiler.native_paths(self.directory, lib), [lib, str(obj.relative_to(self.directory))])
        Path(str(obj) + ".hash").write_text("b"*16)
        with self.assertRaisesRegex(ValueError, "shared-library input"):
            compiler.native_paths(self.directory, lib)

    def test_selected_output_is_bound_to_direct_prerequisite_bytes(self):
        plan = {"compiler_dag": {"units": {}}}
        parent = "1"*64
        key = "2"*64
        def node(identity, deps):
            return dict(key=identity, asset=identity, fingerprint=identity, members=["M"], artifact_kind="compiler",
                        kind="compile", backend="strict", module="M", context={}, deps=deps)
        plan["compiler_dag"]["units"] = {parent: node(parent, []), key: node(key, [parent])}
        def receipt(identity, deps):
            unit = node(identity, deps)
            base = {field:unit[field] for field in ("key","asset","fingerprint","members","artifact_kind")}
            return dict(base, sha256="a"*64, bytes=1, outcome="compile", version="omega-consumer-unit-v1")
        rows = {parent: receipt(parent, []), key: receipt(key, [parent])}
        for identity in (parent,key):
            rows[identity]["cache_id"] = worker.receipt_cache_id(identity, plan["compiler_dag"]["units"][identity], rows)
        with patch.object(worker, "upstream_portable"):
            instance = worker.Worker(plan, rows, self.directory, self.store)
        self.assertEqual(instance.validate(key), rows[key])
        rows[parent]["sha256"] = "b"*64
        with self.assertRaisesRegex(ValueError, "inputs"):
            instance.validate(key)

    def test_only_explicit_matching_strict_receipts_seed_a_cold_reference_query(self):
        name = "OmegaChecks.Helper"
        strict = dict(kind="compile", backend="strict", module=name, source="src/OmegaChecks/Helper.lean")
        ref = dict(strict, backend="reference", deps=["donor"], seed_from="donor")
        with patch.object(worker, "upstream_portable"):
            instance = worker.Worker({"compiler_dag": {"units": {"donor": strict}}}, {}, self.directory, self.store)
        compiler = Mock(library=self.directory / "reference-lib")
        row = {"outcome": "compile"}
        with patch.object(instance, "validate", return_value=row), patch.object(self.store, "get") as get:
            self.assertTrue(instance.seed_compiler(ref, compiler))
            get.assert_called_once_with(row)
            args = compiler.install.call_args.args
            self.assertEqual(args[:3], (row, get.return_value, None))
            target = compiler.library / "OmegaChecks/Helper.olean"
            target.parent.mkdir(parents=True)
            target.write_bytes(b"existing")
            self.assertFalse(instance.seed_compiler(ref, compiler))
            self.assertFalse(instance.seed_compiler(strict, compiler))
            self.assertEqual(get.call_count, 1)
            for changes in ({"deps": []}, {"source": "other"}, {"module": "OmegaChecks.Other"}, {"facet": "shared"}):
                with self.assertRaisesRegex(ValueError, "seed dependency"):
                    instance.seed_compiler(ref | changes, compiler)

    def test_product_donor_is_restored_for_a_cold_worker_selector_and_backend(self):
        module = "D5.Example"
        donor, target = "1" * 64, "2" * 64
        common = dict(kind="compile", module=module, source="D5/Example.lean", members=[module],
                      artifact_kind="compiler", context={})
        for backend in ("strict", "reference"):
            with self.subTest(backend=backend):
                units = {donor: dict(common, key=donor, asset=donor, fingerprint=donor, backend="product", deps=[]),
                         target: dict(common, key=target, asset=target, fingerprint=target, backend=backend,
                                      deps=[donor], seed_from=donor, select_backend=True)}
                plan = {"compiler_dag": {"units": units}}
                base = self.directory / backend
                producer_dir = base / "producer"
                consumer_dir = base / "consumer"
                producer_dir.mkdir(parents=True)
                consumer_dir.mkdir()
                source = producer_dir / "blob"
                source.write_bytes(b"verified product")
                with patch.object(worker, "upstream_portable"):
                    producer = worker.Worker(plan, {}, producer_dir, self.store)
                    receipt = producer.complete(donor, source, "compile")
                    consumer = worker.Worker(plan, {donor: receipt}, consumer_dir, self.store)
                def compiler(unit, hosted):
                    comp = Mock(name=unit["backend"], library=base / unit["backend"])
                    def install(row, archive, tree, temp):
                        self.assertEqual(row, receipt)
                        self.assertEqual(archive.read_bytes(), b"verified product")
                        if tree is None:
                            self.assertEqual(unit["backend"], backend)
                        else:
                            self.assertEqual(tree, consumer.views["product"])
                            (tree / "selector-import").write_bytes(archive.read_bytes())
                    comp.install.side_effect = install
                    comp.pack.side_effect = lambda directory, file, cache_id: file.write_bytes(b"verified backend")
                    return comp
                def select(names):
                    self.assertEqual(names, {module})
                    self.assertEqual((consumer.views["product"] / "selector-import").read_bytes(), b"verified product")
                with patch.object(worker, "Compiler", side_effect=compiler) as compiled, \
                     patch.object(consumer, "select_many", side_effect=select):
                    consumer.execute([target])
                    compiled.build.assert_called_once()
                self.assertEqual(consumer.receipts[target]["outcome"], "compile")
                self.assertIn(donor, consumer.installed)


if __name__ == "__main__":
    unittest.main()
