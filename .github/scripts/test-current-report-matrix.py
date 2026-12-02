import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).with_name("current-report-matrix.py")
spec = importlib.util.spec_from_file_location("current_report_matrix", SCRIPT)
matrix = importlib.util.module_from_spec(spec)
spec.loader.exec_module(matrix)


def scope(count, docs=None):
    definitions = docs or {}
    return {"targets": [f"D5.M{i}" for i in range(count)], "programs": ["Test.Internal", "Inspector.Test"],
            "paths": list(definitions), "definitions": definitions, "cache_suites": []}


class ReportMatrixTests(unittest.TestCase):
    def test_cli_serial_and_parallel_routes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            plan = root / "plan"
            for size, expected in ((0, []), (80, []), (81, [{"batch": 0}, {"batch": 1}])):
                plan.write_text(json.dumps(scope(size)))
                result = subprocess.check_output([sys.executable, "-B", SCRIPT, "matrix", plan])
                self.assertEqual(json.loads(result), {"include": expected})
            subprocess.run([sys.executable, "-B", SCRIPT, "select", plan, "1", root / "shard"], check=True)
            result = json.loads((root / "shard").read_bytes())
            self.assertEqual(result["targets"], ["D5.M80"])
            self.assertEqual(result["programs"], [])
            self.assertIn("cache_suites", result)
            self.assertRaises(ValueError, matrix.select, scope(0), -1, [])

    def test_claims_keep_their_shared_roots_and_each_program_runs_once(self):
        source = scope(220)
        source["definitions"] = {
            "Blueprint/A.scribe.cs": source["targets"][:75],
            "Blueprint/B.scribe.cs": source["targets"][60:130],
        }
        source["paths"] = list(source["definitions"])
        jobs = matrix.layout(source)
        self.assertGreater(len(jobs), 2)
        self.assertEqual(set(source["targets"]), {name for job in jobs for roots, _ in job for name in roots})
        seen = []
        for job in jobs:
            for roots, docs in job:
                for doc in docs:
                    self.assertTrue(set(source["definitions"][doc]) <= set(roots))
                    seen.append(doc)
        self.assertCountEqual(seen, source["paths"])
        self.assertEqual([p for batch in range(len(jobs)) for p in matrix.select(source, batch, jobs)["programs"]],
                         source["programs"])

    def test_matrix_cap_and_native_argument_limit(self):
        source = scope(24_000)
        jobs = matrix.layout(source)
        self.assertEqual(len(jobs), 256)
        self.assertTrue(any(len(job) > 1 for job in jobs))
        self.assertEqual(sum(len(roots) for job in jobs for roots, _ in job), 24_000)
        with patch.object(matrix, "ARGV_LIMIT", 35):
            jobs = matrix.layout(scope(80))
            for job in jobs:
                for roots, _ in job:
                    self.assertLessEqual(sum(len(name) + 1 for name in roots), 35)
            source = scope(10)
            source["paths"] = ["doc"]
            source["definitions"] = {"doc": source["targets"]}
            with self.assertRaisesRegex(ValueError, "single Scribe document"):
                matrix.layout(source)

    def test_build_collect_validates_all_members_and_failed_job_reruns(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = scope(81, {"Blueprint/A.scribe.cs": ["D5.M0"]})
            plan, manifest = root / "plan", root / "manifest"
            manifest.write_bytes(b"D5/M0.lean\0")
            plan.write_text(json.dumps(source))
            jobs = matrix.layout(source)
            artifacts = root / "download"
            artifacts.mkdir()
            env = {"CI_CHANGED_PATHS_FILE": str(manifest), "GITHUB_RUN_ID": "13", "GITHUB_RUN_ATTEMPT": "1",
                   "GITHUB_REPOSITORY": "test/repo", "GITHUB_SHA": "1" * 40, "CI_BASE": "2" * 40,
                   "CURRENT_PLAN_ID": "current-plan-13-1", "STRATALINT_LEAN_PRODUCER_DLL": "/verified/producer.dll"}
            output = root / "list"
            commands = []

            def execute(argv, *, env, check):
                self.assertTrue(check)
                commands.append(argv)
                if argv[:2] == ["make", "lean-report-scoped"]:
                    self.assertEqual(env["LEAN_NUM_THREADS"], "1")
                    self.assertEqual(env["FULL_BUILD"], "0")
                    report = Path(env["LEAN_REPORT"])
                    logs = Path(str(report) + ".logs")
                    logs.mkdir()
                    (logs / "scope.log").write_text("native scope discovery")
                    (report.parent / ".logs").mkdir(exist_ok=True)
                    for suffix in matrix.publication.SUFFIXES:
                        matrix.publication.member(report, suffix).write_bytes((argv[2] + suffix).encode())
                if "content-check" in argv:
                    checked = [p for p in Path(argv[-1]).read_bytes().split(b"\0") if p]
                    if checked:
                        self.assertIn(b"D5/M0.lean", Path(argv[-3]).read_bytes().split(b"\0"))

            def artifact(batch, attempt=1):
                return artifacts / f"current-reports-current-plan-13-1-{batch}-{attempt}"

            with patch.dict(os.environ, env), patch.object(matrix.ci_contract, "git", return_value=b"1" * 40), \
                    patch.object(matrix.subprocess, "run", side_effect=execute):
                original = Path.cwd()
                os.chdir(root)
                self.addCleanup(os.chdir, original)
                (root / "src/Test").mkdir(parents=True)
                (root / "src/Test/Internal.lean").touch()
                (root / "lakefile.toml").write_text('testDriver = "test"')
                matrix.build(plan, 0, source, jobs, artifact(0))
                with self.assertRaisesRegex(ValueError, "incomplete"):
                    matrix.collect(plan, jobs, artifacts, output)
                matrix.build(plan, 1, source, jobs, artifact(1))
                expected_members = {"report-0.json" + suffix for suffix in matrix.publication.SUFFIXES}
                self.assertEqual({path.name for path in artifact(1).iterdir()}, expected_members | {"receipt.json"})
                self.assertEqual(sum(argv[-2:] == ["--", "Test.Internal"] for argv in commands), 1)
                self.assertEqual(sum("content-check" in argv for argv in commands), 2)
                matrix.collect(plan, jobs, artifacts, output)
                self.assertEqual(output.read_bytes(), b"".join(
                    os.fsencode((artifact(i) / "report-0.json").resolve()) + b"\0" for i in range(len(jobs))))
                with patch.dict(os.environ, GITHUB_RUN_ATTEMPT="2"):
                    matrix.build(plan, 1, source, jobs, artifact(1, 2))
                    matrix.collect(plan, jobs, artifacts, output)
                    self.assertIn(os.fsencode(artifact(1, 2).resolve()), output.read_bytes())
                    for key, value in (("GITHUB_RUN_ID", "99"), ("CI_BASE", "a" * 40), ("GITHUB_REPOSITORY", "other/repo")):
                        with patch.dict(os.environ, {key: value}), self.assertRaisesRegex(ValueError, "mismatch"):
                            matrix.collect(plan, jobs, artifacts, output)
                    manifest.write_bytes(b"other\0")
                    with self.assertRaisesRegex(ValueError, "mismatch"):
                        matrix.collect(plan, jobs, artifacts, output)
                    manifest.write_bytes(b"D5/M0.lean\0")
                    previous = plan.read_bytes()
                    plan.write_bytes(previous + b"\n")
                    with self.assertRaisesRegex(ValueError, "mismatch"):
                        matrix.collect(plan, jobs, artifacts, output)
                    plan.write_bytes(previous)
                    for suffix in matrix.publication.SUFFIXES:
                        member = matrix.publication.member(artifact(1, 2) / "report-0.json", suffix)
                        data = member.read_bytes()
                        member.write_bytes(b"corruption")
                        with self.assertRaisesRegex(ValueError, "mismatch"):
                            matrix.collect(plan, jobs, artifacts, output)
                        member.unlink()
                        with self.assertRaisesRegex(ValueError, "missing"):
                            matrix.collect(plan, jobs, artifacts, output)
                        member.write_bytes(data)
                    extra = artifact(0) / "unexpected"
                    extra.touch()
                    with self.assertRaisesRegex(ValueError, "mismatch"):
                        matrix.collect(plan, jobs, artifacts, output)
                os.chdir(original)


if __name__ == "__main__":
    unittest.main()
