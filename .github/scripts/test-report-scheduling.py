"""Exercise Report readers and worker handoff."""

import json
import os
from pathlib import Path
import subprocess
import sys
import textwrap
import tempfile
import unittest


class ReportScheduleTest(unittest.TestCase):
    def test_historical_extraction_uses_only_the_workers_pinned_reader(self):
        script = Path(__file__).with_name("report_progress.py")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            pinned = root / "runtime/tools/scripts/worktree"
            pinned.mkdir(parents=True)
            (pinned / "lean_module_shards.py").touch()
            (pinned / "lean_generation_facets.py").write_text(
                "def materialize(root, reports, inputs, *, prebuilt):\n"
                "    assert prebuilt and inputs == {'A'} and reports == ['A']\n"
                "    print('pinned')\n")
            (root / "lean_generation_facets.py").write_text("raise AssertionError('untrusted reader')")
            env = dict(os.environ, PYTHONPATH=str(root),
                       STRATALINT_LEAN_PRODUCER_DLL=str(root / "runtime/managed/StrataLint.Lean.dll"))
            result = subprocess.run([sys.executable, "-B", script, "extract"], cwd=root, env=env,
                                    input=json.dumps(dict(reports=["A"], inputs=["A"])),
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), "pinned")

    def test_historical_worker_rejects_an_unbound_program_before_opening_a_plan(self):
        script = Path(__file__).with_name("report_progress.py")
        env = dict(os.environ, TRURETURING_REPORT_PUBLICATION="/other", TRURETURING_REPORT_CACHE="/cache")
        for verb in ("work", "cache-final-lane"):
            result = subprocess.run([sys.executable, "-B", script, verb], env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("unbound", result.stderr)
            self.assertEqual(result.stdout, "")

    def test_protected_report_jobs_use_source_report_readers(self):
        github = Path(__file__).resolve().parents[1]
        for job, owner in (("report-source", "report-workflow"), ("report-backfill", "build/report-workflow"),
                           ("generation-compile", "report-workflow")):
            workflow = (github / f"workflows/ci-lean-{job}.yml").read_text()
            self.assertIn(f"uses: ./{owner}/.github/actions/lean-report-cache/readers", workflow)
            self.assertIn("/Meta/source-tool-route/mise.toml", workflow)
            self.assertIn("TRURETURING_REPORT_WORKER_RUNTIME: ${{ steps.report_readers.outputs.runtime }}", workflow)
            if job == "generation-compile":
                self.assertLess(workflow.index("id: report_readers"), workflow.index("lake -d tools/lean-inspector-reg"))
        action = github / "actions/lean-report-cache/readers/action.yml"
        command = textwrap.dedent(action.read_text().split("      run: |\n", 1)[1])
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            action_path = root / "report-workflow/.github/actions/lean-report-cache/readers"
            action_path.mkdir(parents=True)
            (action_path / "worker-profile.sh").write_bytes((action.parent / "worker-profile.sh").read_bytes())
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.org",
                            "-c", "commit.gpgsign=false", "commit", "--allow-empty", "-qm", "source"],
                           cwd=root, check=True)
            worker = root / "reader"
            worker.write_text('#!/bin/bash\n[[ "$*" == "--host-root $PWD report-worker prepare" ]] || exit 2\n'
                              'echo "$PWD/readers"\n')
            worker.chmod(0o700)
            (root / "readers").mkdir()
            module = root / "readers/lean_module_remote.py"
            shim = """
            mise() {
              case "$3" in
                install) echo "install $4" >> calls ;;
                exec) echo "$ROUTE" ;;
                which) echo "$PWD/reader" ;;
                *) return 2 ;;
              esac
            }
            """
            for route, expected in [
                ("route=pinned", ["install http:chrono-ci", "install http:trureturing-compiled-judge-runtime"]),
                ("route=historical", ["install http:chrono-ci"]),
            ]:
                with self.subTest(route=route):
                    calls = root / "calls"
                    output = root / "output"
                    calls.unlink(missing_ok=True)
                    output.write_text("")
                    module.touch()
                    env = dict(os.environ, GITHUB_WORKSPACE=str(root), WORKFLOW_SHA="a" * 40,
                               GITHUB_ACTION_PATH=str(action_path),
                               GITHUB_OUTPUT=str(output), ROUTE=route)
                    args = ["bash", "-c", textwrap.dedent(shim) + command]
                    result = subprocess.run(args, cwd=root, env=env, capture_output=True)
                    self.assertEqual(result.returncode == 0, route != "route=historical", result.stderr)
                    self.assertEqual(calls.read_text().splitlines(), expected)
                    expected_outputs = f"readers={root}/readers\nruntime={worker}\n" if route == "route=pinned" else ""
                    self.assertEqual(output.read_text(), expected_outputs)
                    if route == "route=pinned":
                        module.unlink()
                        output.write_text("")
                        failed = subprocess.run(args, cwd=root, env=env)
                        self.assertNotEqual(failed.returncode, 0)
                        self.assertEqual(output.read_text(), "")

    def test_report_worker_recovery_requires_the_exact_source_and_profile(self):
        readers = Path(__file__).resolve().parents[1] / "actions/lean-report-cache/readers"
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            # Supply only the historical Git observations. Hash the recovery
            # profile with the real Git executable.
            git = root / "git"
            git.write_text("""#!/bin/bash
case "$1" in
  -C) echo "$SOURCE" ;;
  hash-object)
    if [[ "$3" == "$GITHUB_WORKSPACE/Meta/report-worker-managed-lean/mise.toml" ]]; then
      echo "$ORIGINAL"
    else
      PATH="$ORIGINAL_PATH" exec git "$@"
    fi ;;
  *) exit 2 ;;
esac
""")
            git.chmod(0o700)
            old = "a9d6bef9fa3cf47f592c12179f47a9031c69ba49"
            later = "deb2207c31c5a59b7457834eb67af988b9e44f86"
            for source, original in [
                ("0789dc8bdf4c07116fd619143fea58a8ec733020", old),
                ("f218090938d8d4e77e1adbdf837dae566f4b3803", later),
                ("c215b156ba1ea1f317e274d8b66ac956c9b28d2a", later),
            ]:
                for observed in [old, later, ""]:
                    env = dict(os.environ, PATH=f"{root}:{os.environ['PATH']}", ORIGINAL_PATH=os.environ["PATH"],
                               SOURCE=source, ORIGINAL=observed, GITHUB_WORKSPACE=str(root))
                    result = subprocess.run(["bash", readers / "worker-profile.sh"], env=env,
                                            capture_output=True, text=True)
                    self.assertEqual(result.returncode == 0, observed == original, result.stderr)
                    expected = f"{readers}/recovery-757\n" if original == observed else ""
                    self.assertEqual(result.stdout, expected)

    def test_report_worker_retries_gateway_errors_before_building_facets(self):
        workflow = Path(__file__).resolve().parents[1] / "workflows/report-release-publish.yml"
        step = workflow.read_text().split("      - name: Prepare pinned Omega package facets", 1)[1]
        command = textwrap.dedent(step.split("        run: |\n", 1)[1].split("      - name:", 1)[0])
        cases = [
            ("E_DISTRIBUTION: download failed: HTTP 502 (exit status: 22)", 1, 0, 2),
            ("E_DISTRIBUTION: download failed: HTTP 504", 3, 22, 3),
            ("E_DISTRIBUTION: digest mismatch", 1, 22, 1),
        ]
        for error, failures, status, attempts in cases:
            with self.subTest(error=error), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                setup = """
                trureturing-omega-release() {
                  test "$1" = --install-only || return 2
                  echo attempt >> calls
                  if (( $(wc -l < calls) <= FAILURES )); then echo "$ERROR" >&2; return 22; fi
                }
                sleep() { :; }
                lake() { touch built; }
                """
                result = subprocess.run(["bash", "-e", "-c", textwrap.dedent(setup) + command],
                                        cwd=root, capture_output=True,
                                        env=dict(os.environ, ERROR=error, FAILURES=str(failures)))
                self.assertEqual(result.returncode, status)
                self.assertEqual(len((root / "calls").read_text().splitlines()), attempts)
                self.assertEqual((root / "built").exists(), status == 0)

    def test_automatic_and_manual_wakes_enter_the_same_exclusive_report_job(self):
        workflows = Path(__file__).resolve().parents[1] / "workflows"
        entry = (workflows / "report-release-publish.yml").read_text()
        source = (workflows / "ci-lean-report-source.yml").read_text()
        writer = (workflows / "ci-lean-report-writer.yml").read_text()
        concurrency, jobs = entry.split("concurrency:", 1)[1].split("jobs:", 1)
        for trigger in ("workflow_run", "schedule", "workflow_dispatch"):
            self.assertIn(f"github.event_name == '{trigger}'", concurrency)
            self.assertIn(f"github.event_name == '{trigger}'", jobs)
        self.assertIn("github.run_attempt == 1 && !inputs.source && 'lean-report-generation-intake-v1'", concurrency)
        self.assertIn("format('lean-report-request-{0}-{1}', github.run_id, github.run_attempt)", concurrency)
        self.assertIn("queue: single", concurrency)
        self.assertNotIn("lean-report-generation-publisher-v1", concurrency)
        self.assertEqual(jobs.count("group: lean-report-generation-publisher-v1"), 1)
        self.assertIn("group: lean-report-generation-publisher-v1\n      cancel-in-progress: false\n      queue: max", jobs)
        self.assertIn("uses: ./.github/workflows/ci-lean-report-writer.yml", jobs)
        self.assertNotIn("concurrency:", writer)
        self.assertIn("cancel-in-progress: false", concurrency)
        self.assertIn("backfill_source: ${{ inputs.source || '' }}", jobs)
        self.assertIn("if: ${{ !inputs.backfill_source }}", writer)
        parent, worker = jobs.split("\n  worker:", 1)
        self.assertEqual(parent.count("actions: write"), 1)
        self.assertNotIn("actions: write", worker)
        self.assertIn("actions: read", worker)
        self.assertIn("github.actor == 'github-actions[bot]' && github.triggering_actor == 'github-actions[bot]'", worker)
        self.assertIn("!inputs.owner_run", parent)
        self.assertIn("lean-report-worker-{0}-{1}-{2}-{3}-{4}", concurrency)
        self.assertIn("Report worker {0}/{1} {2}/{3}/{4}", entry)
        self.assertEqual(source.count("actions: write"), 1)
        self.assertIn("operation: coordinate", source)
        self.assertNotIn("  progress:\n", source)
        self.assertNotIn("strategy:", source)
        self.assertNotIn("steps.compiler_plan", source)
        verifier, source_checkout = worker.split("- name: Check out the verified report source", 1)
        self.assertIn("path: report-verifier\n", verifier)
        self.assertIn("working-directory: report-verifier\n", verifier)
        source_checkout = source_checkout.split("- name:", 1)[0]
        self.assertNotIn("path:", source_checkout)
        self.assertNotIn("sparse-checkout", source_checkout)
        self.assertIn("ref: ${{ steps.owner.outputs.workflow_sha }}", worker)
        self.assertIn("run-id: ${{ inputs.owner_run }}", worker)
        self.assertIn("artifact-ids: ${{ inputs.artifact }}", worker)
        self.assertIn("digest-mismatch: error", worker)
        self.assertIn("needs: backlog", writer)
        self.assertEqual(writer.count("uses: ./.github/workflows/ci-lean-report-source.yml"), 2)

    def test_child_plan_must_agree_with_verified_source_attempt_and_nonempty_lane(self):
        workflow = Path(__file__).resolve().parents[1] / "workflows/report-release-publish.yml"
        block = workflow.read_text().split("      - name: Check assignment source, compiler attempt and lane\n", 1)[1]
        command = textwrap.dedent(block.split("        run: |\n", 1)[1].split("      - ", 1)[0])
        source = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        plan = dict(layout={"source": source}, parent={"run": 57, "attempt": 2},
                    lanes=[{"modules": ["D5.Ready"], "owners": []}, {"modules": [], "owners": ["Alpha"]}])
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp) / "report-progress"
            directory.mkdir()
            compiler = dict(kind="compiler", source=source, compiler_dag={})
            (directory / "module-plan.json").write_text(json.dumps(compiler))
            env = dict(os.environ, RUNNER_TEMP=temp, SOURCE=source, COMPILER_RUN="57", COMPILER_ATTEMPT="2")
            cases = [(plan, "0", True), (plan, "1", True), (plan, "2", False),
                     (dict(plan, layout={"source": "a" * 40}), "0", False),
                     (dict(plan, parent={"run": 57, "attempt": 1}), "0", False),
                     (dict(plan, lanes=[{"modules": [], "owners": []}]), "0", False)]
            for item, lane, valid in cases:
                with self.subTest(plan=item, lane=lane):
                    (directory / "report-plan.json").write_text(json.dumps(item))
                    result = subprocess.run(["bash", "-c", command], env=dict(env, LANE=lane))
                    self.assertEqual(result.returncode == 0, valid)


if __name__ == "__main__":
    unittest.main()
