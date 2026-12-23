"""Exercise the real compiler report seed step with the installed independent release."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ROOT / ".github/workflows/ci-lean-generation-compile.yml"
PROFILE = "Meta/final-report-seed/mise.toml"
HELPERS = (
    "Meta/module-report-plan/mise.toml",
    ".github/scripts/report_progress_units.py",
    ".github/scripts/restore_report_progress.py",
    ".github/scripts/report_backlog.py",
    ".github/actions/lean-cache-shards/pin-source.py",
)


def seed_step():
    match = re.search(
        r"(?ms)^      - name: Seed this report lane from verified batches at the pinned source\n"
        r".*?^        run: \|\n(.*?)(?=^      - )", WORKFLOW.read_text(),
    )
    return "\n".join(line[10:] for line in match[1].splitlines()) + "\n"


class FinalReportSeedEntryTest(unittest.TestCase):
    def test_workflow_uses_its_profile_on_a_source_without_aggregate_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "--quiet", root], check=True)
            subprocess.run(["git", "-C", root, "-c", "user.name=Seed fixture",
                            "-c", "user.email=fixture@example.invalid",
                            "commit", "--quiet", "--allow-empty", "-m", "Pinned source"], check=True)
            source = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
            for path in (PROFILE, *HELPERS):
                output = root / "report-workflow" / path
                output.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / path, output)
            shadow = root / "report-workflow/tools/scripts/worktree/lean_artifact_inventory.py"
            shadow.parent.mkdir(parents=True)
            shadow.write_text("raise AssertionError('workflow tools shadowed the pinned reader')\n")
            version = f"lean-modules-{source}"
            plan = dict(kind="report", schema="lean-module-shards-v1", source=source,
                        version=version + "-report", compiler_version=version, lanes=[[]], shards={})
            (root / "module-plan.json").write_text(json.dumps(plan))
            for workflow_sha in (source, "b" * 40):
                with self.subTest(workflow_sha=workflow_sha):
                    env = dict(os.environ, GITHUB_WORKSPACE=str(root), RUNNER_TEMP=str(root),
                               WORKFLOW_SHA=workflow_sha, COMPILER_SOURCE=source, MODULE_LANE="1",
                               MISE_ACTIVATE_AGGRESSIVE="1")
                    result = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", seed_step()],
                                            cwd=root, env=env, capture_output=True, text=True, timeout=90)
                    self.assertEqual(result.returncode, 1, result)
                    self.assertIn("report lane differs from the pinned source or plan", result.stderr)
                    self.assertFalse((root / ".lake").exists())


if __name__ == "__main__":
    unittest.main()
