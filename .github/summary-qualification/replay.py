"""Replay the old archive, the independent command, and restoration from identical inputs."""
from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile

HOST = "the-omega-institute/trureturing"
TOOLS = "the-omega-institute/trureturing-tools"
HERE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def get_artifact(artifact, checksum):
    data = subprocess.check_output([
        "gh", "api", "--allow-escape-sequences",
        f"repos/{HOST}/actions/artifacts/{artifact}/zip",
    ])
    if "sha256:" + digest(data) != checksum:
        raise ValueError(f"artifact {artifact} differs from GitHub's original digest")
    return data


def extract_flat(data, destination):
    destination.mkdir(exist_ok=True, parents=True)
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        for name in archive.namelist():
            if not re.fullmatch(r"[\w.-]+\.json", name, flags=re.ASCII):
                raise ValueError(f"unexpected artifact member {name}")
            (destination / name).write_bytes(archive.read(name))


def run_case(case, binary, workspace, captured=None):
    pin = case["pin"]
    evidence = workspace / "samples"
    if captured is None:
        for name, (artifact, checksum) in case["artifacts"].items():
            destination = evidence / name if name.startswith("samples-") else workspace / "archive"
            extract_flat(get_artifact(artifact, checksum), destination)
        reference = workspace / "archive" / "summary.json"
    else:
        evidence = captured / "samples"
        reference = captured / "summary.json"

    url = f"https://github.com/{TOOLS}/releases/download/{pin['version']}/trureturing-tools.tar.gz"
    if captured is None:
        with urllib.request.urlopen(url, timeout=90) as response:
            old_archive = response.read()
        if digest(old_archive) != pin["sha256"]:
            raise ValueError(f"original archive differs from {pin['version']}")
        with tarfile.open(fileobj=io.BytesIO(old_archive), mode="r:gz") as archive:
            archive.extractall(workspace, filter="data")

    common = ["summary", "--evidence", str(evidence)]
    if case["request_cgroup"]:
        common.append("--request-cgroup")

    retired = workspace / "without-tools"
    retired.mkdir()
    assert not (retired / "Meta/tools-release.json").exists() and not (retired / "tools").exists()

    def invoke(command, label):
        output = workspace / (label + ".json")
        installed_workflow = os.environ.get("BENCHMARK_SUMMARY_WORKFLOW")
        if label != "rollback" and installed_workflow:
            root = Path(os.environ["GITHUB_WORKSPACE"])
            workflow = Path(installed_workflow).read_text()
            selected = workflow.split("\n  evaluate:\n",1)[1].split("      - name: Evaluate complete request evidence\n",1)[1]
            shell = selected.split("        run: |\n",1)[1].split("      - uses: ",1)[0]
            import textwrap
            shell = textwrap.dedent(shell)
            (retired / "benchmark-summary-controller").mkdir(exist_ok=True)
            profile = retired / "benchmark-summary-controller/Meta"
            if not profile.exists():
                profile.symlink_to(root/"Meta",target_is_directory=True)
            assert not (profile / "tools-release.json").exists()
            result_file = workspace / "summary.json"
            result_file.unlink(missing_ok=True)
            env = os.environ | {"GITHUB_WORKSPACE":str(retired),"RUNNER_TEMP":str(workspace),
                                "REQUEST_CGROUP":"true" if case["request_cgroup"] else "false"}
            p = subprocess.run(["bash","-e","-o","pipefail","-c",shell],cwd=retired,env=env,capture_output=True)
            if result_file.is_file():
                result_file.replace(output)
        else:
            p = subprocess.run(command + common + ["--output", str(output)],
                               cwd=(workspace if label == "rollback" else retired), capture_output=True)
        payload = output.read_bytes() if output.exists() else None
        diagnostic = (p.stderr.splitlines() or [b""])[-1].decode()
        if p.returncode != case["exit"] or diagnostic != case["diagnostic"]:
            raise ValueError(f"{label} exited {p.returncode}: {p.stderr.decode()}")
        if payload != (reference.read_bytes() if reference.exists() else None):
            raise ValueError(f"{label} differs from archived summary")
        return payload, p.stdout

    native = [str(binary)]
    adoption = invoke(native, "adopted")
    if captured is None:
        rollback = invoke([sys.executable, "-B", "tools/benchmarks/scoped_report.py"], "rollback")
    else:
        original = captured / "legacy.stdout"
        if not original.exists():
            raise ValueError(f"missing original console capture for {case['run']}")
        rollback = (reference.read_bytes() if reference.exists() else None, original.read_bytes())
    restored = invoke(native, "restored")
    if adoption != rollback or adoption != restored:
        raise ValueError("console or archived output changed across adoption, rollback and restoration")
    payload, console = adoption
    return {
        "run": case["run"], "job": case["job"], "candidate": case["candidate"],
        "pin": pin, "request_cgroup": case["request_cgroup"], "exit": case["exit"],
        "artifacts": case["artifacts"], "summary_sha256": digest(payload) if payload else None,
        "console_sha256": digest(console),
    }


def main():
    binary = Path(sys.argv[1]).resolve()
    output = Path(sys.argv[2]).resolve()
    captured = Path(sys.argv[3]).resolve() if len(sys.argv) > 3 else None
    cases = json.loads((HERE / "history.json").read_bytes())
    with tempfile.TemporaryDirectory(prefix="scoped-summary-replay-") as scratch:
        results = []
        for case in cases:
            workspace = Path(scratch) / str(case["run"])
            workspace.mkdir()
            results.append(run_case(case, binary, workspace, captured / str(case["run"]) if captured else None))
    output.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
