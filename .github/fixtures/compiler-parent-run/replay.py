"""Run the exact rendered gates against isolated offline GitHub observations."""
import argparse
import base64
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import tomllib
import zipfile

import yaml

from adoption import BIND, CHECKOUT, EARLY, INSTALL, INSTALLER, LATE, MISE, POLICY, PROFILE, TOOL, WORKING
from adoption import require, seal, sha

GH = r'''
import json, os, sys
from pathlib import Path
directory = Path(os.environ["REPLAY_CASE"])
calls = directory / "requests.jsonl"
history = calls.read_text().splitlines() if calls.exists() else []
args = sys.argv[1:]
assert os.environ["GH_TOKEN"] == "fixture-token"
assert args[0] == "api" and args[-1] == os.environ["REPLAY_ROUTE"]
assert "--method" not in args or args[args.index("--method") + 1] == "GET"
assert "--hostname" not in args or args[args.index("--hostname") + 1] == "github.com"
assert not set(args) & {"-f", "--raw-field", "-F", "--field", "--input"}
with calls.open("a") as f:
    f.write(json.dumps(args) + "\n")
rows = json.loads((directory / "responses.json").read_text())
assert len(history) < len(rows), f"Unexpected extra read {len(history)+1}"
status, body = rows[len(history)]
if "--include" in args:
    print(f"HTTP/2.0 {status}\r\nContent-Type: application/json\r\n\r\n", end="")
if isinstance(body, str):
    print(body)
else:
    print(json.dumps(body))
if status != 200:
    print(f"gh: HTTP {status}", file=sys.stderr)
    sys.exit(1)
'''


def workflow(text):
    return yaml.safe_load(text)


def named(doc, label):
    step, = [step for step in doc["jobs"]["build"]["steps"] if step.get("name") == label]
    return step


def verify_structure(base_text, candidate_text):
    old, new = map(workflow, (base_text, candidate_text))
    oldjob, job = (value["jobs"]["build"] for value in (old, new))
    oldsteps, newsteps = oldjob.pop("steps"), job.pop("steps")
    require(old == new, "Workflow trigger, job identity, permissions or dispatch inputs changed")
    owns = {CHECKOUT, INSTALL, BIND, EARLY, LATE}
    require([s for s in oldsteps if s.get("name") not in owns] ==
            [s for s in newsteps if s.get("name") not in owns], "An unrelated step changed")
    names = [s.get("name") for s in newsteps]
    begin = names.index(CHECKOUT)
    require(names[begin:begin + 5] == [CHECKOUT, INSTALL, BIND, EARLY, "Download the parent pin and attempt plan"],
            "Initial publisher steps are not immediately before download")
    require(names[names.index(LATE) + 1] == "Complete the parent compiler assignment",
            "Second publisher read is not immediately before checkpoint writes")
    steps = {s["name"]: s for s in newsteps if s.get("name") in owns}
    require(all(s["if"] == "inputs.kind != 'report'" for s in steps.values()), "Report-mode condition changed")
    require(steps[CHECKOUT]["with"] == {
        "ref": "${{ github.workflow_sha }}", "path": "compiler-publisher-workflow",
        "filter": "blob:none", "sparse-checkout-cone-mode": False,
        "sparse-checkout": "/" + PROFILE, "persist-credentials": False,
    }, "Checkout is not the protected sparse profile")
    require(steps[INSTALL]["uses"] == INSTALLER and steps[INSTALL]["with"] == {
        "version": MISE, "working_directory": WORKING, "install_args": TOOL, "cache": False,
        "env": False, "export_path": False,
    }, "Mise setup differs from the protected isolated profile")
    require(steps[BIND]["working-directory"] == WORKING, "Binding looks outside the protected profile")
    expected_env = {"MISE_CEILING_PATHS": "${{ github.workspace }}/compiler-publisher-workflow",
                    "MISE_DATA_DIR": "${{ runner.temp }}/compiler-publisher-mise"}
    require(steps[INSTALL]["env"] == steps[BIND]["env"] == expected_env, "Installation scope differs")
    require(steps[EARLY]["run"] == steps[LATE]["run"], "The protected calls differ")
    for label in (EARLY, LATE):
        env = steps[label]["env"]
        require(env["GH_TOKEN"] == "${{ github.token }}" and json.loads(env["CHRONO_PUBLISHER_POLICY"]) == POLICY,
                f"{label} has a different token or policy")
    for step in (CHECKOUT, INSTALL, BIND):
        require("token" not in json.dumps(steps[step]).lower(), "Publisher credential escaped the calls")
    return steps


def run(argv, cwd, env, timeout=120):
    result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
    return {"exit": result.returncode, "stdout": result.stdout, "stderr": result.stderr}


def expand(env, workspace, temp):
    return {k: v.replace("${{ github.workspace }}", str(workspace)).replace("${{ runner.temp }}", str(temp))
            for k, v in env.items()}


def staged_install(work, steps, pin, expected, env):
    workspace, temp = work / "checkout", work / "temp"
    workspace.mkdir(parents=True)
    temp.mkdir()
    # Materialize the exact profile named by the sparse checkout step from its protected revision.
    pin_path = workspace / steps[CHECKOUT]["with"]["path"] / steps[CHECKOUT]["with"]["sparse-checkout"].lstrip("/")
    pin_path.parent.mkdir(parents=True)
    pin_path.write_text(pin)
    checkout = {"path": steps[CHECKOUT]["with"]["sparse-checkout"], "sha256": sha(pin_path.read_bytes())}
    install = steps[INSTALL]
    env = env | expand(install["env"], workspace, temp) | {"RUNNER_TEMP": str(temp)}
    workdir = workspace / install["with"]["working_directory"]
    trust = run(["mise", "trust", pin_path], workdir, env)
    require(trust["exit"] == 0, trust["stderr"])
    installation = run(["mise", "install", install["with"]["install_args"]], workdir, env)
    require(installation["exit"] == 0, installation["stderr"])
    bind = steps[BIND]
    binding = run(["bash", "-e", "-c", bind["run"]], workspace / bind["working-directory"],
                  env | expand(bind["env"], workspace, temp))
    require(binding["exit"] == 0, binding["stderr"])
    binary = temp / "compiler-publisher/chrono-ci"
    require(sha(binary.read_bytes()) == expected and (binary.stat().st_mode & 0o777) == 0o555,
            "Published digest or binding mode changed on installation")
    return binary, workspace, {"checkout": checkout, "install": installation, "bind": binding, "binary": expected}


def capture_evidence(capture, historical):
    inputs = capture["parent-original.json"]["inputs"]
    job = capture["original-job.json"]
    require((job["run_id"], job["run_attempt"], job["id"], job["head_sha"], job["name"], job["conclusion"])
            == (47885309431, 1, 146860724286, historical["original_workflow"], "compiler batch 1", "success")
            and inputs["source"] == historical["source_checked_out"], "Original first-attempt job identity changed")
    labels = {s["name"]: s for s in job["steps"]}
    obs = capture["parent-original.json"]["observations"]
    for row, label, number in zip(obs, (EARLY, LATE), (2, 34), strict=True):
        step = labels[label]
        require(step["conclusion"] == "success" and
                (step["number"], step["started_at"], step["completed_at"]) ==
                (number, row["started_at"], row["completed_at"]) and row["label"] == label
                and "Reconstructed" in row["provenance"], "Historical admission fixture lacks job provenance")
    write = labels["Complete the parent compiler assignment"]
    require(write["number"] == 35 and write["conclusion"] == "success" and
            labels[LATE]["completed_at"] <= write["started_at"], "Original checkpoint step differs")
    archive = base64.b64decode(capture["checkpoint.zip"], validate=True)
    require(sha(archive) == capture["capture_sha256"]["checkpoint.zip"], "Original checkpoint zip digest differs")
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        require(zipped.namelist() == ["result.json"], "Unexpected original checkpoint zip manifest")
        result = json.loads(zipped.read("result.json"))
    (key, row), = result.items()
    require(row["fingerprint"] == key and "D5.S3.Analytic.DamascusViolationSetNesting" in row["members"]
            and row["version"] == "actions-cache" and re.fullmatch("[0-9a-f]{64}", row["sha256"]),
            "Unexpected original checkpoint record")
    return inputs, obs, {"job": job["html_url"], "checkpoint_artifact": 16087289596,
                         "checkpoint": row, "sha256": sha(archive)}



def original_gates(capture, scratch, env, inputs, observations, historical):
    steps = workflow(capture["yml"])
    work = scratch / "original"
    work.mkdir()
    bin_dir = work / "bin"
    bin_dir.mkdir()
    fake_gh = bin_dir / "gh"
    fake_gh.write_text(f"#!{sys.executable}\n" + GH)
    fake_curl = bin_dir / "curl"
    fake_curl.write_text(f"#!{sys.executable}\n" + """
import os, sys
from pathlib import Path
args = sys.argv[1:]
url = f'https://raw.githubusercontent.com/{os.environ["GITHUB_REPOSITORY"]}/{os.environ["WORKFLOW_SHA"]}/.github/scripts/compiler-release-coordinator.py'
assert url in args and args[-2] == "--output"
assert Path(args[-1]) == Path(os.environ["RUNNER_TEMP"]) / "compiler-publisher.py"
Path(args[-1]).write_bytes(Path(os.environ["REPLAY_ORIGINAL_SOURCE"]).read_bytes())
""")
    for entry in (fake_gh, fake_curl):
        entry.chmod(0o755)
    original_source = work / "protected.py"
    original_source.write_text(capture["py"])
    # Git blob identity authenticates the exact original program embedded in the controller.
    import hashlib
    data = original_source.read_bytes()
    git_blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    require(git_blob == historical["blobs"][historical["original_workflow"]]
            [".github/scripts/compiler-release-coordinator.py"], "Original coordinator differs")
    python = bin_dir / "python3"
    python.symlink_to(sys.executable)
    original = {}
    completed = capture["parent-completed.json"]
    temporary = (503, {"message": "Service Unavailable"})
    for variant, label, responses, expected in (
        ("early-active", EARLY, [(200, observations[0]["row"])], 0),
        ("late-active", LATE, [(200, observations[1]["row"])], 0),
        ("late-completed", LATE, [(200, completed)], 1),
        ("503-active", EARLY, [temporary, (200, observations[0]["row"])], 0),
        ("503-completed", LATE, [temporary, (200, completed)], 1),
        ("403-permanent", LATE, [(403, {"message": "Forbidden"})], 1),
    ):
        output = work / variant
        output.mkdir()
        (output / "responses.json").write_text(json.dumps(responses))
        result = run(["bash", "-e", "-c", named(steps, label)["run"]], work, env | {
            "PATH": str(bin_dir) + os.pathsep + env["PATH"],
            "RUNNER_TEMP": str(work), "WORKFLOW_SHA": historical["original_workflow"],
            "GH_TOKEN": "fixture-token", "GITHUB_REPOSITORY": inputs["repository"],
            "COMPILER_PARENT_RUN": inputs["run"], "COMPILER_PARENT_ATTEMPT": inputs["attempt"],
            "COMPILER_SOURCE": inputs["source"], "COMPILER_BATCH": inputs["batch"],
            "REPLAY_CASE": str(output), "REPLAY_ORIGINAL_SOURCE": str(original_source),
            "REPLAY_ROUTE": f'repos/{inputs["repository"]}/actions/runs/{inputs["run"]}',
        })
        reads = [json.loads(line) for line in (output / "requests.jsonl").read_text().splitlines()]
        require(result["exit"] == expected and result["stdout"] == "" and len(reads) == len(responses)
                and all("--include" in args for args in reads), f"Original shell replay differed at {label}: {result}")
        if variant in ("late-completed", "503-completed", "403-permanent"):
            diagnostic = "HTTP 403" if variant == "403-permanent" else f'run {inputs["run"]} is not the active protected compiler publisher attempt {inputs["attempt"]}'
            require(diagnostic in result["stderr"], f"Original {variant} failed for a different reason")
        original[variant] = {"step": label, "exit": expected, "reads": reads}
    return original


def assignment_cases(doc, root, env, inputs):
    step = named(doc, "Check the pinned source and assigned work")
    require(step["if"] == "inputs.kind != 'report'", "Report would run compiler assignment")
    outcomes = {}
    for phase, subphase, entries, coherent, expected in (
        ("units", "units", ["unit"], False, "false"),
        ("shards", "shards", [0], False, "false"),
        ("matrix", "units", [{"batch": 1, "phase": "units"}], True, "false"),
        ("matrix", "shards", [{"batch": 1, "phase": "shards"}], True, "true"),
        ("matrix", "shards", [{"batch": 2, "phase": "shards"}], True, None),
    ):
        key = f"{phase}-{subphase}-{expected}"
        target = root / key
        pin = target / "compiler-parent" / ("generation-pin-" + inputs["run"])
        plan = target / "compiler-parent" / ("compiler-resume-plan-" + inputs["attempt"])
        for directory in (pin, plan):
            directory.mkdir(parents=True)
        (pin / "source").write_text(inputs["source"] + "\n")
        (plan / "module-plan.json").write_text(json.dumps({
            "source": inputs["source"], "kind": "compiler", "lanes": [{}],
            "compiler_dag": {"units": {"unit": {}}, "coherent": coherent},
        }))
        output = target / "outputs"
        result = run(["bash", "-e", "-c", step["run"]], target, env | {
            "RUNNER_TEMP": str(target), "GITHUB_OUTPUT": str(output), "COMPILER_PHASE": phase,
            "COMPILER_BATCH_PHASE": subphase, "COMPILER_ASSIGNMENT": json.dumps(entries),
        })
        actual = output.read_text().strip() if output.is_file() else None
        require((result["exit"] == 0, actual) == (expected is not None, f"assemble_only={expected}" if expected else None),
                f"Unexpected {key} assignment result {result}")
        outcomes[key] = result | {"output": actual}
    return outcomes


def cases(root, steps, binary, workspace, env, inputs, observations, completed, withdrawal, strict):
    active = [(200, o["row"]) for o in observations]
    fixture = root / "gh"
    fixture.write_text(f"#!{sys.executable}\n" + GH)
    fixture.chmod(0o755)
    env = env | {"PATH": str(root) + os.pathsep + env["PATH"],
                 "GITHUB_REPOSITORY": inputs["repository"], "RUNNER_TEMP": str(binary.parents[1]),
                 "COMPILER_PARENT_RUN": inputs["run"], "COMPILER_PARENT_ATTEMPT": inputs["attempt"],
                 "COMPILER_SOURCE": inputs["source"], "COMPILER_BATCH": inputs["batch"],
                 "REPLAY_ROUTE": f'repos/{inputs["repository"]}/actions/runs/{inputs["run"]}'}

    def check(name, label, rows, expected, count, overrides=None):
        target = root / name
        target.mkdir()
        (target / "responses.json").write_text(json.dumps(rows))
        params = steps[label]["env"] | {"GH_TOKEN": "fixture-token", "REPLAY_CASE": str(target)}
        report = run(["bash", "-e", "-c", steps[label]["run"]], workspace, env | params | (overrides or {}))
        requests = target / "requests.jsonl"
        reads = [json.loads(line) for line in requests.read_text().splitlines()] if requests.exists() else []
        success = bool(report["exit"] == 0)
        actual = (report["exit"], len(reads))
        if report["stdout"] or success != expected or len(reads) != count:
            require(not strict and name.startswith("503-") and actual == (2, 1) and not report["stdout"],
                    f"{name} {actual} did not meet admission={expected}, reads={count}: {report}")
        return report | {"reads": reads, "expected": [expected, count], "step": label}

    old_digest = sha(binary.read_bytes())
    results = {"early-active": check("early-active", EARLY, [active[0]], not withdrawal, 0 if withdrawal else 1)}
    shutil.rmtree(workspace / "compiler-publisher-workflow")
    # An untrusted selected checkout can contain another similarly named file.
    decoy = workspace / PROFILE
    decoy.parent.mkdir(parents=True)
    decoy.write_text("# selected-source decoy\n")
    require(sha(binary.read_bytes()) == old_digest, "Checkout changed the protected executable")
    results["late-active"] = check("late-active", LATE, [active[1]], not withdrawal, 0 if withdrawal else 1)
    if withdrawal:
        require(all(case["exit"] == 1 and "unknown/duplicate option" in case["stderr"] for case in results.values()),
                f"Withdrawal must exercise the unsupported real command: {results}")
        return results
    temporary = (503, {"message": "Service Unavailable"})
    for label, gate_label, rows, expected, count, overrides in (
        ("late-completed", LATE, [(200, completed)], False, 1, None),
        ("early-completed", EARLY, [(200, completed)], False, 1, None),
        ("late-superseded", LATE, [(200, active[1][1] | {"run_attempt": 2})], False, 1, None),
        ("early-wrong-run", EARLY, [(200, active[0][1] | {"id": 7})], False, 1, None),
        ("early-wrong-fork", EARLY, [(200, active[0][1] | {"head_repository": None})], False, 1, None),
        ("late-invalid-source", LATE, [], False, 0, {"COMPILER_SOURCE": "dev"}),
        ("early-invalid-policy", EARLY, [], False, 0, {"CHRONO_PUBLISHER_POLICY": "{}"}),
        ("late-invalid-json", LATE, [(200, "{broken")], False, 1, None),
        ("late-scheduled", LATE, [(200, active[1][1] | {"event": "schedule"})], True, 1, None),
        ("early-manual", EARLY, [(200, active[0][1] | {"event": "workflow_dispatch",
                 "actor": {"login": "loning"}, "triggering_actor": {"login": "loning"}})], True, 1, None),
        ("late-manual-second-actor", LATE, [(200, active[1][1] | {"event": "workflow_dispatch",
                 "actor": {"login": "loning"}, "triggering_actor": {"login": "other"}})], False, 1, None),
        ("early-source-differs", EARLY, [active[0]], True, 1, {"COMPILER_SOURCE": "f" * 40}),
        ("503-active", EARLY, [temporary, active[0]], True, 2, None),
        ("503-completed", LATE, [temporary, (200, completed)], False, 2, None),
        ("403-permanent", LATE, [(403, {"message": "Forbidden"})], False, 1, None),
    ):
        results[label] = check(label, gate_label, rows, expected, count, overrides)
    require(all(report["exit"] == 2 for name, report in results.items() if report["exit"]), "Unsupported verifier exit code")
    return results


def completion_between_gates(root, steps, binary, workspace, env, inputs, first, completed):
    trial = root / "completion-between-gates"
    trial.mkdir()
    (trial / "responses.json").write_text(json.dumps([(200, first), (200, completed)]))
    requests = trial / "requests.jsonl"
    replay_env = env | {
        "PATH": str(root) + os.pathsep + env["PATH"],
        "GITHUB_REPOSITORY": inputs["repository"], "RUNNER_TEMP": str(binary.parents[1]),
        "COMPILER_PARENT_RUN": inputs["run"], "COMPILER_PARENT_ATTEMPT": inputs["attempt"],
        "COMPILER_SOURCE": inputs["source"], "COMPILER_BATCH": inputs["batch"],
        "REPLAY_ROUTE": f'repos/{inputs["repository"]}/actions/runs/{inputs["run"]}',
        "REPLAY_CASE": str(trial),
    }
    binary_digest = sha(binary.read_bytes())

    def observe(label):
        result = run(["bash", "-e", "-c", steps[label]["run"]], workspace,
                     replay_env | steps[label]["env"] | {"GH_TOKEN": "fixture-token"})
        history = [json.loads(line) for line in requests.read_text().splitlines()] if requests.exists() else []
        require(sha(binary.read_bytes()) == binary_digest, "Protected verifier changed between calls")
        return result, history

    early, first_reads = observe(EARLY)
    require(early["exit"] == 0 and early["stdout"] == "" and len(first_reads) == 1, "Download gate did not admit the active attempt")
    late, both_reads = observe(LATE)
    require(late["exit"] == 2 and late["stdout"] == "" and len(both_reads) == 2 and both_reads[:1] == first_reads
            and f'run {inputs["run"]} is not the active protected publisher attempt {inputs["attempt"]}' in late["stderr"],
            "Checkpoint gate did not refuse the same completed attempt")
    return {
        "observations": ["reconstructed-active", "captured-completed"],
        "early": early | {"step": EARLY, "reads": first_reads},
        "late": late | {"step": LATE, "reads": both_reads[1:]},
        "parent_run": inputs["run"], "parent_attempt": inputs["attempt"], "lean_source": inputs["source"],
        "binary": binary_digest, "checkpoint_writes": 0,
    }


def execute(payload, out, local_assets=None, controller=None, mise=None):
    steps = verify_structure(payload["base_workflow"], payload["workflow"])
    inputs, observations, checkpoint = capture_evidence(payload["capture"], payload["historical"])
    platform_key = {"Darwin": "macos-arm64", "Linux": "linux-arm64"}[platform.system()]
    suffix = {"macos-arm64": "macos-aarch64", "linux-arm64": "linux-aarch64"}[platform_key]
    require(platform.machine() in ("arm64", "aarch64"), "Replay requires a native ARM64 runner")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("MISE_", "GH_", "GITHUB_"))}
    if mise:
        env["PATH"] = str(mise) + os.pathsep + env["PATH"]
    ver = subprocess.check_output(["mise", "--version"], env=env, text=True).split()[0]
    require(ver == MISE, f"Unexpected mise {ver}")
    local = local_assets is not None
    require(local == (payload["mode"] == "rehearsal"), "Published qualification cannot use local release fixtures")
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as directory:
        scratch = Path(directory)
        env.update({"MISE_CONFIG_DIR": str(scratch / "mise-config"), "MISE_CACHE_DIR": str(scratch / "mise-cache"),
                    "MISE_STATE_DIR": str(scratch / "mise-state"), "MISE_YES": "1"})
        server = None
        if local:
            class Handler(SimpleHTTPRequestHandler):
                def log_message(self, *_args):
                    return
            server = ThreadingHTTPServer(("127.0.0.1", 0), partial(Handler, directory=local_assets))
            threading.Thread(target=server.serve_forever, daemon=True).start()
        try:
            original = original_gates(payload["capture"], scratch, env, inputs, observations, payload["historical"])
            report = {}
            for variant, pin in payload["profiles"].items():
                asset = "chrono-ci-" + suffix
                config = tomllib.loads(pin)["tools"][TOOL]["platforms"][platform_key]
                effective = pin
                if server:
                    filename = payload["local_asset_names"][variant]
                    effective = pin.replace(config["url"], f"http://127.0.0.1:{server.server_port}/{filename}")
                root = scratch / variant
                binary, workspace, installation = staged_install(root, steps, effective, config["checksum"][7:], env)
                report[variant] = installation | {"pin_sha256": sha(pin.encode()),
                    "observations": cases(root, steps, binary, workspace, env, inputs, observations,
                                           payload["capture"]["parent-completed.json"], variant == "withdrawn",
                                           not local or payload.get("strict_transport", False))}
                require(sha(binary.read_bytes()) == report[variant]["binary"], "Installed verifier changed")
                if variant != "withdrawn":
                    report[variant]["completion_between_gates"] = completion_between_gates(
                        root, steps, binary, workspace, env, inputs, observations[0]["row"],
                        payload["capture"]["parent-completed.json"])
            assignment = assignment_cases(workflow(payload["workflow"]), scratch, env | {
                "COMPILER_PARENT_RUN": inputs["run"], "COMPILER_PARENT_ATTEMPT": inputs["attempt"],
                "COMPILER_SOURCE": inputs["source"], "COMPILER_BATCH": inputs["batch"],
            }, inputs)
        finally:
            if server:
                server.shutdown()
                server.server_close()
    result = {key: payload[key] for key in ("lane", "mode", "base", "head", "withdrawn", "restored",
              "rollback", "retired", "historical", "release")}
    result.update(controller=controller, platform=platform_key, system=platform.system(), machine=platform.machine(),
                  mise=ver, variants=report, original_gates=original, assignment=assignment, report_publisher_steps=0,
                  checkpoint=checkpoint, raw_historical_active_response=False, replay_sends_writes=False,
                  workflow_sha256=sha(payload["workflow"].encode()),
                  original_workflow_sha256=sha(payload["capture"]["yml"].encode()))
    seal(out, result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--controller")
    parser.add_argument("--local-assets", type=Path)
    parser.add_argument("--mise", type=Path)
    args = parser.parse_args()
    execute(json.loads(args.input.read_bytes()), args.output.resolve(), args.local_assets, args.controller, args.mise)


if __name__ == "__main__":
    main()
