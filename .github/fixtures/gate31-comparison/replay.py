"""Exercise the real host Make entry on one fixed Git checkout per matrix job."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib

FIXTURE = Path(__file__).resolve().parent
INPUTS = json.loads((FIXTURE / "inputs.json").read_text())
BASE = INPUTS["host_base"]
PIN = Path("Meta/local-gate/mise.toml")
REGISTRY = Path("Meta/ci-units.json")
DOC = "README.md"
UNIT = ".github/workflows/lean-analysis-fixtures.yml"
SCRIBE = "Blueprint/D5/S0/Conventions/UnitIntervalReflection.scribe.cs"
TARGET = "D5.S0.Conventions.UnitIntervalReflection"
SCOPE_DRIVER = "tools/scripts/workflow/ci_pr_lean.py"
JUDGE_DLL = "tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll"
SCRIBE_DLL = "tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll"
BAD_BASE = "refs/gate31-test/missing-base"
STAGES = ("original", "candidate", "rollback")
EDITS = {
    DOC: b"\n<!-- gate31 comparison -->\n",
    UNIT: b"\n# gate31 comparison\n",
    SCRIBE: b"\n// gate31 comparison\n",
}
CASES = {
    "doc": (DOC, BASE, "pull-request"),
    "rejected-purpose": (DOC, BASE, "gate31-invalid-purpose"),
    "rejected-base": (DOC, BAD_BASE, "pull-request"),
    "filemap": (UNIT, BASE, "pull-request"),
    "lean": (SCRIBE, BASE, "pull-request"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args], env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"})


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def stage_fixture(path):
    source = git("show", f"{BASE}:{path}")
    Path(path).write_bytes(source + EDITS[path])
    git("add", "--", path)


def status():
    return git("status", "--porcelain=v1", "-z", "--untracked-files=all")


def snapshot(path):
    require(git("rev-parse", "HEAD").decode().strip() == BASE, "checkout HEAD changed")
    require(status() == f"M  {path}\0".encode(), f"unexpected Git inputs: {status()!r}")
    require(git("diff", "--name-only", "-z", BASE, "--") == path.encode() + b"\0",
            f"unexpected readable paths for {path}")
    return {
        "head": BASE,
        "tree": git("write-tree").decode().strip(),
        "diff_sha256": sha(git("diff", "--binary", "--no-ext-diff", "--no-textconv", BASE, "--")),
        "path": path,
        "path_sha256": sha(Path(path).read_bytes()),
    }


def verify_inputs():
    require(git("rev-parse", "HEAD", "HEAD^{tree}").decode().split() ==
            [BASE, INPUTS["host_base_tree"]], "wrong host checkout")
    for name, record in INPUTS["candidate_files"].items():
        require(sha((FIXTURE / "candidate" / name).read_bytes()) == record["sha256"],
                f"candidate export differs: {name}")
    pin_text = (FIXTURE / "candidate/mise.toml").read_text()
    spec = tomllib.loads(pin_text)["tools"]["http:trureturing-ci-check"]
    require(f"# Source {INPUTS['ci_check_source']}" in pin_text
            and f"ci-check-v{spec['version']}" == INPUTS["ci_check_tag"],
            "candidate release source or tag differs")


def install_comparison_pin():
    # The real Make recipe resolves this exact path. Git and the judge inventory
    # exclude the runtime config so the gate sees the same candidate tree.
    require(not PIN.parent.exists(), f"unexpected pre-existing {PIN.parent}")
    exclude = Path(os.fsdecode(git("rev-parse", "--git-path", "info/exclude").strip()))
    with exclude.open("ab") as stream:
        stream.write(b"\n/Meta/local-gate/\n")
    PIN.parent.mkdir()
    shutil.copyfile(FIXTURE / "candidate/mise.toml", PIN)
    git("check-ignore", "-q", "--", str(PIN))


def prepare_lean(area):
    require(not status(), "Lean preparation requires a clean host checkout")
    # The real host C# planner determines the compiler-cache restore scope.
    # Each gate invocation still produces and consumes its own plan.
    stage_fixture(SCRIBE)
    try:
        inputs = snapshot(SCRIBE)
        manifest = area / "lean.paths"
        manifest.write_bytes(SCRIBE.encode() + b"\0")
        plan_path = area / "lean-plan.json"
        subprocess.run(["python3", SCOPE_DRIVER, str(manifest), "--base", BASE,
                        "--write-plan", str(plan_path)], check=True)
        plan = json.loads(plan_path.read_text())
        projection = {
            row["source_path"].removesuffix(".lean").replace("/", ".")
            for fixture in Path("Golden/Projection").glob("*.json")
            for row in json.loads(fixture.read_bytes())["declarations"]
        }
        require(len(projection) == 18, "fixed projection scope has changed")
        require(plan["targets"] == sorted(projection | {TARGET})
                and plan["definitions"] == {SCRIBE: [TARGET]} and plan["paths"] == [SCRIBE]
                and not plan["programs"], f"unexpected Scribe scope: {plan}")
        result = subprocess.run(["python3", SCOPE_DRIVER, str(manifest), "--read-plan",
                                 str(plan_path), "--cache-targets"], capture_output=True)
        (area / "lean-cache-scope.log").write_bytes(result.stderr)
        if result.returncode == 0:
            (area / "lean-cache-targets").write_bytes(result.stdout)
        else:
            print(f"compiler cache scope unavailable, exit {result.returncode}", flush=True)
        require(snapshot(SCRIBE) == inputs, "Scribe cache selection changed the fixture")
        write_json(area / "lean-prepare-inputs.json", inputs)
    finally:
        git("restore", "--source=HEAD", "--staged", "--worktree", "--", SCRIBE)


def rows(lines, prefix):
    return [json.loads(line.removeprefix(prefix)) for line in lines if line.startswith(prefix)]


def capture(argv, log):
    with log.open("wb") as stream:
        result = subprocess.run(argv, stdout=stream, stderr=subprocess.STDOUT)
    return result.returncode, log.read_text(errors="replace").splitlines()


def check_row(name, status="success"):
    code = 0 if status == "success" else None
    return {"check": name, "status": status, "raw_exit": code, "exit": code}


def validate_case(case, stage, observed, inputs, registry, revision, judge_hit, lean_plan):
    lines = observed["lines"]
    local = observed["ci_local"]
    checks = observed["ci_check"]
    commands = observed["ci_command"]
    if case.startswith("rejected-"):
        require(observed["make_exit"] == 2 and not (local or checks or commands),
                "expected make rejection before gate checks")
        if case == "rejected-purpose":
            diagnostic = "invalid validation purpose" if stage == "candidate" else "invalid choice"
            require(any(diagnostic in line and "gate31-invalid-purpose" in line for line in lines),
                    "missing purpose rejection diagnostic")
        else:
            require(any("CI_CHECK_ERROR" in line and "Needed a single revision" in line for line in lines),
                    "missing Git base rejection diagnostic")
        return

    require(observed["make_exit"] == 0, f"make exited {observed['make_exit']}")
    selected = case != "doc"
    delta = selected
    wanted = {
        "hits": {"current": selected, "filemap": selected, "omega-consumer": False},
        "report": selected, "delta": delta, "source-delta": delta, "full-report": False,
        "base": BASE, "candidate": inputs["tree"], "contract_revision": revision,
        "purpose": "pull-request",
    }
    require(local == [wanted], f"unexpected CI_LOCAL: {local!r}")
    if not selected:
        require(checks == [check_row("filemap", "not-applicable"),
                           check_row("omega-consumer", "not-applicable"), check_row("local-gate")]
                and not commands, "unexpected checks or commands for the doc")
        return

    unit = registry["units"]["filemap"]
    require(unit["command"] == "make filemap-conform" and not unit["project"],
            "unexpected registered unit")
    projects = sorted({
        project.as_posix()
        for pattern in unit["cache-dependency-path"].splitlines()
        for lock in Path(".").glob(pattern)
        for project in lock.parent.glob("*.csproj")
    })
    require(projects, "no registered FileMap restore projects")
    current_commands = (["cache-base-tools"] if delta else [])
    if not judge_hit:
        current_commands += ["restore:judge", "build-judge"]
    current_commands += ["source", "lean-plan"]
    if case == "lean":
        current_commands.append("prepare:lean-toolchain")
    current_commands.append("pr-lean")
    unit_commands = ["restore:" + project for project in projects] + ["filemap"]
    require(checks == [check_row(name) for name in current_commands + ["current"] + unit_commands]
            + [check_row("omega-consumer", "not-applicable"), check_row("local-gate")],
            f"unexpected ordered CI_CHECK outputs: {checks!r}")
    require([row["check"] for row in commands] == current_commands + unit_commands,
            "unexpected ordered CI_COMMAND outputs")
    invoked = {row["check"]: row["argv"] for row in commands}
    require(invoked["filemap"] == ["bash", "-e", "-o", "pipefail", "-c", unit["command"]],
            "registered FileMap command was not executed")
    expected_source = ["dotnet", JUDGE_DLL, "check-source", "--current"]
    if delta:
        expected_source += ["--protected-base", BASE]
    require(invoked["source"] == expected_source, "unexpected source judge command")
    if not judge_hit:
        recipe = registry["current"]["judge_build_args"]
        require(invoked["restore:judge"] == ["dotnet", "restore", recipe[0], "--locked-mode"]
                and invoked["build-judge"] == ["dotnet", "build", *recipe, "--no-restore"],
                "unexpected judge preparation")
    for project in projects:
        require(invoked["restore:" + project] == ["dotnet", "restore", project, "--locked-mode"],
                f"unexpected FileMap restore command for {project}")

    planner = invoked["lean-plan"]
    if stage == "candidate":
        require(len(planner) == 4 and Path(planner[0]).name == "trureturing-ci-check"
                and planner[1] == "write-lean-plan", "unexpected candidate planning command")
        changed, plan = planner[2:]
    else:
        require(len(planner) == 7 and Path(planner[0]).name.startswith("python3")
                and planner[1] == SCOPE_DRIVER and planner[3:6] == ["--base", BASE, "--write-plan"],
                "unexpected original planning command")
        changed, plan = planner[2], planner[6]
    require(Path(changed).name == "changed"
            and Path(plan) == Path(changed).with_name("current-lean-plan.json"),
            "unexpected gate scratch paths")
    pr_lean = invoked["pr-lean"]
    expected_args = [SCOPE_DRIVER, changed]
    if not delta:
        expected_args += ["--base", BASE]
    expected_args += ["--read-plan", plan]
    if delta:
        expected_args += ["--protected-base", BASE]
    require(Path(pr_lean[0]).name.startswith("python3") and pr_lean[1:] == expected_args,
            "unexpected scoped check command")
    expected_targets = len(lean_plan["targets"]) if case == "lean" else 0
    require([line for line in lines if line.startswith("CI_PR_LEAN ")] ==
            [f"CI_PR_LEAN report_targets={expected_targets} program_targets=0"],
            "unexpected report size from gate execution")
    inspector = rows(lines, "LEAN_INSPECTOR_STAGE ")
    require([(row["phase"], row["batch"], row["status"]) for row in inspector] ==
            ([("prepare", 0, "passed"), ("report", 0, "passed")] if case == "lean" else []),
            "unexpected Lean Inspector execution")
    if case == "lean":
        targets = re.findall(r'tools/lean-inspector/build_inputs\.py prepare --targets "([^"]+)"',
                             "\n".join(lines))
        require(targets == [" ".join(lean_plan["targets"])],
                f"scoped Lean preparation received unexpected targets: {targets!r}")


def exercise(case, area, registry, revision, judge_hit):
    path, base, purpose = CASES[case]
    area.mkdir()
    stages = []
    require(not status(), f"unclean host before {case}")
    stage_fixture(path)
    try:
        inputs = snapshot(path)
        write_json(area / "inputs.json", inputs)
        lean_plan = None
        if case == "lean":
            require(json.loads((area.parent / "lean-prepare-inputs.json").read_text()) == inputs,
                    "cache restore used a different Git fixture")
            lean_plan = json.loads((area.parent / "lean-plan.json").read_text())
        for stage in STAGES:
            observed = {"stage": stage}
            log = area / (stage + ".log")
            try:
                require(snapshot(path) == inputs, f"inputs changed before {stage}")
                require(sha(PIN.read_bytes()) == INPUTS["candidate_files"]["mise.toml"]["sha256"],
                        "runtime pin changed")
                makefile = FIXTURE / "candidate/Makefile" if stage == "candidate" else Path("Makefile")
                deadline = "12m" if case == "lean" else "6m" if case == "filemap" else "75s"
                argv = ["timeout", "--kill-after=10s", deadline, "make"]
                if case == "lean":
                    argv.append("--trace")
                if stage == "candidate":
                    argv += ["-f", str(makefile)]
                argv += ["gate", f"BASE={base}", f"PURPOSE={purpose}"]
                code, lines = capture(argv, log)
                observed.update(make_exit=code, argv=argv, makefile_sha256=sha(makefile.read_bytes()))
                for key, prefix in (("ci_local", "CI_LOCAL "), ("ci_check", "CI_CHECK "),
                                    ("ci_command", "CI_COMMAND ")):
                    observed[key] = rows(lines, prefix)
                require(snapshot(path) == inputs, f"inputs changed after {stage}")
                validate_case(case, stage, {**observed, "lines": lines},
                              inputs, registry, revision, judge_hit, lean_plan)
                observed["status"] = "validated"
            except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
                observed.update(status="unvalidated", detail=str(error))
                if log.is_file():
                    print("\n".join(log.read_text(errors="replace").splitlines()[-18:]), flush=True)
            write_json(area / (stage + ".json"), observed)
            print(f"{case} {stage} {observed['status']} {observed.get('detail', '')}", flush=True)
            stages.append(observed)
    finally:
        git("restore", "--source=HEAD", "--staged", "--worktree", "--", path)
    comparison = all(stage["status"] == "validated" for stage in stages)
    if comparison:
        comparison = all(
            (stage["make_exit"], stage["ci_local"], stage["ci_check"]) ==
            (stages[0]["make_exit"], stages[0]["ci_local"], stages[0]["ci_check"])
            for stage in stages[1:]
        )
    return {"status": "validated" if comparison else "unvalidated",
            "stages": {stage["stage"]: stage["status"] for stage in stages}}


def check_candidate_metadata(area):
    require(not status(), "candidate metadata check requires a clean host checkout")
    directory = area / "candidate-metadata"
    directory.mkdir()
    paths = [item["path"] for item in INPUTS["candidate_files"].values()]
    try:
        for name, item in INPUTS["candidate_files"].items():
            shutil.copyfile(FIXTURE / "candidate" / name, item["path"])
        git("add", "-f", "--", *paths)
        tree = git("write-tree").decode().strip()
        require(tree == INPUTS["host_candidate_tree"], "candidate exports reconstruct a different tree")
        scope = directory / "scope.json"
        write_json(scope, {"paths": [str(PIN)], "actors": False})
        code, lines = capture(["timeout", "--kill-after=10s", "4m", "make", "filemap-conform",
                               f"FILEMAP_SCOPE={scope}"], directory / "filemap.log")
        require(code == 0 and rows(lines, "FILEMAP_SCOPE ") ==
                [{"scope": "delta", "paths": 1, "actors": False, "inventory": False}],
                f"candidate FILEMAP conformance exited {code} or did not inspect the pin")
        return {"status": "validated", "tree": tree}
    finally:
        git("restore", "--source=HEAD", "--staged", "--worktree", "--", *paths)
        PIN.parent.mkdir(exist_ok=True)
        shutil.copyfile(FIXTURE / "candidate/mise.toml", PIN)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("quick", "lean", "prepare-lean"))
    args = parser.parse_args()
    area = Path(os.environ["RUNNER_TEMP"]) / "gate31-comparison"
    area.mkdir(exist_ok=True)
    # Keep hosted transport outputs out of the public local Make invocation.
    os.environ.pop("GITHUB_OUTPUT", None)
    require(os.environ.get("SCRIBE_DOTNET") or os.environ.get("DOTNET_ROOT"), "missing .NET runtime")
    verify_inputs()
    if args.mode == "prepare-lean":
        prepare_lean(area)
        return 0

    install_comparison_pin()
    judge_hit = os.environ.get("JUDGE_HIT") == "true"
    if judge_hit:
        require(Path(JUDGE_DLL).is_file() and Path(SCRIBE_DLL).is_file(),
                "exact judge cache hit lacks judge or C# Scribe")
    registry_bytes = REGISTRY.read_bytes()
    registry = json.loads(registry_bytes)
    selected = ("doc", "rejected-purpose", "rejected-base", "filemap") if args.mode == "quick" else ("lean",)
    report = {"host_base": BASE, "host_candidate": INPUTS["host_candidate"],
              "ci_check_source": INPUTS["ci_check_source"], "ci_check_tag": INPUTS["ci_check_tag"],
              "judge_cache_hit": judge_hit, "cases": {}}
    for case in selected:
        try:
            report["cases"][case] = exercise(case, area / case, registry, sha(registry_bytes), judge_hit)
        except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
            report["cases"][case] = {"status": "unvalidated", "detail": str(error)}
        write_json(area / "summary.json", report)
    if args.mode == "quick":
        try:
            report["candidate_metadata"] = check_candidate_metadata(area)
        except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
            report["candidate_metadata"] = {"status": "unvalidated", "detail": str(error)}
        write_json(area / "summary.json", report)
    print(json.dumps(report, indent=2), flush=True)
    return int(any(case["status"] != "validated" for case in report["cases"].values()) or
               report.get("candidate_metadata", {}).get("status") == "unvalidated")


if __name__ == "__main__":
    sys.exit(main())
