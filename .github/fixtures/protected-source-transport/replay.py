"""Run the protected staged shell steps and generation transport tests at exact Git revisions."""
import argparse
from contextlib import contextmanager
from pathlib import Path
import platform
import re
import shutil
import tempfile
from textwrap import dedent
from urllib.request import urlopen

import yaml

import cases
from common import *

INSTALL = ".github/scripts/install-tools.py"
NODE_TESTS = (".github/actions/lean-cache-shards/test-generation.mjs", ".github/actions/lean-report-cache/test.mjs")
STAGED_STEPS = (
    ("plan", ACTION, "Check the staged compiler index against the saved plan"),
    ("retry", WRITER, "Recheck the assembled compiler release on retry"),
)


def repo_git(root, *args, **kwargs):
    return cmd("git", "-C", root, *args, **kwargs)


@contextmanager
def checkout(repository, root, ref, sparse):
    repo_git(repository, "worktree", "add", "--quiet", "--detach", "--no-checkout", root, ref)
    try:
        repo_git(root, "sparse-checkout", "set", "--no-cone", "--stdin",
                 input=("\n".join(sparse) + "\n").encode())
        repo_git(root, "reset", "--quiet", "--hard", ref)
        require(repo_git(root, "rev-parse", "HEAD").decode().strip() == ref, f"wrong checkout at {root}")
        yield
    finally:
        repo_git(repository, "worktree", "remove", "--force", root)


def jobs(text):
    return yaml.safe_load(text)["jobs"]


def select(steps, field, value):
    step, = [step for step in steps if step.get(field) == value]
    return step


def callers(root):
    writer = jobs((root / WRITER).read_text())
    action = yaml.safe_load((root / ACTION).read_text())
    old_conditions = [("plan", "inputs.kind == 'compiler' && steps.shards.outputs.has_work == 'true'"),
                      ("retry", "github.run_attempt > 1")]
    steps = {}
    sparse = {}
    for (key, _, name), (_, condition) in zip(STAGED_STEPS, old_conditions, strict=True):
        job = "plan" if key == "plan" else "coordinate"
        outer = writer[job]["steps"]
        checkout_step, = [step["with"] for step in outer if step.get("with", {}).get("path") == "release-workflow"]
        require(checkout_step["ref"] == "${{ github.workflow_sha }}" and checkout_step["sparse-checkout-cone-mode"] is False,
                f"{job} no longer uses the protected sparse workflow ref")
        steps[key] = select(action["runs"]["steps"] if key == "plan" else outer, "name", name)
        require(steps[key]["id"] == "staged" and steps[key]["if"] == condition, f"{key} selector changed")
        sparse[key] = checkout_step["sparse-checkout"].splitlines()
    require(action["outputs"]["has_work"]["value"] ==
            "${{ steps.staged.outputs.staged_complete == 'true' && 'false' || steps.shards.outputs.has_work }}",
            "publication-plan has_work expression changed")
    writer_retry = [step["if"] for step in writer["coordinate"]["steps"] if "steps.staged.outputs.staged_complete" in step.get("if", "")]
    require(writer_retry == ["github.run_attempt > 1 && steps.staged.outputs.staged_complete != 'true'"] * 2
            + ["steps.staged.outputs.staged_complete != 'true'"], "writer retry steps changed")
    module_steps = jobs((root / MODULE_WORKFLOW).read_text())["plan"]["steps"]
    module = [step["with"] for step in module_steps if step.get("with", {}).get("path") == "release-workflow"]
    require(len(module) == 1 and module[0]["sparse-checkout"].splitlines() == sparse["plan"], "module plan sparse selection differs")
    return steps, sparse


def run(args, root, env, log, name, timeout=120):
    result = subprocess.run(args, cwd=root, env=env, capture_output=True, text=True, timeout=timeout)
    cases.put(log / (name + ".stdout"), result.stdout)
    cases.put(log / (name + ".stderr"), result.stderr)
    return {"exit": result.returncode, "stdout": result.stdout, "stderr": result.stderr}


def archive_from_pin(root, supplied, env, log, expected):
    pin = read(root / PIN)
    require(pin == expected, "historical checkout found a different tools pin")
    args = ["python3", "-B", INSTALL, "--archive-only"]
    if supplied:
        require(digest(supplied.read_bytes()) == pin["sha256"], f"{supplied} is not this checkout's archive")
        args += ["--archive", str(supplied)]
    result = run(args, root, env, log, "install-aggregate")
    require(result["exit"] == 0, result)
    require((root / "tools/.release-sha256").read_text().strip() == pin["sha256"], "historical installed stamp differs")
    archive = root / "build/tools-releases" / (pin["sha256"] + ".tar.gz")
    require(digest(archive.read_bytes()) == pin["sha256"], "historical cached archive differs")
    return pin["sha256"]


def empty(root):
    require(not any((root / name).exists() for name in (PIN, "tools"))
            and not list((root / "build/tools-releases").glob("*.tar.gz")), f"aggregate present in {root}")


def step_environment(step, root, env):
    resolved = {name: str(value).replace("${{ github.workspace }}", str(root)).replace("${{ github.token }}", "fixture")
                for name, value in step.get("env", {}).items()}
    require(not any("${{" in value for value in resolved.values()), "unexpected workflow expression")
    return env | resolved


def exact_component(root, step, env, profile_sha, platform_key):
    nested = root / "release-workflow"
    pin = (nested / PROFILE).read_bytes()
    require(digest(pin) == profile_sha, "wrong component profile in the workflow checkout")
    version, row = pin_row(pin, platform_key)
    command = ["mise", "-C", nested / Path(PROFILE).parent, "which", "trureturing-compiler-publication", "--tool", TOOL]
    executable = Path(cmd(*command, cwd=root, env=step_environment(step, root, env)).decode().strip())
    require(executable.is_file() and executable.parent.parent.name == version, f"wrong mise executable {executable}")

    # Independently authenticate the installed executable against the exact released archive.
    import tarfile
    import io
    with urlopen(row["url"], timeout=30) as stream:
        body = stream.read(8_000_001)
    require(len(body) <= 8_000_000 and "sha256:" + digest(body) == row["checksum"], "published component archive changed")
    with tarfile.open(fileobj=io.BytesIO(body), mode="r:gz") as archive:
        member, = [member for member in archive.getmembers()
                   if member.name.endswith("/bin/trureturing-compiler-publication") and member.isfile()]
        sha = digest(archive.extractfile(member).read())
    require(digest(executable.read_bytes()) == sha, "mise installed a different publication executable")
    return {"version": version, **row, "profile_sha256": profile_sha, "binary_sha256": sha}


def transport(root):
    source = jobs((root / CURRENT).read_text())["source"]["steps"]
    script = select(source, "name", "Verify the changed generation transport")["run"]
    blocks = re.findall(r"^if .*?^fi\n", script, flags=re.M | re.S)
    require("".join(blocks).strip() == script.strip(), "source transport is no longer a sequence of shell gates")
    return blocks


def source_gate(root, env, cfg, out, key):
    env = env | {"GITHUB_WORKSPACE": str(root.resolve())}
    blocks = transport(root)
    original = cmd("git", "show", cfg["base"] + ":" + CURRENT, cwd=root).decode()
    source = select(jobs(original)["source"]["steps"], "name", "Verify the changed generation transport")["run"]
    original_blocks = re.findall(r"^if .*?^fi\n", source, flags=re.M | re.S)
    rows = [line.strip() for line in blocks[0].splitlines()[1:-1]]
    historical = key == "historical"
    expected = [line.strip() for line in original_blocks[0].splitlines()[1:-1]]
    require(rows == (expected if key in ("historical", "cold-original") else [row for row in expected if TEST not in row])
            and blocks[1:] == original_blocks[1:], "unrelated source tests were changed")
    changes = repo_git(root, "diff", "--no-renames", "--name-only", "-z", cfg["base"],
                       cfg["head"] if key == "candidate" else cfg["cold"]["original"])
    if key in ("cold-original", "candidate"):
        # Exercise the real grep predicates with the actual NUL-delimited checkout diff.
        gate_temp = out / "source"
        gate_temp.mkdir(exist_ok=True)
        for label, selection in (("host-diff", changes), ("pin-only", (PROFILE + "\0").encode())):
            (gate_temp / "changed-paths").write_bytes(selection)
            selectors = [f"{block.splitlines()[0]}\n  printf '%s\\n' {index}\nfi\n"
                         for index, block in enumerate(blocks, 1)]
            gate = run(["bash", "-e", "-o", "pipefail", "-c", "".join(selectors)], root,
                       env | {"RUNNER_TEMP": str(gate_temp)}, out, f"gate-selection-{label}")
            selected = gate["stdout"].splitlines()
            wanted = ["1", "2", "3", "4"] if label == "host-diff" else (["1"] if key == "candidate" else [])
            require(gate["exit"] == 0 and selected == wanted, gate)
    if key == "cold-original":
        probe = run(["python3", "-B", TEST], root, env, out, "original-component-tests")
        require(probe["exit"] == 1 and "No module named 'lean_module_cache'" in probe["stderr"], probe)
        return {"original_component_tests": 1}
    results = {}
    for index, command in enumerate(rows, 1):
        probe = run(["bash", "-e", "-o", "pipefail", "-c", command], root, env, out, f"transport-{index:02d}", 180)
        results[command] = probe["exit"]
        if historical or any(path in command for path in NODE_TESTS):
            require(probe["exit"] == 0, f"{command} failed: {probe['stderr'][-2500:]} {probe['stdout'][-1500:]}")
    return results


def replay(repository, config, out, supplied):
    out.mkdir(parents=True, exist_ok=False)
    config_bytes = config.read_bytes()
    cfg = json.loads(config_bytes)
    system = [platform.system(), platform.machine()]
    runner, = [runner for runner, value in RUNNERS.items() if value[:2] == system]
    platform_key = RUNNERS[runner][2]
    gate_env = {name: value for name, value in os.environ.items()
                if not name.startswith(("MISE_", "GIT_", "STRATALINT_CACHE_"))}
    for name in ("LEAN_MODULE_ACTIONS_CACHE", "TRURETURING_CACHE_INVENTORY_ROOT"):
        gate_env.pop(name, None)
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    sparse_outer = ["/.github/", "/Meta/", "/.config/mise/", "/lean-toolchain", "/lakefile.toml",
                    "/lake-manifest.json", "/src/D5Checks/", "/Reg/lakefile.toml", "/Reg/lean-toolchain", "/Makefile"]
    phases = (("historical", "original", False), ("cold-original", "original", True),
              ("candidate", "candidate", True), ("rollback", "rollback", True),
              ("restored", "candidate", True), ("historical-candidate", "candidate", False))
    matrix, components, gates, observed = {}, {}, {}, {}
    with tempfile.TemporaryDirectory(prefix="staged-host-", dir=out.parent) as temp:
        scratch = Path(temp)
        empty_config = scratch / "empty.toml"
        empty_config.write_text("")
        plugin = scratch / "http-fixture"
        plugin.mkdir()
        shutil.copyfile(HERE / "staged_http.py", plugin / "sitecustomize.py")
        state = scratch / "mise"
        gate_env |= {"MISE_GLOBAL_CONFIG_FILE": str(empty_config), "MISE_SYSTEM_CONFIG_FILE": str(empty_config),
                     "MISE_DATA_DIR": str(state / "data"), "MISE_CACHE_DIR": str(state / "cache"),
                     "MISE_STATE_DIR": str(state / "state"), "MISE_CONFIG_DIR": str(state / "config"),
                     "MISE_NO_HOOKS": "1", "MISE_QUIET": "1", "MISE_YES": "1",
                     "PYTHONDONTWRITEBYTECODE": "1"}
        program_env = gate_env | {"PYTHONPATH": str(plugin), "GH_TOKEN": "fixture", "STRATALINT_CACHE_REPO": REPO,
                                  "TMPDIR": str(scratch)}
        for phase, key, cold in phases:
            root = scratch / phase
            logs = out / phase
            logs.mkdir()
            revision = cfg["cold" if cold else "refs"][key]
            source_revision = cfg["cold" if cold else "refs"]["original"]
            with checkout(repository, root, source_revision, sparse_outer):
                if cold:
                    empty(root)
                else:
                    observed[phase] = archive_from_pin(root, supplied, gate_env, logs, cfg["aggregate"])
                require(not (root / PROFILE).exists(), "producing checkout has the staged workflow pin")
                workflow_files = [f"/{path}" for path in (ACTION, WRITER, MODULE_WORKFLOW)]
                with checkout(repository, scratch / "controller-input", revision, workflow_files):
                    steps, nested_specs = callers(scratch / "controller-input")
                matrix[phase] = {"head": revision, "source_head": source_revision, "cases": {}}
                for name, step in steps.items():
                    nested = root / "release-workflow"
                    with checkout(repository, nested, revision, nested_specs[name]):
                        if cold:
                            empty(root)
                            require(not (nested / PIN).exists(), "nested aggregate pin still exists")
                        env = step_environment(step, root, program_env | {"GITHUB_WORKSPACE": str(root)})
                        if name == "retry":
                            env["STRATALINT_CACHE_WRITES"] = "true"
                        fixture_names = cases.CASES if phase in ("historical", "candidate", "historical-candidate") else ("complete",)
                        for scenario in fixture_names:
                            data, routes, error, github = cases.fixture(scenario)
                            work = scratch / "fixture-inputs"
                            cases.put(work / "module-plan.json", cases.compact(data))
                            cases.put(work / "routes.json", cases.compact(routes))
                            run_env = env | {"RUNNER_TEMP": str(work), "STAGED_HTTP_FIXTURE": str(work / "routes.json")}
                            result = cases.run(step["run"], root, run_env, logs / scenario, name)
                            if phase in ("cold-original", "rollback"):
                                diagnostic = "No module named 'lean_generation_index'" if phase == "cold-original" else "usage: trureturing-compiler-publication"
                                require(result["exit"] == 1 and diagnostic in result["stderr"]
                                        and not result["github"] and not result["reads"], result)
                            else:
                                cases.compare(result, error, github)
                                baseline = matrix["historical"]["cases"].get(scenario, {}).get("plan")
                                if baseline:
                                    require(result["reads"] == baseline["reads"], f"HTTP GET order changed for {scenario}")
                            matrix[phase]["cases"].setdefault(scenario, {})[name] = {
                                "exit": result["exit"], "github": result["github"], "reads": result["reads"]}
                        if key != "original":
                            expected_sha = cfg["rollback_profile_sha256"] if key == "rollback" else cfg["profile_sha256"]
                            components[f"{phase}-{name}"] = exact_component(root, step, env, expected_sha, platform_key)
                if phase in ("historical", "cold-original"):
                    gates[phase] = source_gate(root, gate_env, cfg, logs, phase)
            if phase in ("candidate", "historical-candidate"):
                gate_root = scratch / "source-gate"
                with checkout(repository, gate_root, revision, sparse_outer):
                    if cold:
                        empty(gate_root)
                    else:
                        observed[phase] = archive_from_pin(gate_root, supplied, gate_env, logs, cfg["aggregate"])
                    gates[phase] = source_gate(gate_root, gate_env, cfg, logs, phase)
            print(f"{phase} {revision} passed its comparison", flush=True)
    ci_run = {field: os.environ.get(variable) for field, variable in (
        ("id", "GITHUB_RUN_ID"), ("attempt", "GITHUB_RUN_ATTEMPT"), ("controller", "GITHUB_SHA"))}
    save(out / "results.json", {"candidate": cfg["head"], "base": cfg["base"], "platform": system, "ci_run": ci_run,
                                 "config_sha256": digest(config_bytes), "aggregate": observed,
                                 "components": components, "gates": gates, "matrix": matrix})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--repository", type=Path, default=STORE)
    parser.add_argument("--historical-archive", type=Path)
    args = parser.parse_args()
    replay(args.repository.resolve(), args.config.resolve(), args.output.resolve(),
           args.historical_archive.resolve() if args.historical_archive else None)
