"""Project cache-key compatibility on sparse source and workflow checkouts."""
import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
import urllib.request

import yaml

WORKFLOW = ".github/workflows/ci-lean-release-compile.yml"
PROFILE = "Meta/analysis-cache-keys/mise.toml"
LAYER = ".github/actions/lean-compile-layer/action.yml"
SPARSE = ".github/actions/lean-cache-release-seed/prepare-compiler.sh"
INSTALLER = ".github/scripts/install-tools.py"
AGGREGATE = "Meta/tools-release.json"
MANIFEST = "Meta/ci-cache-paths.json"
FILEMAP = "Meta/FILEMAP.toml"
LAKE = "lake-manifest.json"
TOOLCHAIN = "lean-toolchain"
LEGACY = "tools/scripts/worktree/lean_actions.py"
ALTERNATE = "Meta/compile-layer-cache-keys/mise.toml"
REG = tuple(f".config/mise/conf.d/{name}.toml" for name in ("reg-interface", "reg-workspace"))
FILES = (WORKFLOW, PROFILE, LAYER, SPARSE, INSTALLER, AGGREGATE, MANIFEST, FILEMAP, LAKE, TOOLCHAIN)
FIELDS = {"project_key", "project_archive_path", "project_restore_prefix"}
TOOLS = ("chrono-cache", "trureturing-dependency-cache")
EVENTS = {
    "dispatch": {"GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_RUN_ID": "47290467699", "GITHUB_RUN_ATTEMPT": "1"},
    "rerun": {"GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_RUN_ID": "47290467699", "GITHUB_RUN_ATTEMPT": "2"},
    "push": {"GITHUB_EVENT_NAME": "push", "GITHUB_RUN_ID": "47292929529", "GITHUB_RUN_ATTEMPT": "1"},
    "pr": {"GITHUB_EVENT_NAME": "pull_request", "GITHUB_RUN_ID": "47292257116", "GITHUB_RUN_ATTEMPT": "1"},
    "release": {"GITHUB_EVENT_NAME": "release", "GITHUB_RUN_ID": "47290467699", "GITHUB_RUN_ATTEMPT": "1"},
}
OLD = 'python3 tools/scripts/worktree/lean_actions.py keys --repository "$GITHUB_WORKSPACE"'
ASSET_BASE = "https://github.com/the-omega-institute/trureturing-tools/releases/download"
VALID = ("registered", "ordered", "schema-float", "schema-bool")
INVALID = (
    "bad-project", "bad-dependency", "duplicate-path", "bad-json", "missing-toolchain",
    "duplicate-project", "missing-registration", "missing-filemap", "duplicate-filemap",
    "unknown-layer", "empty-project", "traversal", "duplicate-mathlib", "bad-mathlib",
    "missing-run", "invalid-attempt",
)


def command(*args, **options):
    return subprocess.check_output(args, **options)


def git(repo, *args):
    return command("git", "-C", repo, *args)


def show(repo, rev, path):
    return git(repo, "show", f"{rev}:{path}")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def save(path, value):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temp.replace(path)


def steps(data):
    jobs = yaml.safe_load(data)["jobs"]
    return {s["id"]: s for s in jobs["common"]["steps"] if "id" in s}


def context_env(base, name):
    return base | EVENTS.get(name, EVENTS["dispatch"])


def make_checkout(repo, dest, rev, files):
    dest.mkdir(parents=True)
    git(dest, "init", "-q")
    objects = git(repo, "rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip()
    (dest / ".git/objects/info/alternates").write_text(objects + "\n")
    git(dest, "update-ref", "--no-deref", "HEAD", rev)
    present = set(git(repo, "ls-tree", "-r", "--name-only", rev, "--", *files).decode().splitlines())
    for path in sorted(present):
        target = dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(show(repo, rev, path))
    assert git(dest, "rev-parse", "HEAD").decode().strip() == rev


def archive(repo, rev, assets):
    pin = json.loads(show(repo, rev, AGGREGATE))
    name = pin["sha256"] + ".tar.gz"
    url = f"{ASSET_BASE}/{pin['version']}/trureturing-tools.tar.gz"
    return asset(assets, name, pin["sha256"], url)


def asset(assets, name, expected, url):
    path = assets / name
    if not path.exists():
        with urllib.request.urlopen(url, timeout=60) as source, path.with_suffix(".part").open("wb") as out:
            shutil.copyfileobj(source, out)
        assert sha(path.with_suffix(".part").read_bytes()) == expected, name
        path.with_suffix(".part").replace(path)
    assert sha(path.read_bytes()) == expected, name
    return path


def archive_only(repo, root, rev, assets, env):
    path = archive(repo, rev, assets)
    log = command(sys.executable, root / INSTALLER, "--archive-only", "--archive", path, env=env)
    assert (root / "tools/.release-sha256").read_text().strip() == path.name.removesuffix(".tar.gz")
    assert (root / LEGACY).is_file()
    return log.decode().strip()


def host_platform():
    system = platform.system().lower()
    machine = platform.machine().lower()
    assert (system, machine) in {("darwin", "arm64"), ("linux", "aarch64")}, (system, machine)
    return system, "arm64"


def release_tools(content, assets):
    system, _ = host_platform()
    configs = tomllib.loads(content.decode())["tools"]
    paths = {}
    for component in TOOLS:
        conf = configs["http:" + component]
        target = conf["platforms"]["macos-arm64" if system == "darwin" else "linux-arm64"]
        url = target["url"].split("?", 1)[0]
        name = url.rsplit("/", 1)[1]
        if "?" in target["url"]:
            url += f"?chrono_refresh={time.time_ns()}"
        path = asset(assets, name, target["checksum"].removeprefix("sha256:"), url)
        path.chmod(0o755)
        paths[component] = (path, conf["version"])
    return paths


def read_actions(file):
    values = {}
    lines = iter(file.read_text().splitlines())
    for line in lines:
        header = re.fullmatch(r"([a-z_]+)(?:=(.*)|<<(.+))", line)
        assert header, line
        key, value, delim = header.groups()
        if delim is not None:
            rows = []
            for row in lines:
                if row == delim:
                    break
                rows.append(row)
            else:
                raise AssertionError(f"open Actions output {key}")
            value = "\n".join(rows)
        assert key not in values, key
        values[key] = value
    return values


def execute(out, label, script, root, env, expected, fields=FIELDS):
    result = out / (label + ".actions")
    result.write_text("existing=1\n")
    (out / (label + ".sh")).write_text(script + "\n")
    process = subprocess.run(
        ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script],
        cwd=root, env=env | {"GITHUB_OUTPUT": str(result)}, capture_output=True, timeout=90,
    )
    for name in ("stdout", "stderr"):
        (out / (label + "." + name)).write_bytes(getattr(process, name))
    assert process.returncode == expected, (label, process.returncode, process.stderr[-2500:])
    outputs = read_actions(result)
    assert outputs.pop("existing") == "1"
    if expected:
        assert not outputs, (label, outputs)
    return {
        "exit": process.returncode,
        "values": {key: outputs[key] for key in fields} if not expected else {},
        "output_names": sorted(outputs), "script_sha256": sha((script + "\n").encode()),
    }


@contextlib.contextmanager
def mutate(root, name):
    changes = {}
    registration = json.loads((root / MANIFEST).read_bytes())
    if name == "ordered":
        registration["layers"] = {"project": [".lake/build/reg", ".lake/build/bin"],
                                  "dependency": [".lake/packages/z", ".lake/packages/a"]}
    elif name == "schema-float":
        registration["schema_version"] = 1.0
    elif name == "schema-bool":
        registration["schema_version"] = True
    elif name == "bad-project":
        registration["layers"]["project"] = [".lake/packages"]
    elif name == "bad-dependency":
        registration["layers"]["dependency"] = [".lake/build"]
    elif name == "duplicate-path":
        registration["layers"]["project"] = [".lake/build"] * 2
    elif name == "unknown-layer":
        registration["layers"]["other"] = [".lake/build"]
    elif name == "empty-project":
        registration["layers"]["project"] = []
    elif name == "traversal":
        registration["layers"]["project"] = [".lake/build/../packages"]
    if name in {"ordered", "schema-float", "schema-bool", "bad-project", "bad-dependency",
                "duplicate-path", "unknown-layer", "empty-project", "traversal"}:
        changes[MANIFEST] = json.dumps(registration).encode()
    if name == "bad-json":
        changes[MANIFEST] = b"{"
    if name == "duplicate-project":
        changes[MANIFEST] = b'{"schema_version":1,"layers":{"dependency":[".lake/packages"],"project":[".lake/build"],"project":[".lake/build"]}}'
    if name == "missing-toolchain":
        changes[TOOLCHAIN] = None
    if name == "missing-filemap":
        changes[FILEMAP] = None
    if name == "missing-registration":
        changes[MANIFEST] = None
    if name == "duplicate-filemap":
        changes[FILEMAP] = (root / FILEMAP).read_bytes() + b'\n[[files]]\npattern = "Meta/ci-cache-paths.json"\n'
    if name in {"duplicate-mathlib", "bad-mathlib"}:
        manifest = json.loads((root / LAKE).read_bytes())
        mathlib, = (p for p in manifest["packages"] if p["name"] == "mathlib")
        if name == "duplicate-mathlib":
            manifest["packages"].append(mathlib)
        else:
            mathlib["rev"] = "f" * 39
        changes[LAKE] = json.dumps(manifest).encode()
    original = {file: (root / file).read_bytes() for file in changes}
    try:
        for file, value in changes.items():
            if value is None:
                (root / file).unlink()
            else:
                (root / file).write_bytes(value)
        yield
    finally:
        for file, value in original.items():
            (root / file).write_bytes(value)


def inputs_env(root, destination):
    env = {key: value for key, value in os.environ.items() if not key.startswith(("GITHUB_", "STRATALINT_", "MISE_"))}
    env.pop("GH_TOKEN", None)
    env.pop("GITHUB_TOKEN", None)
    env.update(PYTHONDONTWRITEBYTECODE="1", GITHUB_WORKSPACE=str(root), GITHUB_REPOSITORY="the-omega-institute/trureturing",
               GITHUB_REF="refs/heads/dev", GITHUB_REF_PROTECTED="true", PATH=str(Path(sys.executable).parent) + os.pathsep + env["PATH"],
               MISE_CEILING_PATHS=str(root), MISE_TRUSTED_CONFIG_PATHS=str(root),
               MISE_DATA_DIR=str(destination / "mise-data"), MISE_CACHE_DIR=str(destination / "mise-cache"),
               MISE_STATE_DIR=str(destination / "mise-state"), MISE_CONFIG_DIR=str(destination / "mise-config"),
               MISE_GLOBAL_CONFIG_FILE=str(destination / "mise-config/config.toml"))
    return env


def tested_env(env, label):
    overrides = {"missing-run": {"GITHUB_RUN_ID": ""}, "invalid-attempt": {"GITHUB_RUN_ATTEMPT": "1.0"}}
    return context_env(env, label) | overrides.get(label, {})


def verify_values(root, env, values):
    system, arch = host_platform()
    revision, = [r["rev"] for r in json.loads((root / LAKE).read_bytes())["packages"] if r["name"] == "mathlib"]
    prefix = f"lean-project-push-{revision}-{system}-{arch}-"
    paths = json.loads((root / MANIFEST).read_bytes())["layers"]["project"]
    assert values == dict(project_key=prefix + env["GITHUB_RUN_ID"] + "-" + env["GITHUB_RUN_ATTEMPT"],
                          project_archive_path="\n".join(sorted(paths)), project_restore_prefix=prefix)


def preflight(repo, revision, assets, out):
    with tempfile.TemporaryDirectory(dir=out, prefix="inputs-") as scratch:
        root = Path(scratch) / "source checkout"
        make_checkout(repo, root, revision, FILES)
        env = inputs_env(root, Path(scratch))
        source_step = steps((root / WORKFLOW).read_bytes())["keys"]
        assert source_step["run"].strip() == OLD
        reader = release_tools((root / PROFILE).read_bytes(), assets)
        binary = Path(scratch) / "bin"
        binary.mkdir()
        for tool, (file, _) in reader.items():
            (binary / tool).symlink_to(file)
        env["PATH"] = str(binary) + os.pathsep + env["PATH"]
        installed = archive_only(repo, root, revision, assets, env)
        direct = 'trureturing-dependency-cache keys --repository "$GITHUB_WORKSPACE" --with-project'
        rows = {}
        for case in (*VALID, *INVALID, *EVENTS):
            with mutate(root, case):
                case_env = tested_env(env, case)
                expected = 2 if case in INVALID else 0
                old = execute(out, "historical-" + case, source_step["run"].strip(), root, case_env, expected)
                new = execute(out, "published-" + case, direct, Path(scratch), case_env, expected)
                assert old["values"] == new["values"], case
                if not expected:
                    verify_values(root, case_env, new["values"])
                rows[case] = dict(historical=old, published=new)
        receipt = dict(source=revision, platform=host_platform(), historical_install=installed,
                       events=EVENTS, rows=rows,
                       binaries={tool: sha(file.read_bytes()) for tool, (file, _) in reader.items()})
        save(out / "results.json", receipt)
        return receipt


def aggregate_state(root):
    pin = root / AGGREGATE
    stamp = root / "tools/.release-sha256"
    return {
        "pin": json.loads(pin.read_bytes())["sha256"] if pin.is_file() else None,
        "stamp": stamp.read_text().strip() if stamp.is_file() else None,
        "archives": sorted(sha(path.read_bytes()) for path in (root / "build/tools-releases").glob("*.tar.gz")),
        "legacy_present": (root / LEGACY).is_file(),
    }


def native_inputs(step, values):
    assert step["uses"] == "actions/cache/restore@v5"
    result = {}
    for key, value in step["with"].items():
        if key == "lookup-only":
            assert value is True
            result[key] = value
        else:
            field = re.fullmatch(r"\$\{\{ steps\.keys\.outputs\.(\w+) \}\}", value)
            assert field and field[1] in FIELDS, (key, value)
            result[key] = values[field[1]]
    return result


def replay_routes(out, old, new, root, env, rows):
    assert old["keys"]["if"] == new["keys"]["if"]
    for step in ("support", "sparse", "indexed", "native", "previous", "route"):
        assert old[step] == new[step]
    assert old["indexed"]["if"] == "inputs.indexed && steps.keys.outputs.project_key != ''"
    assert old["indexed"]["with"] == {"operation": "lookup"}
    assert old["native"]["if"] == "steps.keys.outputs.project_key != '' && steps.indexed.outputs.complete != 'true'"
    assert "steps.native.outputs.cache-matched-key == ''" in old["previous"]["if"]
    legacy_key = rows["base-present-registered"]["values"]["project_key"]
    scenarios = {
        "native-match": (legacy_key, "false", "false", "auto", "legacy"),
        "indexed-complete": ("", "true", "false", "auto", "auto"),
        "previous-release": ("", "false", "true", "auto", "release"),
        "no-seed": ("", "false", "false", "auto", "parallel"),
        "parallel": ("", "false", "false", "parallel", "parallel"),
        "required-release-absent": ("", "false", "false", "release", None),
    }
    results = {}
    for case, (native, indexed, previous, strategy, expected) in scenarios.items():
        variables = dict(NATIVE=native, INDEXED=indexed, PREVIOUS=previous, STRATEGY=strategy)
        row = execute(out, "route-" + case, new["route"]["run"], root, env | variables,
                      0 if expected else 1, {"seed"})
        assert row["values"] == ({"seed": expected} if expected else {})
        results[case] = row
    return results


def use_live_context():
    return {key: os.environ[key] for key in
            ("GITHUB_EVENT_NAME", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA") if key in os.environ}


def suite(repo, cfg, assets, out):
    with tempfile.TemporaryDirectory(dir=out, prefix="inputs-") as temp:
        scratch = Path(temp)
        root = scratch / "selected source"
        decoy = root / "build/reg-interface-workflow"
        make_checkout(repo, root, cfg["base"], FILES + REG + ("Reg/lakefile.toml", "Reg/lake-manifest.json", "lakefile.toml", "Makefile"))
        make_checkout(repo, decoy, cfg["distinct_workflow"], FILES + REG)
        originals = steps(show(repo, cfg["base"], WORKFLOW))
        candidates = steps(show(repo, cfg["head"], WORKFLOW))
        assert originals["keys"]["run"].strip() == OLD
        assert (decoy / WORKFLOW).read_bytes() == show(repo, cfg["head"], WORKFLOW)
        assert sha((decoy / PROFILE).read_bytes()) == cfg["profile_sha256"]
        assert (decoy / MANIFEST).read_bytes() != (root / MANIFEST).read_bytes()
        assert (decoy / LAKE).read_bytes() != (root / LAKE).read_bytes()
        assert sha((root / PROFILE).read_bytes()) == cfg["profile_sha256"]
        assert not git(repo, "ls-tree", cfg["historical"], "--", PROFILE)
        assert git(repo, "diff", "--name-only", cfg["head"], cfg["rollback"]).decode().strip() == WORKFLOW
        env = inputs_env(root, scratch) | {"GITHUB_WORKFLOW_SHA": cfg["distinct_workflow"],
                                          "TRURETURING_REG_CONFIG_DIR": str(decoy / ".config/mise/conf.d")}
        env["GITHUB_SHA"] = cfg["distinct_workflow"]
        tools = release_tools((decoy / PROFILE).read_bytes(), assets)
        archive_path = archive(repo, cfg["base"], assets)
        cache = root / "build/tools-releases"
        cache.mkdir()
        shutil.copyfile(archive_path, cache / archive_path.name)

        # Bound only the support step's read of the workflow/run revision's tools
        # pin. Run its actual installer, Reg workspace owner, and file checks.
        workflow_pin = json.loads((decoy / AGGREGATE).read_bytes())["sha256"]
        api = f"repos/{env['GITHUB_REPOSITORY']}/contents/{AGGREGATE}?ref={cfg['distinct_workflow']}"
        proxy = scratch / "support-bin"
        proxy.mkdir()
        gh = proxy / "gh"
        gh.write_text("#!/bin/bash\nset -eu\n"
                      'test "$#" = 6\n'
                      'test "$1 $2 $3" = "api -H Accept: application/vnd.github.raw+json"\n'
                      'test "$4" = ' + shlex.quote(api) + '\n'
                      'test "$5 $6" = "--jq .sha256"\n'
                      "printf '%s\\n' " + workflow_pin + "\n")
        gh.chmod(0o755)
        support_env = dict(env, PATH=str(proxy) + os.pathsep + env["PATH"], GH_TOKEN="support-fixture-only")
        support_rows = {}
        support_rows["distinct_tools"] = execute(
            out, "support-distinct-tools", originals["support"]["run"], root, support_env, 0, {"supported"})
        expected_archive = json.loads((root / AGGREGATE).read_bytes())["sha256"]
        assert read_actions(out / "support-distinct-tools.actions") == {"existing": "1", "supported": "true"}
        assert aggregate_state(root) == dict(pin=expected_archive, stamp=expected_archive,
                                             archives=[expected_archive], legacy_present=True)
        support_rows["same_tools"] = execute(
            out, "support-same-tools", originals["support"]["run"], root,
            support_env | {"GITHUB_SHA": cfg["base"]}, 0, {"supported", "sparse"})
        assert support_rows["same_tools"]["values"] == {"supported": "true", "sparse": "true"}

        historic_keys = steps(show(repo, cfg["historical"], WORKFLOW))["keys"]
        assert historic_keys == originals["keys"]
        live = use_live_context()
        assert not live or set(live) == {"GITHUB_EVENT_NAME", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA"}
        rows = {}

        def run(mode, case="registered", expected=0, old=False, env_override=None):
            if mode.startswith("rollback"):
                workflow_rev = cfg["rollback"]
            elif mode == "historical-workflow":
                workflow_rev = cfg["historical"]
            elif old:
                workflow_rev = cfg["base"]
            else:
                workflow_rev = git(decoy, "rev-parse", "HEAD").decode().strip()
            script = steps(show(repo, workflow_rev, WORKFLOW))["keys"]
            bound = {key: value.replace("${{ github.workspace }}", str(root)) for key, value in script.get("env", {}).items()}
            run_env = tested_env(env, case) | bound | (env_override or {})
            with mutate(root, case):
                label = mode + "-" + case
                result = execute(out, label, script["run"], root, run_env, expected)
                result.update(source=git(root, "rev-parse", "HEAD").decode().strip(),
                              workflow=workflow_rev,
                              aggregate=aggregate_state(root), source_profile=(root / PROFILE).is_file(),
                              event={key: run_env[key] for key in ("GITHUB_EVENT_NAME", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")})
                if not expected:
                    verify_values(root, run_env, result["values"])
                    result["native"] = native_inputs((originals if old else candidates)["native"], result["values"])
                rows[label] = result
                return result

        cases = (*VALID, *INVALID, *EVENTS)
        contexts = {"live": live} if live else {}
        for case in (*cases, *contexts):
            run("base-present", case, 2 if case in INVALID else 0, old=True, env_override=contexts.get(case))

        def source_revision(name):
            rev = cfg[name]
            for path in FILES:
                target = root / path
                if git(repo, "ls-tree", rev, "--", path):
                    target.write_bytes(show(repo, rev, path))
                else:
                    target.unlink(missing_ok=True)
            git(root, "update-ref", "--no-deref", "HEAD", rev)

        def without_legacy(mode, expected, old=False):
            legacy = root / LEGACY
            parked = legacy.with_suffix(".parked")
            legacy.rename(parked)
            try:
                return run(mode, "no-script", expected, old=old)
            finally:
                parked.rename(legacy)

        without_legacy("base-present", 2, old=True)
        source_revision("head")
        for case in (*cases, *contexts):
            run("candidate-present", case, 2 if case in INVALID else 0, env_override=contexts.get(case))
        candidate_without_script = without_legacy("candidate-present", 0)
        assert candidate_without_script["native"] == rows["base-present-registered"]["native"]

        def installed_digests(mise_env):
            digests = {}
            for component, (asset_path, version) in tools.items():
                pin_dir = decoy / Path(PROFILE).parent
                path = Path(command("mise", "-C", pin_dir, "which", component,
                                    "--tool", f"http:{component}", env=mise_env).decode().strip())
                assert version in path.parts
                digests[component] = sha(path.read_bytes())
                assert digests[component] == sha(asset_path.read_bytes())
            return digests

        tool_digests = installed_digests(env)
        # The selected source can carry an older, real profile. The immutable
        # workflow supplies the executable and the source supplies its inputs.
        (root / PROFILE).write_bytes(show(repo, cfg["base"], ALTERNATE))
        source_override = run("older-source-pin")
        assert source_override["values"] == rows["base-present-registered"]["values"]

        source_revision("rollback")
        for case in (*cases, *contexts):
            run("rollback-present", case, 2 if case in INVALID else 0, env_override=contexts.get(case))

        without_legacy("rollback-present", 2)
        source_revision("historical")
        shutil.rmtree(root / "tools")
        # Keep the older archive in the selected source, as the unchanged
        # support installer would. The workflow checkout has its own pin.
        install = archive_only(repo, root, cfg["historical"], assets, env)
        historical_current = run("historical-workflow", old=True)
        historical_source = run("historical-source")
        assert historical_source["values"] == historical_current["values"]
        assert historical_source["aggregate"]["pin"] == historical_source["aggregate"]["stamp"] == workflow_pin
        assert historical_source["aggregate"]["pin"] != expected_archive
        assert not historical_source["source_profile"]

        source_revision("head")
        shutil.rmtree(root / "tools")
        shutil.rmtree(cache)
        (root / AGGREGATE).unlink()
        # The full common job checks support before it can reach keys.
        support_rows["no_aggregate"] = execute(
            out, "support-no-aggregate", candidates["support"]["run"], root, support_env, 1)
        with (root / LAYER).open("rb") as f:
            layer = f.read()
        (root / LAYER).unlink()
        support_rows["no_compile_layer"] = execute(
            out, "support-no-compile-layer", candidates["support"]["run"], root, support_env, 0, ())
        assert support_rows["no_compile_layer"]["output_names"] == []
        (root / LAYER).write_bytes(layer)
        assert aggregate_state(root) == dict(pin=None, stamp=None, archives=[], legacy_present=False)
        # The independent installation starts from an empty Mise store.
        env = inputs_env(root, scratch / "no-archive") | {
            "GITHUB_SHA": cfg["distinct_workflow"], "GITHUB_WORKFLOW_SHA": cfg["distinct_workflow"],
        }
        assert not Path(env["MISE_DATA_DIR"]).exists()
        for case in (*cases, *contexts):
            run("candidate-no-archive", case, 2 if case in INVALID else 0, env_override=contexts.get(case))
        assert installed_digests(env) == tool_digests
        run("rollback-no-archive", expected=2)
        assert "lean_actions.py" in (out / "rollback-no-archive-registered.stderr").read_text()
        run("restored-no-archive")

        for case in (*cases, *contexts):
            old = rows["base-present-" + case]
            for mode in ("candidate-present", "rollback-present", "candidate-no-archive"):
                new = rows[mode + "-" + case]
                assert (new["exit"], new["values"], new.get("native")) == (old["exit"], old["values"], old.get("native")), (mode, case)
        assert rows["restored-no-archive-registered"]["values"] == rows["base-present-registered"]["values"]
        for mode in ("base-present", "candidate-present", "rollback-present"):
            assert rows[mode + "-registered"]["aggregate"] == dict(
                pin=expected_archive, stamp=expected_archive, archives=[expected_archive], legacy_present=True)
        routes = replay_routes(out, originals, candidates, root, env, rows)
        record = dict(candidate=cfg, platform=host_platform(), support=support_rows, events=EVENTS, live=live,
                      rows=rows, route=routes, reader_sha256=tool_digests,
                      historical_install=install, workflow_aggregate_sha256=workflow_pin,
                      workflow_profile_sha256=sha((decoy / PROFILE).read_bytes()))
        save(out / "results.json", record)
        if live and os.environ.get("GITHUB_OUTPUT"):
            values = rows["candidate-no-archive-live"]["values"]
            path = rows["candidate-no-archive-live"]["native"]["path"]
            digest = sha(path.encode())
            with Path(os.environ["GITHUB_OUTPUT"]).open("a") as target:
                target.write(f"project_key={values['project_key']}\n")
                target.write(f"project_restore_prefix={values['project_restore_prefix']}\n")
                target.write(f"project_archive_path<<NATIVE_{digest}\n{path}\nNATIVE_{digest}\n")
        return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", help="candidate receipt path or the preflight Git commit")
    parser.add_argument("out", type=Path)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--assets", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    args.assets.mkdir(parents=True, exist_ok=True)
    repo, out, assets = (p.resolve() for p in (args.repository, args.out, args.assets))
    if re.fullmatch("[0-9a-f]{40}", args.config):
        result = preflight(repo, args.config, assets, out)
    else:
        result = suite(repo, json.loads(Path(args.config).read_bytes()), assets, out)
    print(f"Passed {len(result['rows'])} cache-key cases on {result['platform']}")


if __name__ == "__main__":
    main()
