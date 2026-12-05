"""Replay the protected test commands and capture their module and test identities."""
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
import tarfile
import urllib.request

import yaml

root = Path.cwd()
config = json.loads(Path(sys.argv[1]).read_bytes())
out = Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
mode = sys.argv[3]
fixture = root / config["dest"]
paths = [config["backfill"], config["progress"]]
env = {k: v for k, v in os.environ.items() if k not in {"PYTHONPATH", "PYTHONHOME", "REPORT_RELEASE_TEST_FIXTURE"}}
env.update(GITHUB_WORKSPACE=str(root), PYTHONNOUSERSITE="1", PYTHONDONTWRITEBYTECODE="1")


def check(*args):
    return subprocess.check_output(args, cwd=root)


def steps(revision):
    doc = yaml.safe_load(check("git", "show", f"{revision}:{config['workflow']}"))
    return {s.get("name"): s for s in doc["jobs"]["source"]["steps"]}


def save(name, data):
    (out / name).write_text(json.dumps(data, indent=2) + "\n")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(command, expected=0, extra=None):
    p = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", command],
                       cwd=root, env=env | (extra or {}), capture_output=True, timeout=150)
    assert p.returncode == expected, (command, p.returncode, p.stderr[-3000:].decode(errors="replace"))
    return p


old, new = steps(config["base"]), steps(config["head"])
selector = "Select the generation transport tests"
group = "Verify the changed generation transport"
checkout = "Check out the pinned Release test fixture"
assert old[selector] == new[selector]
assert old[checkout]["with"]["ref"] == new[checkout]["with"]["ref"] == config["source"]
owners = [".github/scripts/worktree-tests/test_lean_module_remote.py", config["fixture"]]
assert new[checkout]["with"]["sparse-checkout"].splitlines() == ["/" + name for name in owners + ["LICENSE"]]
old_body, new_body = (s[group]["run"].splitlines() for s in (old, new))
assert old_body[0] == new_body[0] == 'if [[ "$GENERATION_TESTS" == true ]]; then'
old_end, new_end = old_body.index("fi"), new_body.index("fi")
assert old_end == new_end and old_body[old_end:] == new_body[new_end:]
before = [line.strip() for line in old_body[1:old_end]]
after = [line.strip() for line in new_body[1:new_end]]
calls = {}
for i, command in enumerate(before):
    path = next((p for p in paths if command == "python3 -B " + p), None)
    if path:
        calls[path] = after[i]
    else:
        assert command == after[i]
assert len(calls) == 2
assert {key: value for key, value in new.items() if key not in {group, checkout}} == {key: value for key, value in old.items() if key not in {group, checkout}}

if mode == "preflight":
    inputs = out / "input"
    inputs.mkdir(exist_ok=True)
    action_out = out / "selection.actions"
    common = {"RUNNER_TEMP": str(inputs), "GITHUB_OUTPUT": str(action_out)}
    routes = {}
    for label, name, selected in [
        ("progress", paths[1], True), ("backfill", paths[0], True),
        ("scheduling", ".github/scripts/test-report-scheduling.py", True),
        ("pin", "Meta/tools-release.json", True), ("workflow", config["workflow"], True),
        ("other", "README.md", False), ("invalid", "../" + paths[1], False), ("empty", "", False),
    ]:
        (inputs / "changed-paths").write_bytes(name.encode() + b"\0" if name else b"")
        action_out.write_text("")
        run(new[selector]["run"], extra=common)
        assert action_out.read_text() == ("selected=true\n" if selected else "")
        routes[label] = selected
    trace = out / "order.trace"
    intercept = """record_command() {
  echo "$1" >> "$TRACE_FILE"
  if [[ "$1" == "$FAIL_AT" ]]; then return 23; fi
}
node() { record_command "node $*"; }
python3() { record_command "python3 $*"; }
"""
    sequences = []
    for commands in (before, after):
        canonical = []
        for command in commands:
            argv = shlex.split(command)
            if argv[0].startswith("PYTHONPATH="):
                argv = argv[1:]
            canonical.append(" ".join(argv))
        boundaries = []
        for index, fail in enumerate([*canonical, ""]):
            trace.write_text("")
            run(intercept + "\n".join(commands), 23 if fail else 0,
                {"FAIL_AT": fail, "TRACE_FILE": str(trace)})
            seen = trace.read_text().splitlines()
            assert seen == canonical[:index + 1]
            boundaries.append({"failed_at": index if fail else None, "executed": seen})
        sequences.append(boundaries)
    (Path(os.environ["RUNNER_TEMP"]) / "changed-paths").write_bytes(paths[1].encode() + b"\0")
    save("preflight.json", dict(routes=routes, before=before, after=after, sequences=sequences))
    raise SystemExit

rows = {}
runtime = {}
origins = {}
worktree = "tools/scripts/worktree/"
source_dir = str((fixture / owners[0]).parent.relative_to(root)) + "/"
assert check("git", "-C", fixture, "rev-parse", "HEAD").decode().strip() == config["source"]
checked = {str(p.relative_to(fixture)) for p in fixture.rglob("*") if p.is_file() and ".git" not in p.relative_to(fixture).parts}
assert checked == set(owners + ["LICENSE"]), checked
files = {k: sha((fixture / k).read_bytes()) for k in checked}
assert all(sha(check("git", "-C", fixture, "show", "HEAD:" + k)) == v for k, v in files.items())
check("git", "-C", fixture, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin", config["previous"])


def select(revision):
    check("git", "-C", fixture, "checkout", "--quiet", "--detach", revision)
    assert check("git", "-C", fixture, "rev-parse", "HEAD").decode().strip() == revision
    assert all((fixture / p).is_file() == (revision == config["source"]) for p in owners)


def compare_pair(label, scoped, expected):
    for path, count in zip(paths, [18, 82]):
        command = calls[path] if scoped else "python3 -B " + path
        p = run(command + " -v", expected)
        names = [n.decode() for n in re.findall(rb"^(test_\w+) \(", p.stderr, re.M)]
        if expected:
            assert b"No module named 'test_lean_module_remote'" in p.stderr
            if scoped:
                assert not names
        else:
            assert len(names) == len(set(names)) == count and b"\nOK\n" in p.stderr
        rows[label + "-" + Path(path).stem] = dict(exit=p.returncode, names=names, stderr_sha256=sha(p.stderr))


def observe_origin(label, scoped):
    parts = ["import importlib,inspect,sys", "p=importlib.import_module('test-report-progress')",
             "print(inspect.getfile(p.Service))", "print(sys.modules['test_lean_module_remote'].__file__)",
             "print(sys.modules['lean_module_cache'].__file__)", "print(sys.modules['lean_module_remote'].__file__)"]
    scoped_args = shlex.split(calls[paths[1]])
    loader = "import test_lean_module_remote" if scoped else "import sys;sys.path.insert(0,'.github/scripts')"
    env_arg = scoped_args[0].split("=", 1)[1].replace("$GITHUB_WORKSPACE", str(root))
    script = "; ".join([loader] + parts)
    p = run("python3 -B -c " + shlex.quote(script), extra={"PYTHONPATH": env_arg} if scoped else {})
    actual = [str(Path(f).resolve().relative_to(root)) for f in p.stdout.decode().splitlines()]
    classes = [source_dir + "lean_release_test_service.py", source_dir + "test_lean_module_remote.py"] if scoped else [worktree + "test_lean_module_remote.py"] * 2
    assert actual == classes + [worktree + "lean_module_cache.py", worktree + "lean_module_remote.py"]
    origins[label] = actual


assert (root / "tools/.release-sha256").exists()
compare_pair("aggregate-direct", False, 0)
observe_origin("aggregate-direct", False)
compare_pair("aggregate-pinned", True, 0)
observe_origin("aggregate-pinned", True)
select(config["previous"])
compare_pair("aggregate-rollback", True, 1)
select(config["source"])
compare_pair("aggregate-restored", True, 0)
park = out.parent / "original-tools-aggregate"
(root / "tools").rename(park)
pin = root / "Meta/tools-release.json"
pin_bytes = pin.read_bytes()
pin.unlink()
cache = root / "build/tools-releases"
if cache.exists():
    cache.rename(out.parent / "aggregate-cache")
profiles = json.loads(Path(sys.argv[4]).read_bytes())
try:
    for name, targets in profiles.items():
        target = targets["macos-arm64" if platform.system() == "Darwin" else "linux-arm64"]
        file = out.parent / (name + "-runtime.tar.gz")
        with urllib.request.urlopen(target["url"], timeout=90) as response, file.open("wb") as stream:
            shutil.copyfileobj(response, stream)
        assert sha(file.read_bytes()) == target["sha256"]
        with tarfile.open(file) as package:
            package.extractall(root, members=[m for m in package if m.isfile() and m.name.startswith("tools/")], filter="data")
        assert not (root / worktree / "test_lean_module_remote.py").exists()
        assert not (root / "tools/.release-sha256").exists() and not cache.exists() and not pin.exists()
        compare_pair(name + "-direct", False, 1)
        compare_pair(name + "-pinned", True, 0)
        observe_origin(name, True)
        select(config["previous"])
        compare_pair(name + "-rollback", True, 1)
        select(config["source"])
        compare_pair(name + "-restored", True, 0)
        runtime[name] = target["sha256"]
        shutil.rmtree(root / "tools")
finally:
    pin.write_bytes(pin_bytes)
    if not (root / "tools").exists():
        park.rename(root / "tools")
    if (out.parent / "aggregate-cache").exists():
        (out.parent / "aggregate-cache").rename(cache)
for label, row in rows.items():
    if row["exit"] == 0:
        path = next(p for p in paths if label.endswith(Path(p).stem))
        reference = rows["aggregate-direct-" + Path(path).stem]
        assert row["names"] == reference["names"]
save("proof.json", dict(platform=platform.system(), source=config["source"], head=config["head"], files=files,
     preflight=json.loads((out / "preflight.json").read_bytes()), origins=origins, rows=rows, runtimes=runtime))
