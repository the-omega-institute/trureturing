"""Exercise the installed restore against actual Lake products and a bounded publication."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


BINARY, SOURCE_INPUTS, OLD_BINARY = map(Path, sys.argv[1:4])
ISSUER = sys.argv[4]
BINARY = BINARY.resolve()
SOURCE_INPUTS = SOURCE_INPUTS.resolve()
OLD_BINARY = OLD_BINARY.resolve()
ADAPTER = BINARY.parent.parent / "lib/lake-seed" / ISSUER / "tools/scripts/worktree"
SOURCE = "1234567890abcdef1234567890abcdef12345678"
NAMES = ("D5.Alpha", "D5.Beta")
TOOLCHAIN = "leanprover/lean4:v4.35.0\n"
# The fixture intercepts the Release transport boundary. It leaves the shipped
# selector, index/plan checks, Lean header reader and archive restorer in use.
BRIDGE = """
import json, os, runpy, shutil, sys
from pathlib import Path
path = Path(sys.argv.pop(1))
sys.argv[0] = str(path)
sys.path.insert(0, str(path.parent))
import lean_module_remote
class Remote:
    def __init__(self, root, deadline=None, kind='compiler'):
        self.kind, self.deadline = kind, deadline
        self.data = Path(os.environ['LAKE_SEED_FIXTURE'])
    def latest(self):
        if self.kind == 'report' or os.environ.get('LAKE_SEED_MISS'):
            return None
        return json.loads((self.data / 'index.json').read_bytes())
    def publication_layout(self, version, name):
        if name == lean_module_remote.COMPILER_PLAN:
            return json.loads((self.data / 'plan.json').read_bytes())
    def download(self, row, path):
        shutil.copyfile(self.data / 'shard.tar.gz', path)
        if os.environ.get('LAKE_SEED_CORRUPT'):
            with path.open('ab') as out:
                out.write(b'extra')
        return 'fixture'
lean_module_remote.Remote = Remote
runpy.run_path(str(path), run_name='__main__')
"""


def run(command, *, cwd, env=None):
    return subprocess.run(list(map(str, command)), cwd=cwd, env=env, capture_output=True)


def checked(command, *, cwd):
    result = run(command, cwd=cwd)
    if result.returncode:
        raise ValueError((command, result.returncode, result.stdout.decode(), result.stderr.decode()))
    return result.stdout


def put(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def inventory(build):
    return {str(path.relative_to(build)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(build.rglob("*")) if path.is_file()}


def restore(binary, host, requested, env):
    return run([binary, "restore-lake-seed", "--repository", host, "--targets-file", requested, "--issuer", ISSUER], cwd=host, env=env)


def test(directory, real_sources=None):
    names = NAMES if real_sources is None else ("D5.S0.Conventions.TotalCode", "D5.X_Frontier.D5P001")
    host = directory / "checkout"
    host.mkdir()
    checked(["git", "init", "-q"], cwd=host)
    for name, default in zip(names, ("def alpha : Nat := 1\n", "def beta : Nat := 2\n"), strict=True):
        source = name.replace(".", "/") + ".lean"
        data = (real_sources / source).read_text() if real_sources else default
        put(host / source, data)
    revision = "0" * 40
    lakefile = 'name = "trureturing"\n[[lean_lib]]\nname = "D5"\n'
    put(host / "lakefile.toml", lakefile)
    put(host / "Reg/lakefile.toml", 'name = "reg"\nbuildDir = "../.lake/build/reg"\n')
    put(host / "lean-toolchain", TOOLCHAIN)
    # Preserve the issuer's tracked and nonignored-untracked workspace inputs.
    tracked = names[0].replace(".", "/") + ".lean"
    ignored = names[0].replace(".", "/").rsplit("/", 1)[0] + "/Ignored.lean"
    put(host / ignored, "this is not a Lean header\n")
    put(host / ".gitignore", "/" + ignored + "\n")
    checked(["git", "add", tracked, ".gitignore", "lakefile.toml", "lean-toolchain", "Reg/lakefile.toml"], cwd=host)
    assert checked(["git", "ls-files", "--others", "--exclude-standard"], cwd=host).decode().splitlines() == [
        names[1].replace(".", "/") + ".lean"
    ]
    checked(["lake", "build", *(f"+{name}:olean" for name in names)], cwd=host)
    lake_manifest = json.loads((host / "lake-manifest.json").read_bytes())
    lake_manifest["packages"] = [{"name": "mathlib", "rev": revision, "inputRev": "v4.35.0"}]
    put(host / "lake-manifest.json", json.dumps(lake_manifest))

    for package in ("lean-inspector", "lean-inspector-reg", "lean-inspector-interface"):
        shutil.copytree(SOURCE_INPUTS / "tools" / package, host / "tools" / package)
    sys.path.insert(0, str(ADAPTER))
    from lean_module_cache import checkout_targets, compiler_environment, shard_row
    from lean_module_shards import pack_shard
    modules, targets = checkout_targets(host)
    build = host / ".lake/build"
    reference = inventory(build)
    requested = directory / "targets"
    put(requested, "  " + names[0] + "\t" + names[1] + "\x1f" + names[0] + "\r\nD5.Absent\n")
    rows = {name: dict(targets[name], shard="D5") for name in names}
    # One root matches its compiler key. The other selects a validated Lake seed.
    rows[names[1]]["key"] = "f" * 64
    version = "lean-modules-" + SOURCE
    shard = shard_row(revision, "v4.35.0", rows, "D5", names, kind="compiler")
    archive = pack_shard(host, modules, names, directory / "shard.tar.gz", shard["fingerprint"], kind="compiler")
    shard.update(archive, version=version)
    index = dict(schema="lean-module-shards-v1", kind="compiler", source=SOURCE, mathlib=revision,
                 version=version, targets=rows, shards={"D5": shard})
    plan = dict(index, compiler_dag={"environment": compiler_environment(host)})
    put(directory / "index.json", json.dumps(index))
    put(directory / "plan.json", json.dumps(plan))
    shutil.rmtree(build)

    bridge = directory / "transport.py"
    put(bridge, BRIDGE)
    wrapper = directory / "bin/python3"
    put(wrapper, '#!/bin/sh\nshift 4\nexec "$LAKE_SEED_PYTHON" -I -B "$LAKE_SEED_TRANSPORT" "$@"\n')
    wrapper.chmod(0o755)
    env = dict(os.environ, PATH=str(wrapper.parent) + os.pathsep + os.environ["PATH"],
               LAKE_SEED_PYTHON=sys.executable, LAKE_SEED_FIXTURE=str(directory), LAKE_SEED_TRANSPORT=str(bridge))
    baseline = SOURCE_INPUTS / "tools/scripts/worktree/lean_module_cache.py"
    historical = run([sys.executable, "-I", "-B", bridge, baseline, "--repository", host, "restore", "--lake-seed",
                      "--targets-file", requested], cwd=host, env=env)
    if historical.returncode:
        raise ValueError(historical.stderr.decode())
    legacy = inventory(build)
    assert legacy and len(legacy) < len(reference)
    for path, digest in legacy.items():
        assert reference[path] == digest
    shutil.rmtree(build)
    shutil.rmtree(host / "tools")
    candidate = restore(BINARY, host, requested, env)
    if candidate.returncode:
        raise ValueError(candidate.stderr.decode())
    assert json.loads(candidate.stdout) == json.loads(historical.stdout)
    assert inventory(build) == legacy
    if ISSUER == "3965a19507e1736dfd1a6239cd9b0d0b4c12df32":
        default_command = [BINARY, "restore-lake-seed", "--repository", host, "--targets-file", requested]
        pin = host / "Meta/tools-release.json"
        assert not pin.exists()
        shutil.rmtree(build)
        ignored_inspector = host / "tools/lean-inspector/build_inputs.py"
        with (host / ".gitignore").open("a") as ignore:
            ignore.write("/tools/\n")
        put(ignored_inspector, "# Input from a newer installed tools archive\n")
        old_default = run([OLD_BINARY, *default_command[1:]], cwd=host, env=env)
        assert old_default.returncode == 1 and b"differs from reader manifest" in old_default.stderr
        assert not build.exists()
        rejected = restore(BINARY, host, requested, env)
        assert rejected.returncode == 1 and b"differs from reader manifest" in rejected.stderr
        assert not build.exists()
        damaged_package = directory / "damaged-package"
        shutil.copytree(BINARY.parent.parent, damaged_package)
        put(damaged_package / "lib/lake-seed" / ISSUER / "tools/lean-inspector/build_inputs.py", "# altered payload\n")
        damaged = run([damaged_package / "bin" / BINARY.name, *default_command[1:]], cwd=host, env=env)
        assert damaged.returncode == 1 and b"differs from reader manifest" in damaged.stderr
        assert not build.exists()
        packaged = run(default_command, cwd=host, env=env)
        assert packaged.returncode == 0, packaged.stderr.decode()
        assert json.loads(packaged.stdout) == json.loads(historical.stdout)
        assert inventory(build) == legacy
        shutil.rmtree(host / "tools")
        put(pin, json.dumps({"source_sha": "a" * 40, "sha256": "b" * 64}))
        explicit = restore(BINARY, host, requested, env)
        assert explicit.returncode == 1 and b"differs from requested" in explicit.stderr
        # The historical checkout's inventory still identifies its original archive.
        unprepared = run(default_command, cwd=host, env=env)
        assert unprepared.returncode == 1 and (b"b" * 64 + b".tar.gz") in unprepared.stderr
        pin.unlink()
    print(json.dumps({"result": json.loads(candidate.stdout), "files": legacy,
                      "fixture_sources": [str(name) for name in names]}, sort_keys=True))

    shutil.rmtree(build)
    rollback = restore(OLD_BINARY, host, requested, env)
    assert rollback.returncode == 0 and inventory(build) == legacy, rollback
    shutil.rmtree(build)
    restored = restore(BINARY, host, requested, env)
    assert restored.returncode == 0 and inventory(build) == legacy
    shutil.rmtree(build)
    missing = restore(BINARY, host, requested, env | {"LAKE_SEED_MISS": "1"})
    assert missing.returncode == 3 and not missing.stdout and not build.exists()
    bad = restore(BINARY, host, requested, env | {"LAKE_SEED_CORRUPT": "1"})
    assert bad.returncode == 1 and b"shard length or checksum mismatch" in bad.stderr and not build.exists(), bad
    empty = directory / "empty"
    put(empty, "\u00a0\t\x1c\n")
    result = restore(BINARY, host, empty, os.environ)
    assert result.returncode == 0 and json.loads(result.stdout) == {"requested": 0, "restored": 0, "compiler_seeded": 0}
    assert restore(BINARY, host, directory / "absent", os.environ).returncode == 1
    put(empty, "ignored")
    empty.write_bytes(b"\xff")
    assert restore(BINARY, host, empty, os.environ).returncode == 1


with tempfile.TemporaryDirectory() as temporary:
    test(Path(temporary), Path(sys.argv[5]).resolve() if len(sys.argv) == 6 else None)
