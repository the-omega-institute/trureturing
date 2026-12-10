"""Install the producer's archive with exactly the retired host copies removed."""
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import sys
import tarfile
import tempfile

def install(host, producer, files, out):
    def members(package):
        with tarfile.open(package, "r:gz") as stream:
            names = {}
            for member in stream:
                assert member.isfile() and member.name not in names
                names[member.name] = (member.mode, sha256(stream.extractfile(member).read()).hexdigest())
            return names

    original = producer / "build/trureturing-tools.tar.gz"
    source = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=producer, text=True).strip()
    lock = host / "Meta/tools-release.json"
    old = json.loads(lock.read_bytes())
    assert old["sha256"] == sha256(original.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory() as temp:
        staging = Path(temp)
        env = os.environ | {"GIT_INDEX_FILE": str(staging / "index")}
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=producer, env=env, text=True).strip()
        git("read-tree", source)
        git("update-index", "--force-remove", "--", *sorted(files))
        tree = git("write-tree")
        changed = git("diff-tree", "--no-renames", "--no-commit-id", "-r", "--name-status", source, tree)
        assert sorted(changed.splitlines()) == sorted("D\t" + name for name in files)
        subprocess.run([sys.executable, producer / "package_release.py", "--revision", tree,
                        "--output-dir", staging], cwd=producer, check=True)
        projected = staging / original.name
        before, after = members(original), members(projected)
        assert {name: before[name][1] for name in files} == files
        assert after == {name: value for name, value in before.items() if name not in files}
        new = {"version": "v0.0.0-withdrawal.g" + tree, "sha256": sha256(projected.read_bytes()).hexdigest()}
        lock.write_text(json.dumps(new, indent=2) + "\n")
        subprocess.run([sys.executable, "-I", "-B", ".github/scripts/install-tools.py",
                        "--archive", projected], cwd=host, check=True)
    assert not any((host / name).exists() for name in files)
    assert all(sha256((producer / name).read_bytes()).hexdigest() == digest for name, digest in files.items())
    (out / "archive-withdrawal.json").write_text(json.dumps({
        "source": source, "tree": tree, "original": old, "withdrawn": new, "removed": files,
        "members_before": len(before), "members_after": len(after)
    }, indent=2) + "\n")
