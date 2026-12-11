"""Exercise the operator's candidate checkout, a separately selected Engine, and index changes."""

from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess
import sys


def result(command, root):
    run = subprocess.run(command, cwd=root, capture_output=True, timeout=1200)
    return run.returncode, run.stdout, run.stderr


def check(binary, tree, original):
    engine, = sorted((tree / "tools/StrataLint.Cli/bin/Release").glob("net*/StrataLint.Engine.dll"))

    def compare(label, args=()):
        expected = result(["bash", original, tree], tree)
        actual = result([binary, tree, *args], tree)
        assert actual == expected, (label, actual, expected)
        rc, output, errors = actual
        summary = re.fullmatch(rb"REAL_SURFACE_RESULT files=(\d+) findings=(\d+)", output.splitlines()[-1])
        assert summary and not errors
        files, findings = map(int, summary.groups())
        assert files > 0 and len(output.splitlines()) == findings + 1 and rc == int(findings > 0)
        return files, findings, output

    first = compare("original")
    assert compare("explicit", ["--engine", engine]) == first
    path = Path(".github/workflows/candidate-surface-control.yml")
    full = tree / path
    assert not full.exists()
    full.write_text("# Candidate surface control\n")
    try:
        assert compare("untracked") == first
        subprocess.run(["git","add","--",path],cwd=tree,check=True)
        tracked = compare("tracked")
        assert tracked[:2] == (first[0] + 1, first[1])
        full.write_text("name: historical read\njobs:\n  read:\n    steps:\n      - run: git show HEAD~1:README.md\n")
        found = compare("modified tracked contents")
        assert found[:2] == (tracked[0], tracked[1] + 1)
    finally:
        subprocess.run(["git", "rm", "--cached", "-f", "--ignore-unmatch", "--", path],cwd=tree,check=True,stdout=subprocess.DEVNULL)
        full.unlink(missing_ok=True)
    assert compare("restored") == first
    with TemporaryDirectory() as folder:
        root = Path(folder)
        before = result(["bash", original, root], root)
        after = result([binary, root], root)
        assert before == after and after[0] == 64, (before, after)
        alias = root / "linked"
        alias.symlink_to(root,target_is_directory=True)
        assert result(["bash",original,alias],root) == result([binary,alias],root)
        missing = result([binary, root, "--engine", root / "missing.dll"], root)
        assert missing[0] == 64 and not missing[1] and missing[2]
    print(f"PASS candidate Engine scanned {first[0]} files with {first[1]} findings; tracked insertion, rejection, restoration, detached selection and missing Engine")


if __name__ == "__main__":
    check(*(Path(v).resolve() for v in sys.argv[1:]))
