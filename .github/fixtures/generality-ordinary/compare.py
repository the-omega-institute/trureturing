"""Compare the installed command with the corrected author preflight on its actual sources."""

from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys


CLEAN_HEADER = "-- generality: G"
ADJACENT_HEADER = "-- generality:G"


def run(command, *args):
    process = subprocess.run([*command, *args], capture_output=True, timeout=30)
    return process.returncode, process.stdout, process.stderr


def compare(binary, original, incidents, fix, instance_tree=None):
    checked = ["bash", original]
    current = [binary]
    source = "D5/S3/ContinuousObservables/FreePermutationObserverDistance.lean"
    clean = "D5/S0/Rewriting/GuardedBoxPaths.lean"
    instance = "D5/S1/Digit/Raw.lean"

    def verify(root, entry, suffix, lines=1):
        expected = run(checked, root, entry)
        actual = run(current, root, entry)
        assert actual == expected, (entry, actual, expected)
        code, stdout, stderr = actual
        assert code == 0 and stdout.endswith(suffix) and not stderr, actual
        assert len(stdout.splitlines()) == lines, actual

    instance_tree = instance_tree or fix
    for root, entry in ((incidents, source), (fix, clean), (instance_tree, instance)):
        assert (root / entry).is_file(), root / entry
    verify(incidents, source, b"SL010_VIOLATION count=14\n", 6)
    verify(fix, clean, b"SL010_OK\n")
    verify(instance_tree, instance, b"SL010_OK (not a G artifact)\n")
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "D5").mkdir()
        (root / "D5/Root.lean").write_text(
            CLEAN_HEADER + "\nimport D5.Shared\nimport D5.Shared\nimport D5.Back\n"
            "import D5.NoFile\n import D5.Indented\n"
        )
        (root / "D5/Shared.lean").write_text("-- generality: I\nimport D5.Back\n")
        (root / "D5/Back.lean").write_text("-- generality: E\nimport D5.Root\n")
        (root / "D5/Indented.lean").write_text("-- generality: I\n")
        verify(root, "D5/Root.lean", b"SL010_VIOLATION count=4\n", 5)
        prefix = root / "D5/Header.lean"
        for header, expected in [
            (ADJACENT_HEADER, "SL010_OK (not a G artifact)"),
            ("-- Generality: g", "SL010_OK (not a G artifact)"),
            ("\n" * 19 + "-- GENERALITY:\tG", "SL010_VIOLATION count=5"),
            ("\n" * 20 + "-- generality: G", "SL010_OK (not a G artifact)"),
        ]:
            prefix.write_text(header + "\nimport D5.Shared\n")
            verify(root, "D5/Header.lean", expected.encode() + b"\n", 6 if "count" in expected else 1)
        verify(root, "D5/Missing.lean", b"SL010_OK (not a G artifact)\n")
        for arguments in ((), (str(root),), (str(root / "absent"), clean)):
            old = run(checked, *arguments)
            new = run(current, *arguments)
            assert old[0] == new[0] == 1 and old[1] == new[1] == b"" and old[2] and new[2]
    print("PASS archived 14-edge report, clean G, non-G, cycle, repeated edges, 20-line header and invalid arguments")


if __name__ == "__main__":
    # The historical command requires this fixed scratch pathname. Avoid overwriting an existing file.
    scratch = Path("/tmp/sl010.out")
    fd = os.open(scratch, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    inode = os.fstat(fd).st_ino
    os.close(fd)
    try:
        compare(*(Path(x).resolve() for x in sys.argv[1:]))
    finally:
        if scratch.stat().st_ino == inode:
            scratch.unlink()
