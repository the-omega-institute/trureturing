"""Exercise the native auto-merge decision for every flag combination."""
from itertools import product
from pathlib import Path
import subprocess
import sys

binary = Path(sys.argv[1]).resolve()
for accepted, auto, requested_draft, observed_draft in product((False, True), repeat=4):
    flags = (accepted, auto, requested_draft, observed_draft)
    action = subprocess.check_output([binary, *[str(int(flag)) for flag in flags]], text=True).strip()
    expected = "merge" if accepted and auto and not requested_draft and not observed_draft else "skip"
    if action != expected:
        raise AssertionError((flags, action, expected))
