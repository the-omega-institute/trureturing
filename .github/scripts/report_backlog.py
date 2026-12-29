"""Read protected Report history and check archives."""

import atexit
from functools import cache
import importlib.util
import json
from pathlib import Path
import re
import subprocess
from threading import Lock


_pin_spec = importlib.util.spec_from_file_location(
    "pin_source", Path(__file__).resolve().parents[1] / "actions/lean-cache-shards/pin-source.py"
)
pin = importlib.util.module_from_spec(_pin_spec)
_pin_spec.loader.exec_module(pin)

PREFIX = pin.PREFIX
first_parents = pin.first_parents


@cache
def _archive_checks(runtime):
    # Reuse one reader per worker, including large restores with many tiny archives.
    child = subprocess.Popen([runtime, "report-archive-checks"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, text=True, encoding="utf-8")
    lock = Lock()

    @atexit.register
    def close():
        child.stdin.close()
        child.stdout.close()
        child.wait()

    def check(operation, request):
        with lock:
            print(json.dumps([operation, request], separators=(",", ":")), file=child.stdin, flush=True)
            return json.loads(child.stdout.readline())
    return check


REPORT_TAG = re.compile(r"lean-modules-([0-9a-f]{40})-report")
OWNER_LAYOUT = "report-compiler-owners-v1.json"
