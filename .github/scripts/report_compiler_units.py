"""Read protected compiler unit checkpoints for source-pinned report workers."""

from datetime import datetime, timezone
import hashlib
import os
from pathlib import Path
import re
import subprocess
import time

from lean_generation_checkpoints import publisher
from lean_module_cache import REPORT_READ_ERRORS
from lean_module_remote import ACTIONS_CACHE, Remote

UNIT_PREFIX = "lean-compiler-unit-v1-"
UNIT_PATH = "build/lean-cache/shards/compiler-checkpoints/unit"
# The Linux compiler's Actions SDK hashes its literal path, compression method and version salt.
UNIT_VERSION = hashlib.sha256(f"{UNIT_PATH}|zstd-without-long|1.0".encode()).hexdigest()
ADDRESS = re.compile(UNIT_PREFIX + r"([0-9a-f]{64})-([0-9a-f]{64})-([1-9][0-9]*)\Z")
ENDPOINT = ("actions/caches?ref=refs%2Fheads%2Fdev&key=" + UNIT_PREFIX
            + "&sort=created_at&direction=desc&per_page=100&page=")


def inventory(remote, *, after=None, page=1, limit=None):
    """Return only new entries. A busy runner can continue bounded pages on its next poll."""
    entries = []
    newest = None
    last_page = page + limit if limit else None
    while last_page is None or page < last_page:
        rows = remote.api(ENDPOINT + str(page))["actions_caches"]
        for row in rows:
            stamp = row["created_at"]
            if newest is None:
                newest = stamp
            if after is not None and stamp < after:
                return entries, newest, None
            if row["ref"] != "refs/heads/dev" or row["version"] != UNIT_VERSION:
                continue
            match = ADDRESS.fullmatch(row["key"])
            if match:
                key, sha, size = match.groups()
                entries.append((key, dict(sha256=sha, bytes=int(size), version=ACTIONS_CACHE)))
        if len(rows) < 100:
            return entries, newest, None
        page += 1
    return entries, newest, page


class ReportCompilerInputs(Remote):
    """Keep compiler writes under their original workflow's authority."""
    def __init__(self, root, snapshot=None):
        super().__init__(root)
        self.entries = dict((snapshot or {}).get("entries", {}))
        self.after = (snapshot or {}).get("after")
        self.page = 1
        self.newest = None
        self.next_poll = time.monotonic() + 180
        self.unit_count = 0
        self.recheck = {}

    def snapshot(self):
        publisher("report")
        started = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.000000Z")
        self.after = started
        try:
            entries, newest, _ = inventory(self)
            self.after = newest or started
            self.entries.update(entries)  # The pinned coordinator selects the oldest surviving build.
        except REPORT_READ_ERRORS as error:
            print(f"Compiler unit inventory unavailable: {error}", flush=True)
        return {"entries": self.entries, "after": self.after}

    def poll(self):
        if not self.after or time.monotonic() < self.next_poll:
            return
        self.next_poll = time.monotonic() + 180
        for key, (row, retry_time) in list(self.recheck.items()):
            if time.monotonic() >= retry_time:
                self.entries[key] = row
                del self.recheck[key]
        try:
            entries, newest, page = inventory(self, after=self.after, page=self.page, limit=3)
        except REPORT_READ_ERRORS as error:
            print(f"Compiler unit update unavailable: {error}", flush=True)
            return
        if self.page == 1:
            self.newest = newest
        for key, row in reversed(entries):
            self.entries.setdefault(key, row)
        if page:
            self.page = page
        else:
            self.page = 1
            self.after = self.newest or self.after

    def compiler_cache(self, operation, kind, key, sha, size, path):
        if (operation, kind) != ("get", "unit"):
            raise ValueError("only compiler unit reads are available to report workers")
        bridge = os.environ["LEAN_REPORT_CACHE_BRIDGE"]
        try:
            run = subprocess.run(["node", bridge, "compiler-unit", key, sha, size, str(Path(path).resolve())],
                                 timeout=180, check=False)
        except (OSError, subprocess.TimeoutExpired) as error:
            print(f"Compiler cache unit {key} read unavailable: {error}", flush=True)
            run = None
        if (run is None or run.returncode) and key in self.entries:
            self.recheck[key] = (self.entries.pop(key), time.monotonic() + 300)
        return run is not None and run.returncode == 0
