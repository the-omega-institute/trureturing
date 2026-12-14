"""Read protected compiler unit checkpoints for source-pinned report workers."""

import atexit
from collections import Counter
from datetime import datetime, timezone
import hashlib
from http.client import RemoteDisconnected
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

import lean_cache_release as host
from lean_generation_checkpoints import publisher
from lean_generation_index import MAX_INDEX
from lean_generation_objects import GitHubHTTP
from lean_module_cache import REPORT_READ_ERRORS
from lean_module_remote import ACTIONS_CACHE, Remote, json_body

UNIT_PREFIX = "lean-compiler-unit-v1-"
UNIT_PATH = "build/lean-cache/shards/compiler-checkpoints/unit"
# The Linux compiler's Actions SDK hashes its literal path, compression method and version salt.
UNIT_VERSION = hashlib.sha256(f"{UNIT_PATH}|zstd-without-long|1.0".encode()).hexdigest()
ADDRESS = re.compile(UNIT_PREFIX + r"([0-9a-f]{64})-([0-9a-f]{64})-([1-9][0-9]*)(?:-retry-[0-9a-f]{16})?\Z")
ENDPOINT = ("actions/caches?ref=refs%2Fheads%2Fdev&key=" + UNIT_PREFIX
            + "&sort=created_at&direction=desc&per_page=100&page=")

REPORT_UNIT_PREFIX = "lean-report-unit-v1-"
REPORT_FACET_PREFIX = "lean-report-facet-v1-"
REPORT_INVENTORY_ENDPOINT = ("actions/caches?ref=refs%2Fheads%2Fdev&key={prefix}"
                             "&sort=created_at&direction=desc&per_page=100&page=")
_RETRYABLE_METADATA_GETS = (
    "releases/tags/",
    REPORT_INVENTORY_ENDPOINT.format(prefix=REPORT_UNIT_PREFIX),
    REPORT_INVENTORY_ENDPOINT.format(prefix=REPORT_FACET_PREFIX),
)


def inventory_page(remote, page, *, retries=0):
    for attempt in range(retries + 1):
        try:
            return remote.api(ENDPOINT + str(page))["actions_caches"]
        except REPORT_READ_ERRORS:
            if attempt == retries:
                raise
            time.sleep(2 ** attempt)


def addresses(rows):
    for row in rows:
        if row["ref"] != "refs/heads/dev" or row["version"] != UNIT_VERSION:
            continue
        match = ADDRESS.fullmatch(row["key"])
        if match:
            key, sha, size = match.groups()
            yield key, dict(sha256=sha, bytes=int(size), version=ACTIONS_CACHE)


REPORT_REQUESTS = Counter()


@atexit.register
def log_transport_counts():
    if REPORT_REQUESTS:
        print("Report Release transport " + json.dumps(dict(REPORT_REQUESTS), sort_keys=True), flush=True)


class ReportAssetHTTP(GitHubHTTP):
    def asset(self, *args, **options):
        for block in super().asset(*args, **options):
            REPORT_REQUESTS["asset_bytes_read"] += len(block)
            yield block

    def request(self, url, **options):
        method = options.get("method", "GET")
        if method == "GET":
            if options.get("redirect"):
                REPORT_REQUESTS["asset_redirect_get"] += 1
            elif options.get("accept") == "application/octet-stream":
                REPORT_REQUESTS["asset_payload_get"] += 1
            else:
                REPORT_REQUESTS["api_get"] += 1
        if options.get("redirect") and options.get("method", "GET") == "GET":
            # A cached 302 can point back to the same rejected signature on renewal.
            separator = "&" if "?" in url else "?"
            url += f"{separator}report_refresh={time.time_ns()}"
        return super().request(url, **options)


class ReportRemote(Remote):
    def __init__(self, root, *args, **options):
        super().__init__(root, *args, **options)
        self.http = ReportAssetHTTP(self.deadline)

    def matches_publication_layout(self, version, name, layout):
        catalog = self.catalog(version)
        asset = catalog[1].get(name) if catalog else None
        if not asset:
            return False
        if asset["state"] == "uploaded" and 0 < asset["size"] <= MAX_INDEX:
            payload = json_body(layout)
            if (len(payload) == asset["size"]
                    and asset.get("digest") == "sha256:" + hashlib.sha256(payload).hexdigest()):
                return True
        # Earlier writers may have serialized an equivalent JSON object differently.
        return self.publication_layout(version, name) == layout

    def catalog_release(self, tag):
        # ReportRemote.api owns the release-tag retry budget for catalog reads too.
        return self.api("releases/tags/" + tag)

    def api(self, path, method="GET", **fields):
        if method != "GET" or not path.startswith(_RETRYABLE_METADATA_GETS):
            return super().api(path, method, **fields)
        for attempt in range(4):
            try:
                return super().api(path, method, **fields)
            except host.GitHubCommandError as error:
                status = re.match(r"HTTP ([0-9]{3}):", error.stderr or "")
                if status:
                    if status[1] not in ("500", "502", "503", "504"):
                        raise
                elif not isinstance(error.__cause__, RemoteDisconnected):
                    raise
                delay = 2 ** attempt
                if attempt == 3 or host.remaining(self.deadline) <= delay:
                    raise
                reason = f"HTTP {status[1]}" if status else "RemoteDisconnected"
                print(f"Retrying GET {path} in {delay}s after {reason}.", flush=True)
                time.sleep(delay)


class ReportCompilerInputs(ReportRemote):
    """Keep compiler writes under their original workflow's authority."""
    def __init__(self, root, snapshot=None):
        super().__init__(root)
        snapshot = snapshot or {}
        self.entries = dict(snapshot.get("entries", {}))
        self.after = snapshot.get("after")
        self.head = snapshot.get("head")
        self.gaps = list(snapshot.get("gaps", []))
        self.page = 1
        self.newest = None
        self.next_poll = time.monotonic() + 180
        self.unit_count = 0
        self.recheck = {}
        self.started = bool(snapshot)
        self.resume_page = None

    def snapshot(self):
        publisher("report")
        if self.started and (not self.resume_page or time.monotonic() < self.next_poll):
            self.poll()
            return {"entries": self.entries, "after": self.after, "gaps": list(self.gaps), "head": self.head}
        self.started = True
        started = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.000000Z")
        page = self.resume_page or 1
        self.resume_page = None
        while True:
            try:
                rows = inventory_page(self, page, retries=3)
            except REPORT_READ_ERRORS as error:
                print(f"Compiler unit inventory page {page} unavailable after retries: {error}", flush=True)
                if page == 1 or len(self.gaps) >= 2:
                    # A long-lived coordinator resumes at the interrupted page. Children
                    # inherit only discovered addresses and known gaps in this snapshot.
                    self.resume_page = page
                    self.next_poll = time.monotonic() + 180
                    return {"entries": self.entries, "after": None, "gaps": [*self.gaps, page], "head": None}
                self.gaps.append(page)
                page += 1
                continue
            if page == 1:
                self.head = rows[0]["created_at"] if rows else started
            self.entries.update(addresses(rows))  # The pinned coordinator selects the oldest surviving build.
            if len(rows) < 100:
                break
            page += 1
        self.after = None if self.gaps else self.head
        return {"entries": self.entries, "after": self.after, "gaps": self.gaps, "head": self.head}

    def poll(self):
        if self.resume_page or time.monotonic() < self.next_poll:
            return
        self.next_poll = time.monotonic() + 180
        for key, (row, retry_time) in list(self.recheck.items()):
            if time.monotonic() >= retry_time:
                self.entries[key] = row
                del self.recheck[key]
        try:
            if self.gaps:
                # A worker can repair a known failed page, never enumerate the initial inventory.
                page = self.gaps[0]
                rows = inventory_page(self, page)
                self.entries.update(addresses(rows))
                self.gaps.pop(0)
                if not self.gaps:
                    self.after = self.head
                return
            if not self.after:
                return
            for _ in range(3):
                rows = inventory_page(self, self.page)
                if self.page == 1:
                    self.newest = rows[0]["created_at"] if rows else self.after
                changed = [row for row in rows if row["created_at"] >= self.after]
                for key, row in reversed(list(addresses(changed))):
                    self.entries.setdefault(key, row)
                if len(changed) != len(rows) or len(rows) < 100:
                    self.page = 1
                    self.after = self.newest
                    break
                self.page += 1
        except REPORT_READ_ERRORS as error:
            print(f"Compiler unit update unavailable: {error}", flush=True)

    def compiler_cache(self, operation, kind, key, sha, size, path):
        if (operation, kind) != ("get", "unit"):
            raise ValueError("only compiler unit reads are available to report workers")
        bridge = os.environ["LEAN_REPORT_CACHE_BRIDGE"]
        destination = Path(path).resolve()
        deadline = time.monotonic() + 180
        for attempt in range(2):
            # The parent owns cleanup if Node exits during download or extraction.
            with tempfile.TemporaryDirectory(dir=destination.parent) as scratch:
                payload = Path(scratch) / "payload"
                try:
                    run = subprocess.run(["node", bridge, "compiler-unit", key, sha, size, str(payload)],
                                         timeout=max(0, deadline - time.monotonic()), check=False)
                except (OSError, subprocess.TimeoutExpired) as error:
                    print(f"Compiler cache unit {key} read unavailable: {error}", flush=True)
                    break
                if run.returncode == 0:
                    payload.replace(destination)
                    return True
                if run.returncode == 65:
                    raise ValueError("compiler cache payload differs from its protected address: " + key)
                if run.returncode != 1 or attempt or time.monotonic() >= deadline:
                    break
                print(f"Compiler cache reader exited unexpectedly for {key}; retrying the exact read once.", flush=True)
        if key in self.entries:
            self.recheck[key] = (self.entries.pop(key), time.monotonic() + 300)
        return False
