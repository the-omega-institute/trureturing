"""Dispatch verified compiler units and physical shards for one pinned publication."""

import argparse
import base64
from collections import deque
from datetime import timedelta
import gzip
import hashlib
import io
import math
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import time
from email.utils import parsedate_to_datetime
from functools import lru_cache
from urllib.parse import urlencode
import zipfile


WORKFLOW = "ci-lean-generation-compile.yml"
CACHE_TOOL = "tools/scripts/worktree/lean_module_cache.py"
SHA = re.compile(r"[0-9a-f]{40}")
DIGEST = re.compile(r"[0-9a-f]{64}")
DISPATCH_INPUT_LIMIT = 65_535
INLINE_RECEIPT_LIMIT = 64 * 1024 * 1024  # Matches the worker decompression limit.
RUN_PAGE_CACHE_LIMIT = 4 * 1024 * 1024


def read(path):
    return json.loads(path.read_bytes())


def positive(value):
    number = int(value)
    if number < 1:
        raise ValueError("expected a positive integer")
    return number


def valid_ids(values, valid):
    return isinstance(values, list) and all(valid(v) for v in values) and len(values) == len(set(values))


def validate_receipts(plan, receipts):
    units = plan["compiler_dag"]["units"]
    if not isinstance(receipts, dict):
        raise ValueError("compiler receipts must be keyed by unit")
    for key, row in receipts.items():
        unit = units.get(key)
        if not unit or not isinstance(row, dict) or any(
                row.get(field) != unit[field] for field in ("key", "asset", "fingerprint", "members", "artifact_kind")):
            raise ValueError(f"receipt does not match planned unit {key}")
        if (type(row.get("bytes")) is not int or row["bytes"] <= 0 or not isinstance(row.get("sha256"), str)
                or not DIGEST.fullmatch(row["sha256"]) or not isinstance(row.get("version"), str)
                or not row["version"]):
            raise ValueError(f"missing compiler artifact identity for {key}")


class ReadyUnits:
    """Select ready batches and resolve their transitive prerequisite receipts."""

    def __init__(self, units, keys, receipts):
        self.units = units
        self.receipts = dict(receipts)
        self.waiting = set(keys) - self.receipts.keys()
        self.successors = {key: [] for key in keys}
        for child in keys:
            for parent in self.units[child]["deps"]:
                if parent in self.successors:
                    self.successors[parent].append(child)

    def take_units(self, unit_size, slots=None):
        selected = self.unit_batch(self.waiting, self.receipts, unit_size, slots)
        self.waiting.difference_update(selected)
        return selected or None

    def unit_batch(self, waiting, receipts, unit_size, slots):
        ready = sorted((key for key in waiting if set(self.units[key]["deps"]).issubset(receipts)),
                       key=lambda key: (-self.units[key]["rank"], key))
        if not ready:
            return []
        # Spread the ready frontier across the runners useful for the remaining work.
        # Independent leaves can share setup, while a narrow frontier can start immediately.
        runners = math.ceil(len(waiting) / unit_size)
        if slots is not None:
            runners = min(runners, slots)
        # Fill triples when possible, and at least half of larger configured batches.
        # Continue an unbranched dependency path up to the full batch size.
        target = min(unit_size, max(3, (unit_size + 1) // 2, math.ceil(len(ready) / runners)))
        selected = []
        available = set(receipts)
        for root in ready:
            key = root
            while True:
                selected.append(key)
                available.add(key)
                children = self.successors[key]
                if len(selected) == unit_size or len(children) != 1:
                    break
                key = children[0]
                if key not in waiting or key in available or not available.issuperset(self.units[key]["deps"]):
                    break
            if len(selected) >= target:
                break
        return selected

    def dependency_receipts(self, keys):
        needed = set(keys)
        frontier = list(needed)
        while frontier:
            parents = set(self.units[frontier.pop()]["deps"]) - needed
            needed.update(parents)
            frontier.extend(parents)
        return {key: self.receipts[key] for key in sorted(needed & self.receipts.keys())}


class Schedule(ReadyUnits):
    def __init__(self, plan, pending, receipts):
        self.units = plan["compiler_dag"]["units"]
        self.plan = plan
        validate_receipts(plan, receipts)
        keys, lanes = pending["units"], pending["lanes"]
        if not valid_ids(keys, lambda k: isinstance(k, str) and k in self.units and DIGEST.fullmatch(k)):
            raise ValueError("unknown or duplicate pending compiler unit")
        if not valid_ids(lanes, lambda n: type(n) is int and 0 <= n < len(plan["lanes"])):
            raise ValueError("unknown or duplicate pending physical lane")
        self.required = set(keys)
        super().__init__(self.units, keys, receipts)
        self.lanes = set(lanes)
        self.finished_lanes = set(range(len(plan["lanes"]))) - self.lanes
        self.lane_units = pending["lane_units"]
        if set(self.lane_units) != {str(n) for n in lanes}:
            raise ValueError("missing or unexpected physical lane dependency list")
        known = set(keys) | self.receipts.keys()
        for dependencies in [self.units[key]["deps"] for key in keys] + list(self.lane_units.values()):
            if not valid_ids(dependencies, lambda key: isinstance(key, str) and key in known):
                raise ValueError("physical plan omits a compiler prerequisite")

        self.lane_receipts = {}
        owners = {n: k for k, row in self.units.items() for n in row["members"]}
        for lane in lanes:
            # Include already assembled pieces too. The worker uses their receipt
            # identities to rediscover any physical splits after an interruption.
            groups = (plan["shards"][group] for group in plan["lanes"][lane])
            self.lane_receipts[str(lane)] = {owners[n] for row in groups for n in row["members"] if n in owners}

    def take_serial_units(self, unit_size, slots):
        # Replay whole normal batches while one worker owns the only ready frontier.
        waiting = self.waiting.copy()
        received = set(self.receipts)
        selected = []
        while waiting and len(selected) < unit_size:
            batch = self.unit_batch(waiting, received, unit_size, slots)
            if not batch or len(selected) + len(batch) > unit_size:
                break
            waiting.difference_update(batch)
            if any(received.issuperset(self.units[k]["deps"]) for k in waiting):
                break  # Another batch can run in parallel at this boundary.
            selected.extend(batch)
            received.update(batch)
            if any(received.issuperset(self.lane_units[str(lane)]) for lane in self.lanes):
                break  # Publish this batch's receipts as soon as a shard can start.
        if not any(len(set(self.units[k]["deps"]).intersection(selected)) > 1 for k in selected):
            return None  # Leave independent branches to the usual scheduler.
        self.waiting.difference_update(selected)
        return selected

    def take(self, unit_size, shard_size, slots=None):
        ready = sorted(n for n in self.lanes if set(self.lane_units[str(n)]).issubset(self.receipts))
        if ready:
            selected = ready[:shard_size]
            self.lanes.difference_update(selected)
            return "shards", selected
        selected = None
        if self.waiting and self.required.difference(self.receipts) == self.waiting:
            selected = self.take_serial_units(unit_size, slots)
        selected = selected or self.take_units(unit_size, slots)
        return ("units", selected) if selected else None

    def assignment_receipts(self, phase, assignment):
        if phase == "shards":
            needed = {key for lane in assignment for key in self.lane_receipts[str(lane)]}
        else:
            needed = set(assignment)
        return self.dependency_receipts(needed)

    def accept(self, phase, assignment, result):
        if phase == "shards":
            if result != {"lanes": assignment} or not valid_ids(result["lanes"], lambda n: type(n) is int):
                raise ValueError("incomplete or unexpected physical shard result")
            self.finished_lanes.update(assignment)
            return
        if not isinstance(result, dict) or set(result) != set(assignment):
            raise ValueError("incomplete or unexpected compiler unit result")
        validate_receipts(self.plan, result)
        self.receipts.update(result)


def run_id(response):
    if not isinstance(response, dict):
        return None
    identifier = response.get("workflow_run_id", response.get("run_id", response.get("id")))
    return identifier if type(identifier) is int and identifier > 0 else None


class DispatchRejected(RuntimeError):
    """GitHub explicitly rejected this POST, so no child was created."""


def http_diagnostic(status, headers):
    parts = [f"HTTP {status}"] if status else []
    for name in ("Retry-After", "X-GitHub-Request-Id"):
        if value := headers.get(name.lower()):
            parts.append(f"{name}: {value}")
    return ", ".join(parts)


class GitHubAPI:
    def __init__(self, repo):
        self.repo = repo

    def api(self, endpoint, *, payload=None, pages=False, page_cache=None, decode_json=False, headers_out=None):
        command = ["gh", "api", "--allow-escape-sequences"]
        saved = None
        if page_cache is not None:
            if pages or payload is not None:
                raise ValueError("only single-page GETs can use conditional requests")
            saved = page_cache.get(endpoint)
            if saved is not None:
                command.extend(["-H", "If-None-Match: " + saved[0]])
        if pages:
            command.extend(["--paginate", "--slurp"])
        # Paginated --slurp output must remain one JSON array.
        include_headers = not pages
        if include_headers:
            command.append("--include")
        if payload is not None:
            command.extend(["--method", "POST", "--input", "-"])
        command.append(f"repos/{self.repo}/{endpoint}")
        data = json.dumps(payload).encode() if payload is not None else None
        for attempt in range(4):
            try:
                result = subprocess.run(command, input=data, capture_output=True, timeout=120)
            except subprocess.TimeoutExpired:
                delay = 2 ** attempt
                if payload is not None or attempt == 3:
                    raise
                time.sleep(delay)
                continue
            body = result.stdout
            headers = {}
            status = ""
            if include_headers and body.startswith(b"HTTP/"):
                header, body = re.split(rb"\r?\n\r?\n", body, maxsplit=1)
                lines = header.decode(errors="replace").splitlines()
                status = lines[0].split()[1]
                for line in lines[1:]:
                    name, _, value = line.partition(":")
                    headers[name.lower()] = value.strip()
            etag = headers.get("etag", "")
            if status == "304":
                # gh exits nonzero for a 304 even with a valid response header.
                if saved is None:
                    raise RuntimeError(f"unexpected HTTP 304 for GitHub {endpoint}")
                if etag and etag.removeprefix("W/") != saved[0].removeprefix("W/"):
                    page_cache.clear()
                    return self.api(endpoint, page_cache=page_cache, decode_json=decode_json, headers_out=headers_out)
                body = saved[1]
            if not result.returncode or status == "304":
                if page_cache is not None and status != "304":
                    page_cache.clear()
                    if status == "200" and re.fullmatch(r'(?:W/)?"[!#-~]*"', etag) and len(body) <= RUN_PAGE_CACHE_LIMIT:
                        page_cache[endpoint] = (etag, body)
                if headers_out is not None:
                    headers_out.clear()
                    headers_out.update(headers)
                if not decode_json:
                    return body
                if not body.strip() and (payload is None or status == "204"):
                    return None
                try:
                    return json.loads(body)
                except ValueError as error:
                    if payload is None:
                        raise
                    diagnostic = ": ".join(filter(None, (http_diagnostic(status, headers), str(error))))
                    raise RuntimeError(f"GitHub {endpoint}: {diagnostic}") from error
            message = result.stderr.decode(errors="replace").strip()
            # Only an actual rejection can authorize a second POST. Paginated GETs
            # omit headers, so they may also use gh's status diagnostic for backoff.
            if not status and payload is None and (match := re.search(r"\bHTTP (\d{3})\b", message)):
                status = match[1]
            diagnostic = ": ".join(filter(None, (http_diagnostic(status, headers), message)))
            forbidden = status == "403"
            limited = status == "429" or (forbidden and (
                headers.get("x-ratelimit-remaining") == "0" or "retry-after" in headers or "rate limit" in message.lower()))
            temporary = status in ("404", "408", "500", "502", "503", "504") or (not status and any(
                reason in message.lower() for reason in ("timed out", "i/o timeout", "connection reset", "unexpected eof", "tls handshake")))
            if attempt == 3 or not (limited or (temporary and payload is None)):
                if payload is not None and status in ("400", "401", "403", "404", "405", "410", "413", "415", "422", "429"):
                    raise DispatchRejected(f"GitHub {endpoint}: {diagnostic}")
                raise RuntimeError(f"GitHub {endpoint}: {diagnostic}")
            delay = 60 * 2 ** attempt if limited else 2 ** attempt
            if limited and (after := headers.get("retry-after")):
                if after.isdecimal():
                    delay = max(1, int(after))
                else:
                    try:
                        delay = max(1, math.ceil(parsedate_to_datetime(after).timestamp() - time.time()))
                    except (ValueError, TypeError, OverflowError):
                        pass
            if limited and headers.get("x-ratelimit-remaining") == "0" and headers.get("x-ratelimit-reset", "").isdigit():
                delay = max(delay, int(headers["x-ratelimit-reset"]) - int(time.time()) + 1)
            if limited:
                print(f"GitHub rate limit for {endpoint}; retry in {delay}s ({diagnostic})", file=sys.stderr, flush=True)
            time.sleep(delay)
        raise AssertionError("unreachable")

    def json(self, endpoint, **options):
        return self.api(endpoint, decode_json=True, **options)


class GitHub(GitHubAPI):
    def __init__(self, source):
        super().__init__(os.environ["GITHUB_REPOSITORY"])
        self.parent = str(positive(os.environ["GITHUB_RUN_ID"]))
        self.attempt = str(positive(os.environ["GITHUB_RUN_ATTEMPT"]))
        self.source = source
        self.path = f"actions/workflows/{WORKFLOW}"
        self.workflow_id = self.json(self.path)["id"]
        self.last_dispatch = 0.0
        self.run_page = {}

    def runs(self, created, *, all_pages=True):
        filters = {"event": "workflow_dispatch", "branch": "dev", "per_page": 100}
        if created:
            filters["created"] = ">=" + created
        endpoint = self.path + "/runs?" + urlencode(filters)
        pages = self.json(endpoint, pages=True) if all_pages else [self.json(endpoint, page_cache=self.run_page)]
        return [run for page in pages for run in page["workflow_runs"]]

    def jobs(self, identifier):
        endpoint = f"actions/runs/{identifier}/attempts/1/jobs?per_page=100"
        jobs = []
        page = 1
        while True:
            target = endpoint if page == 1 else f"{endpoint}&page={page}"
            headers = {}
            jobs.extend(self.json(target, headers_out=headers)["jobs"])
            if 'rel="next"' not in headers.get("link", ""):
                return jobs
            page += 1

    def title(self, batch, phase):
        return f"Compiler release {self.parent}/{self.attempt}/{batch} {phase}"

    def matches(self, row, title):
        return (row.get("workflow_id") == self.workflow_id and row.get("display_title") == title
                and (row.get("actor") or {}).get("login") == "github-actions[bot]"
                and row.get("event") == "workflow_dispatch" and row.get("head_branch") == "dev"
                and (row.get("repository") or {}).get("full_name") == self.repo
                and (row.get("head_repository") or {}).get("full_name") == self.repo)

    def dispatch(self, batch, phase, assignment, receipts):
        inputs = dict(parent_run=self.parent, parent_attempt=self.attempt, source=self.source,
                      batch=str(batch), phase=phase, assignment=json.dumps(assignment, separators=(",", ":")))
        data = json.dumps(receipts, separators=(",", ":"), sort_keys=True).encode()
        payload = dict(ref="dev", inputs=inputs, return_run_details=True)
        if len(data) <= INLINE_RECEIPT_LIMIT:
            inputs["receipts"] = base64.b64encode(gzip.compress(data, mtime=0)).decode()
        if "receipts" not in inputs or len(json.dumps(payload).encode()) > DISPATCH_INPUT_LIMIT:
            inputs.pop("receipts", None)
            digest = hashlib.sha256(data).hexdigest()
            inputs["receipt_digest"] = digest
            if len(json.dumps(payload).encode()) > DISPATCH_INPUT_LIMIT:
                raise ValueError("compiler assignment exceeds the workflow dispatch limit")
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "receipts.json"
                path.write_bytes(data)
                subprocess.run(["node", ".github/actions/lean-cache-shards/run.mjs",
                                "compiler-receipts-put", digest, str(path.resolve())], check=True)
        return self.submit(payload, title=self.title(batch, phase))

    def dispatch_group(self, assignments):
        if not 1 <= len(assignments) <= 256:
            raise ValueError("a compiler matrix requires 1 to 256 batches")
        serials = [batch for batch, _, _, _ in assignments]
        if not valid_ids(serials, lambda n: type(n) is int and n > 0):
            raise ValueError("invalid compiler matrix batch numbers")
        batches, shared = {}, {}
        for batch, phase, values, receipts in assignments:
            if phase not in ("units", "shards") or not values:
                raise ValueError("invalid compiler matrix assignment")
            for key, row in receipts.items():
                if shared.setdefault(key, row) != row:
                    raise ValueError("conflicting compiler receipts for " + key)
            batches[str(batch)] = dict(phase=phase, assignment=values, receipts=sorted(receipts))
        first = serials[0]
        jobs = [{"batch": batch, "phase": phase} for batch, phase, _, _ in assignments]
        inputs = dict(parent_run=self.parent, parent_attempt=self.attempt, source=self.source,
                      batch=str(first), phase="matrix", assignment=json.dumps(jobs, separators=(",", ":")))
        payload = dict(ref="dev", inputs=inputs, return_run_details=True)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "compiler-matrix.json"
            with path.open("w", encoding="ascii") as stream:
                json.dump(dict(batches=batches, receipts=shared), stream, separators=(",", ":"), sort_keys=True)
            if path.stat().st_size <= INLINE_RECEIPT_LIMIT:
                packed = gzip.compress(path.read_bytes(), compresslevel=1, mtime=0)
                if len(packed) <= DISPATCH_INPUT_LIMIT:
                    inputs["bundle"] = base64.b64encode(packed).decode("ascii")
            if "bundle" not in inputs or len(json.dumps(payload).encode()) > DISPATCH_INPUT_LIMIT:
                with path.open("rb") as stream:
                    digest = hashlib.file_digest(stream, "sha256").hexdigest()
                inputs["bundle"] = "sha256:" + digest
                if len(json.dumps(payload).encode()) > DISPATCH_INPUT_LIMIT:
                    raise ValueError("compiler matrix exceeds the workflow dispatch limit")
                subprocess.run(["node", ".github/actions/lean-cache-shards/run.mjs",
                                "compiler-receipts-put", digest, str(path)], check=True)
        return self.submit(payload, title=self.title(first, "matrix"))

    def submit(self, payload, *, title):
        time.sleep(max(0, self.last_dispatch + 1.0 - time.monotonic()))
        self.last_dispatch = time.monotonic()
        since = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 60))
        try:
            identifier = run_id(self.json(self.path + "/dispatches", payload=payload))
            if identifier:
                return identifier
        except DispatchRejected:
            raise
        except (RuntimeError, subprocess.TimeoutExpired, json.JSONDecodeError) as error:
            print(f"Recovering dispatch {title} after {error}", file=sys.stderr, flush=True)
        # A lost response or a successful 204 must not dispatch the assignment a second time.
        for delay in (1, 4, 10, 20, 40):
            time.sleep(delay)
            matches = [row["id"] for row in self.runs(since) if self.matches(row, title)]
            if len(matches) == 1:
                return matches[0]
            if matches:
                raise ValueError("multiple workflow runs match dispatch " + title)
        raise RuntimeError("cannot identify the child run for " + title)

    def result(self, identifier, batch):
        name = f"compiler-result-{self.attempt}-{batch}"
        endpoint = f"actions/runs/{identifier}/artifacts?" + urlencode({"name": name})
        for delay in (0, 2, 4, 8):
            if delay:
                time.sleep(delay)
            artifacts = [a for a in self.json(endpoint)["artifacts"] if a["name"] == name]
            if artifacts:
                break
        if len(artifacts) != 1 or artifacts[0]["expired"]:
            raise ValueError(f"child {identifier} has no unique live result artifact")
        if "workflow_run" in artifacts[0] and artifacts[0]["workflow_run"].get("id") != identifier:
            raise ValueError(f"child {identifier} has no unique result artifact")
        artifact = artifacts[0]
        raw = self.api(f"actions/artifacts/{artifact['id']}/zip")
        if artifact.get("digest") != "sha256:" + hashlib.sha256(raw).hexdigest():
            raise ValueError("child result archive digest differs")
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            if archive.namelist() != ["result.json"]:
                raise ValueError("unexpected child result archive contents")
            return json.loads(archive.read("result.json"))


class CompilerProgress:
    def __init__(self, schedule):
        self.schedule = schedule
        self.totals = (len(schedule.required), len(schedule.plan["lanes"]))
        self.recovered = self.counts()
        self.samples = deque()
        self.started = time.monotonic()
        self.last_log = float("-inf")
        self.lock = threading.Lock()
        self.snapshot = (self.recovered, (0, 0), 0)

    def counts(self):
        return len(self.schedule.required.intersection(self.schedule.receipts)), len(self.schedule.finished_lanes)

    def eta(self, now, counts):
        # Sample at most once per 30 seconds and forget superseded inventory estimates.
        if self.samples and any(a < b for a, b in zip(counts, self.samples[-1][1])):
            self.samples.clear()
        while self.samples and now - self.samples[0][0] > 600:
            self.samples.popleft()
        if not self.samples or now - self.samples[-1][0] >= 30:
            self.samples.append((now, counts))
        if counts == self.totals:
            return "0m"
        start, baseline = self.samples[0]
        estimates = []
        for i, total in enumerate(self.totals):
            if counts[i] == total:
                continue
            delta = counts[i] - baseline[i]
            recent = any(value[i] < counts[i] for when, value in self.samples if now - when <= 300)
            if now - start < 60 or delta <= 0 or not recent:
                return "sampling"
            estimates.append((total - counts[i]) * (now - start) / delta)
        return f"~{math.ceil(max(estimates) / 60)}m at recent unit/lane rates"

    def report(self, active, *, changed=False, final=None):
        counts = self.counts() if changed or final else self.snapshot[0]
        flying = [0, 0]
        for _, phase, values in active.values():
            if phase == "units":
                flying[0] += sum(key not in self.schedule.receipts for key in values)
            else:
                flying[1] += sum(lane not in self.schedule.finished_lanes for lane in values)
        with self.lock:
            if any(a < b for a, b in zip(counts, self.snapshot[0])):
                self.samples.clear()
            self.snapshot = counts, flying, len(active)
            self.emit(changed, final)

    def heartbeat(self, stop):
        # Long API requests and server-requested backoff can block the coordinator.
        # The heartbeat only reads its last local observation.
        while not stop.wait(60):
            with self.lock:
                self.emit(False, None)

    def emit(self, changed, final):
        now = time.monotonic()
        if not changed and not final and now - self.last_log < 60:
            return
        self.last_log = now
        counts, flying, runs = self.snapshot
        elapsed = timedelta(seconds=int(now - self.started))
        eta = "stopped" if final == "failed" else self.eta(now, counts)
        lines = [f"Compiler scheduling {final or 'progress'} | elapsed {elapsed} | scheduling ETA {eta} | "
                 f"active batches {runs} | pinned DAG units {len(self.schedule.units)}"]
        for i, label in enumerate(("Required units", "Physical lanes")):
            total, done = self.totals[i], counts[i]
            fraction = done * 1000 // total if total else 1000
            filled = fraction * 20 // 1000
            bar = "#" * filled + "-" * (20 - filled)
            lines.append(f"{label} [{bar}] {done}/{total} ({fraction / 10:.1f}%) | "
                         f"recovered at start {self.recovered[i]} | in flight {flying[i]} | "
                         f"waiting {total - done - flying[i]}")
        print("\n".join(lines), flush=True)
        if final and os.environ.get("GITHUB_STEP_SUMMARY"):
            with Path(os.environ["GITHUB_STEP_SUMMARY"]).open("a") as summary:
                print("### Compiler scheduling\n\n```text", *lines, "```", sep="\n", file=summary)


def coordinate(github, schedule, maximum, unit_size, shard_size, refresh=None, *, matrix=False):
    active = {}
    progress = CompilerProgress(schedule)
    progress.report(active)
    stop = threading.Event()
    heartbeat = threading.Thread(target=progress.heartbeat, args=(stop,), daemon=True)
    heartbeat.start()
    try:
        if schedule.waiting or schedule.lanes:
            if github is None:
                github = GitHub(schedule.plan["source"])
            dispatch_ready(github, schedule, maximum, unit_size, shard_size, refresh, active, progress, matrix)
    except BaseException:
        progress.report(active, final="failed")
        raise
    else:
        progress.report(active, final="complete")
    finally:
        stop.set()
        heartbeat.join()


def matrix_results(github, identifier, first, batches, row):
    title = github.title(first, "matrix")
    if row is None or not github.matches(row, title):
        row = github.json(f"actions/runs/{identifier}")
    if row.get("id") != identifier or row.get("run_attempt", 1) != 1:
        raise ValueError(f"untrusted compiler workflow run {identifier}")
    if not github.matches(row, title):
        if row.get("status") == "completed":
            raise ValueError(f"untrusted compiler workflow run {identifier}")
        return
    if row.get("status") not in ("in_progress", "completed"):
        return
    jobs = {}
    for job in github.jobs(identifier):
        name = job["name"]
        if not name.startswith("compiler batch "):
            continue
        if name in jobs or job["run_id"] != identifier or job.get("run_attempt", 1) != 1:
            raise ValueError(f"ambiguous or untrusted job {name} in compiler run {identifier}")
        jobs[name] = job
    for batch in batches:
        job = jobs.get(f"compiler batch {batch}")
        if job and job["status"] == "completed":
            yield batch, job["conclusion"]
        elif row["status"] == "completed":
            yield batch, f"missing completed job in {row['conclusion']} matrix"


def single_result(github, identifier, batch, phase, row):
    if row is not None and row.get("status") != "completed":
        return
    title = github.title(batch, phase)
    if row is None or not github.matches(row, title):
        row = github.json(f"actions/runs/{identifier}")
    if row.get("status") != "completed":
        return
    if row.get("id") != identifier or not github.matches(row, title):
        raise ValueError(f"untrusted compiler workflow run {identifier}")
    yield batch, row["conclusion"]


def dispatch_ready(github, schedule, maximum, unit_size, shard_size, refresh, active, progress, matrix):
    # GitHub limits the combined workflow_dispatch input payload to 65,535 characters.
    # Unit keys are 64 hexadecimal characters. Keep room for the pinned source and run IDs.
    unit_size = min(unit_size, 940)
    shard_size = min(shard_size, 4000)
    runs = {}
    failures = {}
    serial = 0
    while schedule.waiting or schedule.lanes or active:
        sent = 0
        # Legacy sources accept one batch per workflow, with a poll every twenty dispatches.
        group_size = 256 if matrix else 1
        while matrix or sent < 20:
            assignments = []
            for _ in range(group_size):
                slots = None if maximum is None else maximum - len(active) - len(assignments)
                if slots is not None and slots <= 0:
                    break
                assignment = schedule.take(unit_size, shard_size, slots)
                if not assignment:
                    break
                phase, values = assignment
                serial += 1
                assignments.append((serial, phase, values, schedule.assignment_receipts(phase, values)))
            if not assignments:
                break
            since = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 60))
            first = assignments[0][0]
            identifier = github.dispatch_group(assignments) if matrix else github.dispatch(*assignments[0])
            if identifier in runs:
                raise ValueError("multiple assignments resolved to the same workflow run")
            runs[identifier] = (since, first, {batch for batch, _, _, _ in assignments})
            for batch, phase, values, _ in assignments:
                active[batch] = (batch, phase, values)
            sent += len(assignments)
            progress.report(active)
            print(f"Dispatched compiler batches {first}–{serial} in run {identifier}", flush=True)
            if len(assignments) < group_size:
                break
        if not active:
            raise ValueError("compiler dependencies do not admit a ready batch")
        if sent and serial == sent:
            progress.report(active, changed=True)
        since = min(start for start, _, _ in runs.values())
        recent = {row["id"]: row for row in github.runs(since, all_pages=len(runs) > 80)}
        completed = False
        failed = []
        for identifier, (_, first, batches) in list(runs.items()):
            row = recent.get(identifier)
            if matrix:
                results = matrix_results(github, identifier, first, batches, row)
            else:
                results = single_result(github, identifier, first, active[first][1], row)
            for batch, conclusion in list(results):
                _, phase, values = active.pop(batch)
                if conclusion == "success":
                    schedule.accept(phase, values, github.result(identifier, batch))
                else:
                    failed.append((identifier, batch, phase, values, conclusion))
                batches.remove(batch)
                completed = True
            if not batches:
                del runs[identifier]
        pending = None
        if failed and refresh:
            phase = "shards" if any(item[2] == "shards" for item in failed) else "units"
            receipts, pending = refresh(phase)
            if receipts is not None:
                validate_receipts(schedule.plan, receipts)
                if matrix:
                    # A listing may lag a successful sibling in the same workflow run.
                    for _, _, kind, values, _ in failed:
                        for key in schedule.assignment_receipts(kind, values).keys() - receipts.keys():
                            schedule.receipts.pop(key, None)
                    schedule.receipts.update(receipts)
                else:
                    schedule.receipts = receipts
                running = {key for _, kind, values in active.values() if kind == "units" for key in values}
                schedule.waiting = schedule.required - schedule.receipts.keys() - running
        for identifier, batch, phase, values, conclusion in failed:
            outstanding = set(values)
            if phase == "units":
                outstanding.difference_update(schedule.receipts)
                schedule.waiting.update(outstanding)
            else:
                if pending is not None:
                    outstanding.intersection_update(pending["lanes"])
                    schedule.finished_lanes.update(set(values) - outstanding)
                schedule.lanes.update(outstanding)
            for value in sorted(outstanding):
                attempts = failures.setdefault((phase, value), [])
                attempts.append(identifier)
                if len(attempts) >= 3:
                    raise RuntimeError(f"compiler {phase} batch {batch} ended {conclusion}; "
                                       f"child runs {attempts}; remaining inputs {sorted(outstanding)}")
            print(f"Compiler run {identifier} ended {conclusion}; "
                  f"{len(outstanding)} of {len(values)} inputs remain", file=sys.stderr, flush=True)
        progress.report(active, changed=completed)
        if not completed and (matrix or sent < 20):
            time.sleep(30)


@lru_cache(maxsize=1)
def compiler_reader():
    import tomllib

    # Resolve the controller's pin even when building an older source.
    profile = Path.cwd() / "release-workflow/Meta/module-plan"
    tool = "http:trureturing-compiler-cache"
    with (profile / "mise.toml").open("rb") as manifest:
        if tomllib.load(manifest)["tools"][tool]["version"] == "0.1.0-alpha.87.pr.417":
            # Only the prior reader delegates receipt and pending work to the source archive.
            subprocess.run(["bash", "release-workflow/.github/scripts/install-release-tools.sh"], check=True)
            return None
    env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
               MISE_CEILING_PATHS=str(profile.parent), MISE_TRUSTED_CONFIG_PATHS=str(profile / "mise.toml"))
    mise = ["mise", "-q", "-C", str(profile)]
    subprocess.run([*mise, "install", tool], env=env, check=True)
    reader = subprocess.check_output([*mise, "which", "--tool", tool, "trureturing-compiler-publication"],
                                     env=env, text=True).strip()
    if not Path(reader).is_absolute():
        raise ValueError("invalid compiler reader path")
    return reader


def cache(operation, plan, output, *options):
    reader = compiler_reader()
    if reader is None:
        subprocess.run([sys.executable, CACHE_TOOL, operation, "--plan", str(plan),
                        "--output", str(output), *map(str, options)], check=True)
        return
    command = [reader, operation, str(plan)]
    if options:
        option, resume = options
        if operation != "compiler-pending-shards" or option != "--resume-plan":
            raise ValueError("unexpected compiler reader options")
        result = json.loads(subprocess.check_output([*command, "--resume"]))
        pending, resumed = result["pending"], result["resume_plan"]
        resume.write_text(json.dumps(resumed, separators=(",", ":")))
        output.write_text(json.dumps(pending, separators=(",", ":")))
    else:
        output.write_bytes(subprocess.check_output(command))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--matrix", action="store_true", help="the pinned source supports compiler matrix assignments")
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--pending", type=Path)
    parser.add_argument("--max-active", type=positive)
    parser.add_argument("--units-per-batch", type=positive, default=3)
    parser.add_argument("--shards-per-batch", type=positive, default=1)
    args = parser.parse_args()
    if args.prepare_only:
        if not args.directory or args.pending:
            parser.error("--prepare-only requires --directory")
        args.directory.mkdir(parents=True, exist_ok=True)
        cache("compiler-pending-shards", args.plan, args.directory / "pending.json",
              "--resume-plan", args.directory / "module-plan.json")
        return
    if args.directory or not args.pending:
        parser.error("dispatch requires --pending")
    plan = read(args.plan)
    source = plan["source"]
    if plan.get("kind") != "compiler" or not SHA.fullmatch(source) or plan["version"] != f"lean-modules-{source}":
        raise ValueError("invalid pinned compiler release")
    with tempfile.TemporaryDirectory() as directory:
        receipts = Path(directory) / "receipts.json"
        pending = read(args.pending)
        prepared_with_receipts = "receipts" in pending
        if not prepared_with_receipts:
            cache("compiler-receipts", args.plan, receipts)
            pending["receipts"] = read(receipts)
        schedule = Schedule(plan, pending, pending.pop("receipts"))

        def refresh(phase):
            pending_path = Path(directory) / "pending.json"
            if phase == "shards" and prepared_with_receipts:
                cache("compiler-pending-shards", args.plan, pending_path,
                      "--resume-plan", Path(directory) / "module-plan.json")
                snapshot = read(pending_path)
                return snapshot.pop("receipts"), snapshot
            cache("compiler-receipts", args.plan, receipts)
            if phase == "units":
                return read(receipts), None
            cache("compiler-pending-shards", args.plan, pending_path)
            return read(receipts), read(pending_path)

        options = {"matrix": True} if args.matrix else {}
        coordinate(None, schedule, args.max_active, args.units_per_batch, args.shards_per_batch, refresh, **options)


if __name__ == "__main__":
    main()
