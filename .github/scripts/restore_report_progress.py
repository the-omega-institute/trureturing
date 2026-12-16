"""Restore exact report inputs from the protected publisher's in-progress Releases."""

import argparse
import atexit
from contextlib import nullcontext
from functools import cache
from http.client import HTTPException
from inspect import signature
from itertools import islice
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
from threading import Lock
import time
import zlib
import zipfile


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))

from lean_artifact_inventory import PROJECT_BUILD, import_closure
from lean_cache import publication_mathlib
from lean_cache_release import remaining
import lean_module_cache as transport
from lean_module_cache import (
    REPORT_READ_ERRORS, SCHEMA, checkout_targets, restore as restore_scoped,
    shard_fingerprint, validate_report_pair,
)
from lean_module_remote import TAG, Remote
import lean_module_shards
from lean_module_shards import MANIFEST, NAME, has_unsafe_parent, prefixes, report_paths, restore_shard
from lean_release_index import valid_digest
from report_backlog import OWNER_LAYOUT, PREFIX, REPORT_TAG, first_parents


PROGRESS_SCHEMA = "report-progress-v1"
LAYOUT = PROGRESS_SCHEMA + ".json"
MAX_VERSIONS = 5
READ_SECONDS = 120
# These keywords are present in pins that support independently verified reports.
HAS_REPORT_CANDIDATES = "report_candidates" in signature(transport.restore_artifacts).parameters
HAS_TRUSTED_REPORT_CACHE = "trusted_report_cache" in signature(restore_shard).parameters
HAS_PROJECTION_RECEIPTS = "projection_receipts" in signature(restore_shard).parameters
READ_ERRORS = REPORT_READ_ERRORS + (AttributeError, HTTPException, IndexError, RuntimeError, zlib.error)


def warn(context, error):
    print(f"Early report {context}: {type(error).__name__}: {str(error)[:300]!r}", file=sys.stderr)


def protected_tip(remote):
    branch = remote.api("branches/dev")
    tip = branch["commit"]["sha"]
    if (branch["name"] != "dev" or branch["protected"] is not True or not isinstance(tip, str)
            or not TAG.fullmatch(remote.version(tip))):
        raise ValueError("invalid protected dev branch")
    return tip


def versions(remote, tip, lineage):
    marker = remote.marker_source()
    if tip == marker:
        return
    refs = remote.api("git/matching-refs/tags/" + PREFIX)
    by_source = {}
    for ref in refs:
        name = ref["ref"].removeprefix("refs/tags/")
        tag = REPORT_TAG.fullmatch(name)
        if tag and ref["object"].get("type") == "commit" and ref["object"].get("sha") == tag[1]:
            by_source[tag[1]] = name
    if not by_source.keys() - {marker}:
        return
    # A newer verified report can coexist with an older unfinished Release.
    # The legacy branch bounds the history of the incremental publisher.
    deadline = time.monotonic() + remaining(remote.deadline)
    history = first_parents(tip, marker, api=remote.api, deadline=deadline)
    lineage.update(history)
    for source in reversed(history):
        if source in by_source and not remote.index_accepted(by_source[source]):
            yield by_source[source]


def check_tag(remote, version, source):
    ref = remote.api("git/ref/tags/" + version)
    if (ref["ref"] != "refs/tags/" + version or ref["object"]["type"] != "commit"
            or ref["object"]["sha"] != source):
        raise ValueError("early report tag differs from its source")


def matching_groups(layout, source, mathlib, wanted, targets):
    if (not isinstance(layout, dict) or layout.get("schema") != PROGRESS_SCHEMA
            or layout.get("source") != source or not isinstance(layout.get("groups"), dict)):
        raise ValueError("invalid early report layout")
    if layout.get("mathlib") != mathlib:
        return {}, {}

    shards, selections, selected = {}, {}, set()
    for group, row in layout["groups"].items():
        members = row["members"]
        if not isinstance(members, dict) or not members:
            raise ValueError("invalid early report members")
        matches = {name for name in wanted & members.keys() if targets[name]["key"] == members[name]}
        if not matches:
            continue
        if not all(NAME.fullmatch(name) and valid_digest(key) for name, key in members.items()):
            raise ValueError("invalid early report input map")
        member_targets = {name: {"key": key} for name, key in members.items()}
        fingerprint = report_fingerprint(mathlib, member_targets, members)
        asset = f"early-report-{fingerprint}.tar.gz"
        if row["fingerprint"] != fingerprint or row["asset"] != asset:
            raise ValueError("early report fingerprint or asset differs from its input map")
        if matches & selected:
            raise ValueError("a requested report belongs to multiple early shards")
        shards[group] = dict(asset=asset, key=asset, artifact_kind="report",
                             fingerprint=fingerprint, members=sorted(members))
        selections[group] = matches
        selected.update(matches)
    return shards, selections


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


def report_fingerprint(mathlib, targets, members):
    if runtime := os.environ.get("TRURETURING_REPORT_FINGERPRINT"):
        request = [mathlib, [(name, targets[name]["key"]) for name in members]]
        result = _archive_checks(runtime)("report-fingerprint", request)
        if not isinstance(result, str) or not valid_digest(result):
            raise ValueError("invalid report fingerprint inputs")
        return result
    return shard_fingerprint(mathlib, targets, members, kind="report")


def report_candidates(remote, plan):
    """Select addresses from one catalog per Release, without opening any asset."""
    version = plan["version"]
    source = TAG.fullmatch(version)[1]
    check_tag(remote, version, source)
    wanted = {row["asset"]: group for group, row in plan["shards"].items()}
    candidates = []
    for tag, assets in remote.candidates(plan):
        names = wanted.keys() & assets.keys()
        if names and tag != version:
            try:
                check_tag(remote, tag, source)
            except READ_ERRORS as error:
                warn(tag, error)
                continue
        for name in names:
            asset = assets[name]
            candidates.append((wanted[name], tag, asset.get("state"), asset.get("size"), asset.get("digest")))
    return {group: dict(plan["shards"][group], version=tag, bytes=size, sha256=digest)
            for group, (tag, size, digest) in _report_addresses(candidates).items()}


def _report_addresses(candidates):
    if candidates and (runtime := os.environ.get("TRURETURING_REPORT_ARCHIVE")):
        return _archive_checks(runtime)("candidates", candidates)
    rows, conflicts = {}, set()
    for group, tag, state, size, digest in candidates:
        if (state != "uploaded" or type(size) is not int or size < 75
                or not isinstance(digest, str) or not digest.startswith("sha256:")
                or not valid_digest(digest[7:])):
            continue
        previous = rows.setdefault(group, (tag, size, digest[7:]))
        if previous[1:] != (size, digest[7:]):
            conflicts.add(group)
    for group in conflicts:
        del rows[group]
        warn(group, ValueError("conflicting early report addresses"))
    return rows


def _verify_report_source(root, archive, name, module):
    """Retain the Inspector's source and provenance checks independently of Lake traces."""
    if runtime := os.environ.get("TRURETURING_REPORT_SOURCE"):
        request = [str(root.absolute()), str(archive.absolute()), name, module.source.as_posix(), module.report_utility]
        if _archive_checks(runtime)("report-source", request) is not True:
            raise ValueError("report differs from its current source, obligation or production origin")
        return
    public = lean_module_shards.inspector_publication()
    source = root / module.source
    if source.is_symlink() or has_unsafe_parent(root, module.source) or not source.is_file():
        raise ValueError("unsafe report source")
    try:
        with tempfile.TemporaryDirectory() as directory:
            report = public.unpack(archive, directory, ("", ".materials.zip", ".provenance.json"))
            rows = public.validate_rows(report, public.member(report, ".materials.zip"))
            if (len(rows) != 1 or rows[0]["module"] != name or rows[0]["source_path"] != module.source.as_posix()
                    or rows[0]["source_sha256"] != "sha256:" + public.digest(source)):
                raise ValueError("report differs from the current module or source")
            lean_module_shards.check_report_utility(root, name, rows[0], module, public)
            public.validate_origin(report, rows)
    except zipfile.BadZipFile as error:
        raise ValueError("invalid report ZIP") from error


def _report_traces(runtime, root, stage, selected, destination, trusted, hash_reader):
    check = _archive_checks(runtime)
    plan = check("report-traces", [str(stage.absolute()), str(destination.absolute()), sorted(selected), trusted])
    if plan is None:
        raise ValueError("invalid Lake report trace or hash")
    hashes, local, invalid = plan
    if not trusted and hashes.keys() != selected.keys():
        raise ValueError("incomplete Lake report trace plan")
    if os.environ.get("TRURETURING_REPORT_HASH_STREAM") == runtime:
        for name in hashes:
            _verify_report_source(root, stage / report_paths(name)[0], name, selected[name])
        request = [str(root.absolute()), str(stage.absolute()), str(destination.absolute()), hashes, local, invalid]
        bad = check("report-hash-stream", request)
        if not isinstance(bad, list):
            raise ValueError("artifact differs from its Lake trace")
        return bad
    request = dict(files=[], traces=[], localTraces=[str((destination / report_paths(n)[2]).absolute()) for n in local])
    for name in sorted(hashes):
        archive, _, trace = report_paths(name)
        _verify_report_source(root, stage / archive, name, selected[name])
        request["files"].append(str((stage / archive).absolute()))
        request["traces"].append(str((stage / trace).absolute()))
    readings = []
    if hashes or local:
        readings = hash_reader(request) if hash_reader else lean_module_shards.read_artifact_hashes(root, request)
    bad = check("report-readings", [hashes, local, invalid, readings])
    if bad is None:
        raise ValueError("artifact differs from its Lake trace")
    return bad


def _install_staged_reports(root, stage, selected, grouped, destination, trusted, hash_reader):
    """Apply checkout-specific trace and conflict checks to already authenticated files."""
    shards = lean_module_shards
    native = os.environ.get("TRURETURING_REPORT_TRACE")
    if native:
        bad_traces = _report_traces(native, root, stage, selected, destination, trusted, hash_reader)
    elif not trusted:
        invalid = shards.verify_backend_hashes(root, stage, selected, grouped, destination=destination,
                                               reports_only=True, hash_reader=hash_reader)
    else:
        traces = []
        for name in selected:
            relative = report_paths(name)[2]
            live = destination / relative
            if (not has_unsafe_parent(destination, relative) and not live.is_symlink() and live.is_file()
                    and live.read_bytes() != (stage / relative).read_bytes()):
                traces.append(live)
        invalid = set()
        if traces:
            request = dict(files=[], traces=[], localTraces=[str(path.absolute()) for path in traces])
            statuses = hash_reader(request) if hash_reader else shards.read_artifact_hashes(root, request)
            invalid = {path for path, status in zip(traces, statuses, strict=True) if status != "valid"}
    if runtime := native or os.environ.get("TRURETURING_REPORT_CONFLICTS"):
        if not native:
            bad_traces = []
            for name in selected:
                relative = report_paths(name)[2]
                live = destination / relative
                if (not has_unsafe_parent(destination, relative) and not live.is_symlink() and live.is_file()
                        and (live in invalid or not shards.traces_match(live, stage / relative))):
                    bad_traces.append(name)
        inventory = {n: sorted(map(str, paths)) for n, paths in grouped.items()}
        request = [str(destination.absolute()), str(stage.absolute()), inventory, bad_traces]
        if os.environ.get("TRURETURING_REPORT_INSTALL") == runtime:
            restored = _archive_checks(runtime)("report-install", request)
            if not isinstance(restored, list) or any(not isinstance(n, str) or n not in inventory for n in restored):
                raise ValueError("invalid report installation")
            return set(restored)
        result = _archive_checks(runtime)("report-conflicts", request)
        if result is None:
            raise ValueError("invalid local report workspace")
        restored, install = result
        shards.install_scoped(destination, stage, set(map(Path, install)), None)
        return set(restored)
    install, restored = set(), set()
    for name, paths in grouped.items():
        missing = set()
        conflict = False
        for relative in paths:
            live = destination / relative
            if live.is_symlink() or has_unsafe_parent(destination, relative):
                raise ValueError("unsafe local report artifact")
            if not live.exists():
                missing.add(relative)
            elif not live.is_file():
                conflict = True
            elif relative.suffix == ".trace":
                conflict |= live in invalid or not shards.traces_match(live, stage / relative)
            else:
                conflict |= shards.archive_sha(live, None) != shards.archive_sha(stage / relative, None)
        if not conflict:
            install.update(missing)
            restored.add(name)
    shards.install_scoped(destination, stage, install, None)
    return restored


def install_report_archive(root, archive, row, members, modules, destination, fingerprint, *,
                           projection_receipts=False, hash_reader=None, trusted_report_cache=False, candidates=()):
    if row.get("artifact_kind") == "report" and (runtime := os.environ.get("TRURETURING_REPORT_SHARD")):
        wanted = set(members)
        if not wanted <= modules.keys() or any(not modules[n].report for n in wanted):
            raise ValueError("requested report is outside the checkout")
        if destination.is_symlink() or destination.parent.is_symlink():
            raise ValueError("unsafe report destination")
        destination.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
            stage = Path(temporary) / "verified"
            request = [str(archive.absolute()), row["bytes"], row["sha256"], fingerprint,
                       sorted(row["members"]), sorted(wanted), str(stage.absolute())]
            native = os.environ.get("TRURETURING_REPORT_PROJECTIONS") == runtime
            check = _archive_checks(runtime)
            if candidates:
                if not native or trusted_report_cache:
                    raise ValueError("projection candidates require authenticated report shards")
                result = check("report-projection-shard", [request, sorted(candidates)])
            else:
                result = check("report-shard", request)
            if "error" in result or result["members"].keys() != wanted.difference(candidates):
                raise ValueError("invalid report shard")
            grouped = {n: set(map(Path, paths)) for n, paths in result["members"].items()}
            selected = {n: modules[n] for n in grouped}
            restored = set()
            if selected:
                restored = _install_staged_reports(root, stage, selected, grouped, destination,
                                                   trusted_report_cache and HAS_TRUSTED_REPORT_CACHE, hash_reader)
            proofs = result["proofs"] if projection_receipts else {}
            if native and (candidates or proofs):
                evidence = [str(stage.absolute()), str(destination.absolute()), sorted(candidates), proofs]
                if check("report-projections", evidence) is not True:
                    raise ValueError("cannot stage report projection evidence")
            elif proofs and HAS_PROJECTION_RECEIPTS:
                lean_module_shards.stage_report_candidates(stage, destination, set(), proofs)
            return restored
    # pack_shard binds its canonical input fingerprint in the gzip FNAME.
    if runtime := os.environ.get("TRURETURING_REPORT_ARCHIVE"):
        matches = _archive_checks(runtime)("fingerprint", [str(archive.absolute()), fingerprint])
    else:
        with archive.open("rb") as payload:
            header = payload.read(75)
        matches = header[:4] == b"\x1f\x8b\x08\x08" and header[10:] == fingerprint.encode("ascii") + b"\x00"
    if matches is not True:
        raise ValueError("embedded report fingerprint differs from its input map")
    options = {"projection_receipts": True} if projection_receipts and HAS_PROJECTION_RECEIPTS else {}
    if trusted_report_cache and HAS_TRUSTED_REPORT_CACHE:
        options["trusted_report_cache"] = True
    if hash_reader is not None:
        options["hash_reader"] = hash_reader
    return restore_shard(archive, row, members, modules, destination, root=root, kind="report", **options)


def verified_reports(root, remote, plan, modules, members_by_group, destination=None, *, verified_shard=None,
                     projection_receipts=False):
    """Verify each physical tag and its archive. A publisher retry can discard the installed copies."""
    restored = set()
    for group, row in report_candidates(remote, plan).items():
        try:
            with tempfile.TemporaryDirectory() as directory:
                archive = Path(directory) / "report.tar.gz"
                remote.download(row, archive)
                fingerprint = plan["shards"][group]["fingerprint"]
                members = members_by_group[group]
                installed = install_report_archive(root, archive, row, members, modules,
                                                   destination or Path(directory) / "check", fingerprint,
                                                   projection_receipts=projection_receipts)
                restored.update(installed)
                if verified_shard and set(installed) == set(row["members"]):
                    verified_shard(group, archive, row, installed)
        except READ_ERRORS as error:
            warn(f"shard {row['asset']}", error)
    return restored


def _owner_plan(layout, mathlib, targets, wanted):
    if runtime := os.environ.get("TRURETURING_REPORT_OWNERS"):
        current = {name: targets[name]["key"] for name in wanted if name in targets}
        request = [mathlib, layout["mathlib_version"], layout["groups"], current]
        plan = _archive_checks(runtime)("report-owners", request)
        if plan is None:
            raise ValueError("invalid canonical report member inputs")
        keys, requested, expected = plan
        return keys, set(requested), set(expected)
    # The physical compiler can split a planned owner at a namespace boundary.
    # Its canonical key identifies the owner; the archived manifest binds the
    # exact subset. Recompute its fingerprint with every published member key.
    keys, owners = {}, {}
    for owner, group in layout["groups"].items():
        if not NAME.fullmatch(owner):
            raise ValueError("invalid report owner")
        for n, key in group["members"].items():
            if n in keys or not NAME.fullmatch(n) or not valid_digest(key):
                raise ValueError("invalid canonical report member inputs")
            keys[n] = key
            owners[n] = owner
    requested = {n for n in wanted & keys.keys() if targets[n]["key"] == keys[n]}
    expected = set()
    for n in requested:
        for owner in (owners[n], *prefixes(n)):
            # The pinned compiler accepts both historical commit keys and tag keys.
            expected.update((f'{layout["mathlib_version"]}-{owner}.tar.gz-report',
                             f"{mathlib}-{owner}.tar.gz-report", f"{mathlib}-{owner}-report"))
    return keys, requested, expected


def restore_owner_reports(root, remote, version, layout, source, mathlib, modules, targets, wanted, restored,
                          *, destination=None, verified_shard=None, projection_receipts=False):
    if (layout.get("schema") != PROGRESS_SCHEMA or layout.get("layout_kind") != "compiler-owners"
            or layout.get("source") != source or layout.get("mathlib") != mathlib):
        return
    keys, requested, expected = _owner_plan(layout, mathlib, targets, wanted)
    if not requested:
        return
    check_tag(remote, version, source)
    plan = dict(kind="report", version=version, source_only=True)
    candidates = []
    for tag, assets in remote.candidates(plan):
        overlap = expected & assets.keys()
        if overlap and tag != version:
            check_tag(remote, tag, source)
        for name in overlap:
            asset = assets[name]
            candidates.append((name, tag, asset.get("state"), asset.get("size"), asset.get("digest")))
    for name, (tag, size, digest) in sorted(_report_addresses(candidates).items()):
        try:
            with tempfile.TemporaryDirectory() as directory:
                archive = Path(directory) / "report.tar.gz"
                row = dict(key=name, asset=name, artifact_kind="report", version=tag, sha256=digest, bytes=size)
                remote.download(row, archive)
                if runtime := os.environ.get("TRURETURING_REPORT_CONFLICTS"):
                    members = _archive_checks(runtime)("report-members", str(archive.absolute()))
                else:
                    with tarfile.open(archive, "r|gz") as bundle:
                        entry = bundle.next()
                        if not entry or entry.name != MANIFEST or not entry.isfile() or not 0 < entry.size <= 128 * 1024**2:
                            raise ValueError("invalid canonical report member manifest")
                        manifest = json.load(bundle.extractfile(entry))
                    members = sorted(manifest) if isinstance(manifest, dict) else None
                if not members or not set(members) <= keys.keys():
                    raise ValueError("canonical report members are outside the pinned layout")
                selected = requested.intersection(members) - restored
                if not selected:
                    continue
                fingerprint = report_fingerprint(mathlib, {n: {"key": keys[n]} for n in members}, members)
                descriptor = dict(row, members=members, fingerprint=fingerprint)
                hits = install_report_archive(root, archive, descriptor, selected, modules,
                                              destination or root / PROJECT_BUILD, fingerprint,
                                              projection_receipts=projection_receipts)
                restored.update(hits)
                if verified_shard and hits == set(members):
                    verified_shard(name, archive, descriptor, hits)
        except READ_ERRORS as error:
            warn(name, error)


def restore_version(root, remote, version, tip, mathlib, modules, targets, wanted, restored, *, lineage=None,
                    projection_receipts=False):
    layout = remote.publication_layout(version, LAYOUT)
    owners = remote.publication_layout(version, OWNER_LAYOUT)
    source = TAG.fullmatch(version)[1]
    shards, selections = matching_groups(layout, source, mathlib, wanted, targets) if layout else ({}, {})
    if not shards and not owners:
        return False
    if source != tip and (lineage is None or source not in lineage):
        deadline = time.monotonic() + remaining(remote.deadline)
        ancestors = first_parents(tip, source, api=remote.api, deadline=deadline)
        if lineage is not None:
            lineage.update(ancestors)
            lineage.add(source)
    plan = dict(kind="report", version=version, mathlib=mathlib, shards=shards, source_only=True)
    prior = len(restored)
    if owners:
        restore_owner_reports(root, remote, version, owners, source, mathlib, modules, targets, wanted, restored,
                              projection_receipts=projection_receipts)
    if shards:
        restored.update(verified_reports(root, remote, plan, modules, selections, root / PROJECT_BUILD,
                                         projection_receipts=projection_receipts))
    return len(restored) > prior


def local_report_present(destination, name):
    paths = report_paths(name)
    return (not has_unsafe_parent(destination, paths[0])
            and all((destination / path).is_file() and not (destination / path).is_symlink() for path in paths))


def log_verified_bytes(family, entries):
    # A bridge receipt exists only after the complete blob passed size and SHA-256 checks.
    sizes = [row["bytes"] for row in entries.values() if isinstance(row, dict)
             and type(row.get("bytes")) is int and row["bytes"] > 0 and valid_digest(row.get("sha256"))]
    summary = dict(family=family, blobs=len(sizes), bytes=sum(sizes))
    print("Report cache verified bytes " + json.dumps(summary, separators=(",", ":")), flush=True)


def restore_actions(root, mathlib, modules, targets, wanted, bridge, *, on_verified=None,
                    addresses=None, projection_receipts=False, trusted_report_cache=False):
    hits = set()
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        keys = {targets[name]["key"]: name for name in wanted}
        if not all(valid_digest(key) for key in keys):
            raise ValueError("invalid report input key for Actions Cache")
        request = directory / "requested.json"
        operation = "get" if addresses is None else "get-assigned"
        inputs = sorted(keys) if addresses is None else {key: addresses[name] for key, name in keys.items()}
        request.write_text(json.dumps(inputs))
        checkpoint = directory / "hits.json"
        try:
            subprocess.run(["node", bridge, operation, str(request), str(directory)],
                           cwd=root, timeout=READ_SECONDS, check=True)
        except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
            if not checkpoint.is_file():
                raise
            warn("Actions Cache lookup interrupted", error)
        entries = json.loads(checkpoint.read_text())
        log_verified_bytes("legacy-facet", entries)
        reader = getattr(lean_module_shards, "artifact_hash_reader", None)
        if os.environ.get("TRURETURING_REPORT_HASH_STREAM") and os.environ.get("TRURETURING_REPORT_SHARD"):
            reader = None
        session = reader(root) if reader and len(entries) > 1 and not (trusted_report_cache and HAS_TRUSTED_REPORT_CACHE) else nullcontext()
        with session as hash_reader:
            for key, entry in entries.items():
                try:
                    name = keys[key]
                    fingerprint = report_fingerprint(mathlib, targets, [name])
                    row = dict(members=[name], artifact_kind="report", sha256=entry["sha256"], bytes=entry["bytes"])
                    installed = install_report_archive(root, directory / (key + ".tar.gz"), row, [name], modules,
                                                       root / PROJECT_BUILD, fingerprint,
                                                       projection_receipts=projection_receipts, hash_reader=hash_reader,
                                                       trusted_report_cache=trusted_report_cache)
                    hits.update(installed)
                    if on_verified:
                        on_verified(installed)
                except READ_ERRORS as error:
                    warn(f"Actions Cache input {key}", error)
    return hits


def restore_pr_reports(root, bridge, mathlib, modules, targets, roots, reports, present, destination, result):
    """Use protected subtree results as cut points and restore raw rows only for remaining work."""
    from report_cache_facts import fact_inputs, restore_frontiers
    from report_progress_units import discover_units, restore_units
    try:
        units, _ = discover_units(root, bridge, mathlib, reports, targets)
    except READ_ERRORS as error:
        warn("unit catalog lookup unavailable", error)
        units = {}
    restored = set()
    facts = {"schema": "lean-report-fact-selection-v1", "keys": {}, "rows": {}}
    material_owners = set()
    visited = reports
    covered = set()
    named_reads = set()
    with tempfile.TemporaryDirectory(prefix="pr-report-units-") as temporary:
        downloads = Path(temporary), {}
        def install(candidates, names, **selection):
            if not names:
                return set()
            try:
                return restore_units(root, bridge, candidates, modules, names, projection_receipts=True,
                                     trusted_report_cache=True, downloads=downloads, **selection)
            except READ_ERRORS as error:
                warn("unit lookup unavailable", error)
                return set()

        if destination and any(u.get("facts") for u in units.values()):
            cached = lean_module_shards.inspector_publication("cached_roots")
            keys, parents = fact_inputs(targets, root=root)
            advertised = {n: address for u in units.values() for n, address in u.get("facts", {}).items()
                          if keys.get(n) == address and n in reports}
            def fetch(names):
                hits = {}
                available = install(units, names & advertised.keys(), fact_keys=advertised)
                restored.update(available)
                for name in sorted(available):
                    content = cached.read(root / PROJECT_BUILD, name, advertised[name])
                    if content is None:
                        continue
                    rows = content["facts"]
                    for module, row in rows.items():
                        sha = row["origin"]["report_sha256"]
                        if facts["rows"].setdefault(module, sha) != sha:
                            raise ValueError("incompatible protected Report facts for " + module)
                    material_owners.update(cached.named_materials(rows, []))
                    facts["keys"][name] = advertised[name]
                    hits[name] = rows.keys()
                return hits
            visited, covered = restore_frontiers(roots, reports, parents, fetch)
        # A restored fact covers inherited declarations. Explicitly referenced types
        # still use their owner's original ZIP. One downloaded unit can serve multiple waves.
        named_reads = material_owners & reports
        remaining = (visited | named_reads) - restored - present
        remaining = {n for n in remaining if targets[n].get("key")}
        restored.update(install(units, remaining))
        if missing := remaining - restored:
            restored.update(restore_actions(root, mathlib, modules, targets, missing, bridge,
                                            projection_receipts=True, trusted_report_cache=True))
    if destination:
        # Publish after the whole lookup, so an interrupted action cannot leave partial trust.
        target = Path(destination)
        with tempfile.NamedTemporaryFile(mode="w", dir=target.parent, delete=False) as stream:
            json.dump(facts, stream, separators=(",", ":"))
        Path(stream.name).replace(target)
        if facts["keys"] and (outputs := os.environ.get("GITHUB_OUTPUT")):
            with Path(outputs).open("a") as output:
                print(f"facts-manifest={target}", file=output)
    result.update(report_roots=len(roots), fact_hits=len(facts["keys"]), fact_covered=len(covered & reports),
                  report_frontier=len(visited), named_material_owners=len(named_reads),
                  requested=len(reports), already_present=len(present), restored=len(restored - present),
                  actions_cache_restored=len(restored - present), missed=len(reports - present - restored - covered))
    if restored:
        result.update(actions_cache_module_names=sorted(restored), restored_module_names=sorted(restored))
    return result


def restore_artifacts(root, modules, targets, index, names, remote, destination, kind, **options):
    runtime = os.environ.get("TRURETURING_REPORT_INDEX")
    if (kind != "report" or not runtime or not index or runtime != os.environ.get("TRURETURING_REPORT_SHARD")
            or options.keys() - {"restored", "report_candidates"} or not hasattr(transport, "downloaded_shards")):
        return transport.restore_artifacts(root, modules, targets, index, names, remote, destination, kind, **options)
    if index["schema"] != SCHEMA or index.get("kind") not in (None, "report"):
        raise ValueError("unexpected report publication schema")
    restored = options.get("restored")
    if restored is None:
        restored = set()
    capture = options.get("report_candidates", False)
    rows = {}
    for name in names:
        published = index["targets"].get(name)
        previous = None if published is None else [published["key"], published["shard"], "report_inputs" in published]
        rows[name] = [targets.get(name, {}).get("key"), previous]
    plan = _archive_checks(runtime)("report-index", [index.get("kind") == "report", capture, rows])
    if plan is None:
        raise ValueError("invalid published report selection")
    selected, candidates, reasons = plan
    for name, reason in reasons.items():
        transport.observe_restore(kind, name, reason)
    if not selected:
        return restored
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
        for group, members, row, archive, source, size, download_ns in transport.downloaded_shards(
                index, dict(selected), kind, remote, temporary):
            staged = set(members).intersection(candidates)
            started = time.monotonic_ns()
            try:
                if staged and os.environ.get("TRURETURING_REPORT_PROJECTIONS") != runtime:
                    # A mismatched projection is evidence only, never an exact cache hit.
                    added = restore_shard(archive, row, members, modules, destination, root=root, kind=kind,
                                          report_candidates=staged, projection_receipts=True)
                elif row.get("artifact_kind") == "report":
                    added = install_report_archive(root, archive, row, members, modules, destination,
                                                   row["fingerprint"], projection_receipts=capture, candidates=staged)
                else:
                    added = restore_shard(archive, row, members, modules, destination, root=root, kind=kind)
            except REPORT_READ_ERRORS:
                for name in members:
                    transport.observe_restore(kind, name, "restore-failed")
                transport.observe_transfer(kind, group, members, source, size, download_ns,
                                           time.monotonic_ns() - started, "failed")
                raise
            transport.observe_transfer(kind, group, members, source, size, download_ns,
                                       time.monotonic_ns() - started, "completed")
            archive.unlink(missing_ok=True)
            for name in members:
                status = "candidate-staged" if name in staged else "installed" if name in added else "conflict"
                transport.observe_restore(kind, name, status)
            restored.update(added - staged)
    return restored


def promoted_reports(root, mathlib, modules, targets, wanted, restored, *, report_candidates=False):
    deadline = time.monotonic() + READ_SECONDS
    compiler = Remote(root, deadline)
    reports = Remote(root, deadline, kind="report")
    index = reports.latest()
    if index is not None and index["mathlib"] == mathlib:
        paired = compiler.published(index["compiler_version"])
        if not paired:
            raise ValueError("promoted reports lack their published compiler")
        validate_report_pair(index, paired)
        options = {"report_candidates": True} if report_candidates and HAS_REPORT_CANDIDATES else {}
        restore_artifacts(root, modules, targets, index, wanted, reports, root / PROJECT_BUILD, "report",
                          restored=restored, **options)
    missing = wanted - restored
    if missing:
        latest = compiler.latest()
        if latest and index is None and latest.get("combined_report_version"):
            latest = compiler.published(latest["combined_report_version"])
        if latest and latest.get("kind") is None and latest["mathlib"] == mathlib:
            restore_artifacts(root, modules, targets, latest, missing, compiler, root / PROJECT_BUILD, "report",
                              restored=restored)


def restore_compilers(root, requested, lake_seed):
    """Install the pinned compiler facets and PR Lake seeds used by scoped checks."""
    if not requested:
        return {"requested": 0, "compiler_restored": 0}
    remote = Remote(root)
    index = remote.latest()
    if not index:
        return {"compiler_restored": 0}
    if index.get("kind") is None:
        # Old combined indexes explicitly advertise report candidates with report_inputs.
        # Keep their compiler keys and physical descriptors for the pinned scoped restore.
        index = dict(index, targets={n: {k: v for k, v in row.items() if k != "report_inputs"}
                                     for n, row in index["targets"].items()})
    # The scoped PR seed mode also computes supporting report dependencies.
    # Other compiler-only reads can use the compiler checkout directly.
    stats = restore_scoped(root, index, requested, remote, root / PROJECT_BUILD,
                           kind=None if lake_seed else "compiler", lake_seed=lake_seed)
    return {k: v for k, v in stats.items() if k not in ("restored", "reports_requested", "reports_restored")}


def restore(root, requested, *, with_published=False, actions_only=False, report_members=None):
    result = dict(requested=0, already_present=0, restored=0, missed=0, versions=[],
                  actions_cache_restored=0, release_restored=0)
    if not requested:
        return result
    restored = set()
    try:
        roots = set(requested)
        # The PR planner already used the Inspector's import and utility selection.
        # It also selected unrelated compiler programs, which have no Report obligation.
        inputs = requested if report_members is None else sorted(report_members)
        modules, targets = checkout_targets(root, kind="report", requested=inputs, restore_only=True,
                                            scope_roots=roots if report_members is None else None)
        graph = {name: row["deps"] for name, row in targets.items()}
        scope = (import_closure(graph, roots & targets.keys()) if report_members is None
                 else report_members & targets.keys())
        reports = {name for name in scope if modules[name].report}
        present = {name for name in reports if local_report_present(root / PROJECT_BUILD, name)}
        result.update(requested=len(reports), already_present=len(present))
        wanted = {name for name in reports - present if targets[name]["key"]}
        direct = os.environ.get("STRATALINT_SCOPED_REPORT_DRIVER", "direct") == "direct"
        if report_members is not None and actions_only and (bridge := os.environ.get("LEAN_REPORT_CACHE_BRIDGE")):
            mathlib, _ = publication_mathlib(root)
            destination = os.environ.get("STRATALINT_REPORT_FACT_SELECTION") if direct else None
            return restore_pr_reports(root, bridge, mathlib, modules, targets, roots, reports, present,
                                      destination, result)
        if wanted:
            mathlib, _ = publication_mathlib(root)
            if bridge := os.environ.get("LEAN_REPORT_CACHE_BRIDGE"):
                try:
                    try:
                        from report_progress_units import discover_units, restore_units
                        units, matching = discover_units(root, bridge, mathlib, wanted, targets)
                        restored.update(restore_units(root, bridge, units, modules, matching, projection_receipts=direct))
                    except READ_ERRORS as error:
                        warn("unit cache lookup unavailable", error)
                    if missing := wanted - restored:
                        restored.update(restore_actions(root, mathlib, modules, targets, missing, bridge,
                                                        projection_receipts=direct))
                    result["actions_cache_restored"] = len(restored)
                    if restored:
                        result["actions_cache_module_names"] = sorted(restored)
                except READ_ERRORS as error:
                    warn("Actions Cache lookup unavailable", error)
                wanted.difference_update(restored)
            if wanted and with_published:
                try:
                    promoted_reports(root, mathlib, modules, targets, wanted, restored, report_candidates=direct)
                except READ_ERRORS as error:
                    warn("promoted reports unavailable", error)
                wanted.difference_update(restored)
        if wanted and not actions_only:
            remote = Remote(root, time.monotonic() + READ_SECONDS, kind="report")
            tip = protected_tip(remote)
            lineage = {tip}
            for version in islice(versions(remote, tip, lineage), MAX_VERSIONS):
                try:
                    if restore_version(root, remote, version, tip, mathlib, modules, targets, wanted, restored,
                                       lineage=lineage, projection_receipts=direct):
                        result["versions"].append(version)
                except READ_ERRORS as error:
                    warn(version, error)
                wanted.difference_update(restored)
                if not wanted:
                    break
    except READ_ERRORS as error:
        warn("lookup unavailable", error)
    result["restored"] = len(restored)
    result["release_restored"] = len(restored) - result["actions_cache_restored"]
    result["missed"] = result["requested"] - result["already_present"] - result["restored"]
    if restored:
        result["restored_module_names"] = sorted(restored)
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--targets-file", type=Path)
    selection.add_argument("--report-selection", type=Path)
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument("--with-published", action="store_true")
    sources.add_argument("--actions-only", action="store_true")
    parser.add_argument("--compilers-only", action="store_true")
    parser.add_argument("--lake-seed", action="store_true")
    args = parser.parse_args(argv)
    if args.report_selection:
        if not args.actions_only or args.compilers_only:
            parser.error("--report-selection requires a PR Report cache restore")
        selection = json.loads(args.report_selection.read_bytes())
        roots, members = selection["roots"], selection["members"]
        if (not isinstance(roots, list) or not isinstance(members, list)
                or any(not isinstance(n, str) or not NAME.fullmatch(n) for n in [*roots, *members])
                or not set(roots) <= set(members)):
            raise ValueError("invalid PR Report selection")
        print(json.dumps(restore(ROOT, roots, actions_only=True, report_members=set(members)), separators=(",", ":")))
        return
    targets = args.targets_file.read_text().split()
    stats = (restore_compilers(ROOT, targets, args.lake_seed) if args.compilers_only
             else restore(ROOT, targets, with_published=args.with_published, actions_only=args.actions_only))
    print(json.dumps(stats, separators=(",", ":")))


if __name__ == "__main__":
    main()
