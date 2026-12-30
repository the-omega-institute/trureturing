"""Exchange whole Lean Report units using protected compiler receipts and Report CI Cache."""

from graphlib import TopologicalSorter
from inspect import signature
from itertools import batched, chain
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from lean_artifact_inventory import PROJECT_BUILD
from lean_generation_plan import digest, file_digest, write
import lean_module_cache
from lean_module_cache import REPORT_READ_ERRORS, checkout_targets as archive_targets
from lean_module_shards import NAME, inspector_publication, pack_shard
from lean_release_index import valid_digest

UNIT_SCHEMA = "lean-report-unit-v1"
CATALOG_SCHEMA = "lean-report-catalog-v1"


def checkout_targets(root, *, kind="compiler", requested=None, restore_only=False, scope_roots=None):
    reader = os.environ.get("TRURETURING_REPORT_TARGETS")
    if not reader:
        return archive_targets(root, kind=kind, requested=requested, restore_only=restore_only, scope_roots=scope_roots)

    from lean_artifact_inventory import Module
    # Git ignores the Inspector sources installed by report-worker prepare.
    manifest = Path(lean_module_cache.__file__).resolve().parents[3] / "runtime-files.txt"
    env = os.environ | {"TRURETURING_CACHE_RUNTIME_HOST": str(root.resolve()),
                        "TRURETURING_CACHE_RUNTIME_FILES": manifest.read_text()}
    compiler = json.loads(subprocess.check_output([reader, "compiler-source-keys"], cwd=root, env=env))
    targets = compiler["targets"]
    reported = utilities = {}
    if kind == "report":
        with tempfile.TemporaryDirectory() as directory:
            request = Path(directory) / "checkout.json"
            write(request, dict(targets=targets, requested=sorted(requested) if requested is not None else None,
                                restore_only=restore_only,
                                scope_roots=sorted(scope_roots) if scope_roots is not None else None))
            result = json.loads(subprocess.check_output([reader, "checkout-report-targets", request], cwd=root))
        targets, reported, utilities = result["targets"], result["reported"], result["utilities"]
        if scope_roots is not None:
            scope_roots.update(result["scope_roots"])
    modules = {}
    for name, row in compiler["modules"].items():
        modules[name] = Module(row["package"], Path(row["source"]), Path(row["build"]),
                               report=name in reported, report_utility=utilities.get(reported.get(name)))
    return modules, targets


def unit_row(key, origin, mathlib, targets, members, *, facts=None):
    from restore_report_progress import _archive_checks, _standalone_facts_reader
    runtime = os.environ.get("TRURETURING_REPORT_UNIT_ROW")
    # Standalone catalog validation accepts positive sizes wider than the reader's u64.
    wide = isinstance(origin, list) and len(origin) == 3 and type(origin[2]) is int and origin[2] >= 2**64
    if runtime or not wide:
        request = [key, origin, mathlib, [(n, targets[n]["key"]) for n in members], facts]
        row = _archive_checks(runtime or _standalone_facts_reader())("report-unit-row", request)
        if not isinstance(row, dict):
            raise ValueError("invalid report unit inputs")
        return row
    members = sorted(members)
    from restore_report_progress import report_fingerprint
    fingerprint = report_fingerprint(mathlib, targets, members)
    identity = [UNIT_SCHEMA, key, origin, fingerprint]
    result = dict(members=members, fingerprint=fingerprint, compiler_receipt=origin)
    if facts is not None:
        if not facts or facts.keys() - set(members) or not all(valid_digest(v) for v in facts.values()):
            raise ValueError("Report fact inputs differ from unit membership")
        identity.append(facts)
        result["facts"] = facts
    return dict(result, id=digest(identity))


def producer_fact_graph(root, targets):
    if "report_facts" not in signature(pack_shard).parameters or not (root / "tools/lean-inspector/cached_roots.py").is_file():
        return {}, {}
    from report_cache_facts import fact_inputs
    return fact_inputs(targets, root=root)


def select_units(compiler, targets, receipts, *, fact_keys=None):
    units = {}
    for key, receipt in receipts.items():
        planned = compiler["compiler_dag"]["units"][key]["members"]
        members = [n for n in planned if "report_inputs" in targets[n]]
        if members:
            origin = [receipt.get("cache_id", key), receipt["sha256"], receipt["bytes"]]
            facts = {n: fact_keys[n] for n in members if n in fact_keys} if fact_keys else {}
            units[key] = unit_row(key, origin, compiler["mathlib"], targets, members, facts=facts or None)
    return units


def _compose_with_runtime(runtime, roots, keys, parents, raw, cache, build, restore_parents, restore_raw):
    """Perform only the local and authenticated operations requested by the publisher."""
    graph = [sorted(roots), {n: sorted(deps) for n, deps in parents.items()}, sorted(raw),
             bool(restore_parents), bool(restore_raw)]
    with subprocess.Popen([runtime, "report-compose-facts"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True, encoding="utf-8") as child:
        try:
            print(json.dumps(graph), file=child.stdin, flush=True)
            for line in child.stdout:
                (op, rows), = json.loads(line).items()
                if op == "ready":
                    child.stdin.close()
                    if child.stdout.read() or child.wait():
                        raise ValueError("incomplete report composition")
                    return set(rows)
                if op == "available":
                    result = {n for n in rows if cache.available(build, n, keys[n])}
                elif op == "compose":
                    result = {n for n in rows if cache.compose(build, n, keys[n], {p: keys[p] for p in parents[n]})}
                elif op in ("parents", "raw"):
                    restore = restore_parents if op == "parents" else restore_raw
                    result = set(restore(set(rows)))
                    raw.update(result)
                else:
                    raise ValueError("unknown report composition operation")
                print(json.dumps(sorted(result)), file=child.stdin, flush=True)
            raise ValueError("missing report composition result")
        finally:
            child.kill()


def compose_unit_facts(root, writes, fact_graph, raw, restore_parents=None, restore_raw=None):
    """Restore complete parent facts or build their raw Report closure once in dependency order."""
    pending = {n for row in writes.values() for n in row.get("facts", {}) if set(row["members"]) <= raw}
    if not pending or not fact_graph:
        return set()
    keys, parents = fact_graph
    cached_roots = inspector_publication("cached_roots")
    build = root / PROJECT_BUILD
    if runtime := os.environ.get("TRURETURING_REPORT_COMPOSER"):
        return _compose_with_runtime(runtime, pending, keys, parents, raw, cached_roots, build, restore_parents,
                                     restore_raw)
    # The previous publisher runtime lacks the composition command.
    needed = {}
    ready = set()
    roots = pending
    while pending:
        ready.update(n for n in pending if cached_roots.available(build, n, keys[n]))
        missing = pending - ready
        if restore_parents and (uncached := missing - roots):
            raw.update(restore_parents(uncached))
            ready.update(n for n in uncached if cached_roots.available(build, n, keys[n]))
        wave = (missing - ready) & parents.keys()
        needed.update((n, parents[n]) for n in wave)
        pending = {d for n in wave for d in parents[n]} - needed.keys() - ready
    if restore_raw and (missing := needed.keys() - raw):
        raw.update(restore_raw(missing))
    for name in TopologicalSorter({n: deps & needed.keys() for n, deps in needed.items()}).static_order():
        if name in raw and parents[name] <= ready:
            inputs = {p: keys[p] for p in parents[name]}
            if cached_roots.compose(build, name, keys[name], inputs):
                ready.add(name)
    return ready


def read_entries(root, bridge, operation, inputs, directory, source=None):
    request = directory / "requested.json"
    write(request, inputs)
    checkpoint = directory / "hits.json"
    checkpoint.unlink(missing_ok=True)
    command = ["node", bridge, operation, str(request), str(directory)]
    if source:
        command.append(source)
    try:
        subprocess.run(command, cwd=root, timeout=120, check=True)
    except (subprocess.TimeoutExpired, subprocess.CalledProcessError):
        if operation == "get-catalog-base" or not checkpoint.is_file():
            raise
    entries = json.loads(checkpoint.read_text())
    if not isinstance(entries, dict) or entries.keys() - set(inputs):
        raise ValueError("unexpected Report cache receipt")
    from restore_report_progress import log_verified_bytes
    log_verified_bytes("catalog" if operation.startswith("get-catalog") else "unit", entries)
    return entries


def write_entries(root, bridge, operation, rows, directory):
    request = directory / "uploads.json"
    receipt = directory / "confirmed.json"
    pending = {row["id"]: row for row in rows}
    confirmed = set()
    for attempt in range(3):
        if attempt:
            time.sleep(2 ** (attempt - 1))
        write(request, list(pending.values()))
        receipt.unlink(missing_ok=True)
        try:
            subprocess.run(["node", bridge, operation, str(request), str(receipt)], cwd=root,
                           timeout=180, check=True)
        except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
            print(f"Report {operation} interrupted: {error}", flush=True)
        if receipt.is_file():
            saved = json.loads(receipt.read_text())
            if not isinstance(saved, list) or not set(saved) <= pending.keys():
                raise ValueError("unexpected Report cache write acknowledgement")
            confirmed.update(saved)
            for key in saved:
                pending.pop(key)
        if not pending:
            break
    return confirmed


def upload_row(identity, source, path, sha, size):
    return dict(id=identity, source=source, path=str(path), sha256=sha, bytes=size, verify_existing=True)


def write_entry(root, bridge, operation, identity, source, path, sha, size, directory):
    row = upload_row(identity, source, path, sha, size)
    return identity in write_entries(root, bridge, operation, [row], directory)


def _unit_request(runtime, operation, units, available, prepared_facts):
    from restore_report_progress import _archive_checks
    rows = []
    for unit in units.values():
        # Defer malformed rows to their original position in the lazy filter.
        if not isinstance(unit, dict):
            rows.append(None)
            continue
        facts = unit.get("facts", {})
        rows.append([unit.get("members"), list(facts) if isinstance(facts, dict) else None])
    return _archive_checks(runtime)(operation, [rows, list(available), list(prepared_facts)])


def backfill_plan(units, available, prepared_facts):
    from restore_report_progress import _standalone_facts_reader
    runtime = os.environ.get("TRURETURING_REPORT_BACKFILL_UNITS") or _standalone_facts_reader()
    result = _unit_request(runtime, "report-backfill-units", units, available, prepared_facts)
    if not isinstance(result, dict):
        raise ValueError("invalid report unit write plan")
    return result


def _write_batches(units, available, prepared_facts, backfill=None):
    if backfill is not None:
        result = backfill["plan"]
    else:
        runtime = os.environ.get("TRURETURING_REPORT_UNIT_WRITES")
        if not units and not runtime:
            return
        from restore_report_progress import _standalone_facts_reader
        result = _unit_request(runtime or _standalone_facts_reader(), "report-unit-writes",
                               units, available, prepared_facts)
    keys = list(units)
    batches = result["batches"] if isinstance(result, dict) else result
    if not isinstance(batches, list):
        raise ValueError("invalid report unit write plan")
    for batch in batches:
        yield tuple(keys[i] for i in batch)
    if isinstance(result, dict):
        # Rust only accepts string names. Replay the uncommitted tail so Python
        # can skip a non-string name or raise at the same row as the old writer.
        start = batches[-1][-1] + 1 if batches else 0
        if not start <= result["error_at"] < len(keys):
            raise ValueError("invalid report unit write plan")
        complete = (key for key in keys[start:] if set(units[key]["members"]) <= available
                    and units[key].get("facts", {}).keys() <= prepared_facts)
        yield from batched(complete, 16)


def save_units(root, bridge, source, modules, units, available, *, prepared_facts=frozenset(), backfill=None):
    confirmed = set()
    for batch in _write_batches(units, available, prepared_facts, backfill):
        with tempfile.TemporaryDirectory(prefix="report-unit-write-") as temporary:
            directory = Path(temporary)
            rows = []
            for key in batch:
                unit = units[key]
                archive = directory / (unit["id"] + ".tar.gz")
                options = {"report_facts": set(unit["facts"])} if "facts" in unit else {}
                packed = pack_shard(root, modules, unit["members"], archive, unit["fingerprint"], kind="report", **options)
                rows.append(upload_row(unit["id"], source, archive, packed["sha256"], packed["bytes"]))
            saved = write_entries(root, bridge, "put-unit", rows, directory)
            confirmed.update(key for key in batch if units[key]["id"] in saved)
    return confirmed


def restore_units(root, bridge, units, modules, wanted, *, addresses=None, projection_receipts=False,
                  trusted_report_cache=False, downloads=None, fact_keys=None):
    from restore_report_progress import install_report_archive, warn
    selected = {}
    selected_names = {}
    for unit in units.values():
        names = wanted.intersection(unit["members"])
        if fact_keys is not None:
            names = {n for n in names if n in fact_keys and unit.get("facts", {}).get(n) == fact_keys[n]}
        if names:
            selected[unit["id"]] = unit
            selected_names[unit["id"]] = names
    if addresses is not None:
        selected = {key: unit for key, unit in selected.items() if key in addresses}
    if not selected:
        return set()
    restored = set()
    with tempfile.TemporaryDirectory(prefix="report-unit-read-") as temporary:
        directory, entries = downloads if downloads is not None else (Path(temporary), {})
        while True:
            # The primary owner serves overlaps first. Try another complete unit only
            # for members the primary could not supply, reusing any earlier download.
            reserved = set(restored)
            batch = {}
            for key in selected:
                if names := selected_names[key] - reserved:
                    batch[key] = names
                    reserved.update(names)
                    selected_names[key].difference_update(names)
            if not batch:
                break
            needed = sorted(batch.keys() - entries.keys())
            if needed:
                operation = "get-unit" if addresses is None else "get-unit-assigned"
                inputs = needed if addresses is None else {key: addresses[key] for key in needed}
                hits = read_entries(root, bridge, operation, inputs, directory)
                entries.update((key, hits.get(key)) for key in needed)
            for key, names in batch.items():
                entry = entries[key]
                if entry is None:
                    continue
                unit = selected[key]
                row = dict(members=unit["members"], artifact_kind="report", sha256=entry["sha256"], bytes=entry["bytes"])
                try:
                    restored.update(install_report_archive(root, directory / (key + ".tar.gz"), row, names, modules,
                                                           root / PROJECT_BUILD, unit["fingerprint"],
                                                           projection_receipts=projection_receipts,
                                                           trusted_report_cache=trusted_report_cache))
                except REPORT_READ_ERRORS as error:
                    warn(f"unit cache {key}", error)
    return restored


def restore_source_shards(root, remote, plan, rows, modules, wanted):
    from restore_report_progress import verified_reports
    selections = {key: hits for key, row in rows.items() if (hits := wanted.intersection(row["members"]))}
    if not selections:
        return set()
    scope = dict(plan, shards={key: rows[key] for key in selections})
    return verified_reports(root, remote, scope, modules, selections, root / PROJECT_BUILD)


def read_catalog(root, bridge, mathlib, *, source=None, for_publication=False):
    identities = [digest([CATALOG_SCHEMA, mathlib])]
    if source is not None:
        identities.insert(0, digest([CATALOG_SCHEMA, mathlib, source]))
    return _read_catalog(root, bridge, mathlib, ([identity] for identity in identities),
                         source=source, for_publication=for_publication)


def _read_catalog(root, bridge, mathlib, requests, *, source, for_publication):
    with tempfile.TemporaryDirectory(prefix="report-unit-catalog-") as temporary:
        directory = Path(temporary)
        operation = "get-catalog-base" if for_publication else "get-catalog"
        for inputs in requests:
            identity, = inputs
            hits = read_entries(root, bridge, operation, inputs, directory, source=source)
            if identity in hits:
                break
        else:
            return None
        catalog = json.loads((directory / (identity + ".tar.gz")).read_bytes())
    if (catalog.get("schema") != CATALOG_SCHEMA or catalog.get("mathlib") != mathlib
            or (source is not None and catalog.get("source") != source)
            or not valid_digest(hits[identity]["sha256"])
            or catalog.get("source") != hits[identity]["source"] or not re.fullmatch("[a-f0-9]{40}", catalog["source"])):
        raise ValueError("Report unit catalog differs from its protected source")
    if not for_publication:
        selected = dict(source=catalog["source"], key_sha256=identity, content_sha256=hits[identity]["sha256"])
        print("Report selected protected catalog " + json.dumps(selected, separators=(",", ":")), flush=True)
    return catalog


def read_historical_catalogs(root, bridge, mathlib, sources):
    """Read immutable origins one payload at a time and share the legacy inventory walk."""
    missing = []
    for source in sources:
        identity = digest([CATALOG_SCHEMA, mathlib, source])
        catalog = _read_catalog(root, bridge, mathlib, ([identity],), source=source, for_publication=True)
        if catalog is None:
            missing.append(source)
        else:
            yield source, catalog
    if not missing:
        return
    identity = digest([CATALOG_SCHEMA, mathlib])
    with tempfile.TemporaryDirectory(prefix="report-unit-catalog-") as temporary:
        directory = Path(temporary)
        request, result = directory / "requested.json", directory / "keys.json"
        write(request, {"id": identity, "sources": missing})
        subprocess.run(["node", bridge, "list-catalog-sources", str(request), str(result)],
                       cwd=root, timeout=120, check=True)
        keys = json.loads(result.read_bytes())
    if not isinstance(keys, dict) or keys.keys() - set(missing):
        raise ValueError("unexpected historical Report catalog keys")
    for source in missing:
        if source in keys:
            catalog = _read_catalog(root, bridge, mathlib, ({identity: keys[source]},),
                                    source=source, for_publication=True)
            if catalog is None:
                raise ValueError("Listed protected catalog unavailable")
            yield source, catalog


def catalog_groups(catalog, *, source=None):
    yield catalog["source"], catalog["units"]
    if source is None:
        for origin, rows in catalog.get("inherited", []):
            if not re.fullmatch("[a-f0-9]{40}", origin):
                raise ValueError("invalid inherited Report catalog source")
            yield origin, rows


def validate_unit(key, unit, mathlib, bound):
    names = unit["members"]
    origin = unit["compiler_receipt"]
    if (not valid_digest(key) or not isinstance(origin, list) or len(origin) != 3
            or not valid_digest(origin[0]) or not valid_digest(origin[1]) or type(origin[2]) is not int
            or origin[2] <= 0 or any(not NAME.fullmatch(n) or not valid_digest(bound[n]["key"]) for n in names)
            or names != sorted(set(names))
            or (unit.get("facts") is not None and
                (not isinstance(unit["facts"], dict) or not unit["facts"] or not unit["facts"].keys() <= set(names)
                 or not all(isinstance(v, str) and valid_digest(v) for v in unit["facts"].values())))
            or unit != unit_row(key, origin, mathlib, bound, names, facts=unit.get("facts"))):
        raise ValueError("Report unit catalog has an invalid compiler receipt or report input")


def merge_catalog(source, mathlib, units, targets, previous, present, fact_keys, planned, *, upgrades=None):
    """Retain a whole live unit only while it adds raw or current fact coverage."""
    native = dict(units)
    keys = {n: targets[n]["key"] for row in units.values() for n in row["members"]}
    catalog = dict(schema=CATALOG_SCHEMA, source=source, mathlib=mathlib, units=native, keys=keys)
    if not previous and not upgrades:
        return catalog
    live = [row for row in units.values() if row["id"] in present]
    covered = {n for row in live for n in row["members"]}
    covered_facts = {n for row in live for n, v in row.get("facts", {}).items() if fact_keys.get(n) == v}
    inherited = []
    previous_keys = previous["keys"] if previous else {}
    old = {n: {"key": val} for n, val in previous_keys.items()}
    carried = ((origin, rows, old) for origin, rows in catalog_groups(previous)) if previous else ()
    confirmed = ((origin, rows, targets) for origin, rows in (upgrades or {}).items())
    for origin, rows, bound in chain(confirmed, carried):
        retained = {}
        for key, row in rows.items():
            names = row["members"]
            if row["id"] not in present or any(n not in targets or targets[n].get("key") != bound[n]["key"] for n in names):
                continue
            facts = {n for n, v in row.get("facts", {}).items() if fact_keys.get(n) == v}
            if covered.issuperset(names) and facts <= covered_facts:
                continue
            validate_unit(key, row, mathlib, bound)
            covered.update(names)
            covered_facts.update(facts)
            keys.update((n, bound[n]["key"]) for n in names)
            # A partial receipt view can omit a current planned unit. Reconstitute
            # its official row only when the pinned plan still owns these members.
            plan = planned.get(key)
            if (origin == source and key not in native and plan is not None
                    and set(names) == {n for n in plan["members"] if "report_inputs" in targets[n]}):
                native[key] = row
            elif native.get(key) != row or origin != source:
                retained[key] = row
        if retained:
            inherited.append([origin, retained])
    if inherited:
        catalog["inherited"] = inherited
    return catalog


def publish_catalog(root, bridge, source, mathlib, units, targets, *, present, fact_keys, planned, state=None, upgrades=None):
    # The protected top-level publisher serializes these updates. An owner can reuse its
    # last confirmed baseline throughout its waves. A new owner reads it once from CI Cache.
    state = {} if state is None else state
    if "catalog" not in state:
        state["catalog"] = read_catalog(root, bridge, mathlib, for_publication=True)
    catalog = merge_catalog(source, mathlib, units, targets, state["catalog"], present, fact_keys, planned, upgrades=upgrades)
    if not catalog["units"] and not catalog.get("inherited"):
        return False
    if catalog == state["catalog"]:
        return True
    with tempfile.TemporaryDirectory(prefix="report-unit-catalog-") as temporary:
        directory = Path(temporary)
        path = directory / "catalog.json"
        write(path, catalog)
        address = [CATALOG_SCHEMA, mathlib, source] if state.get("source_only") else [CATALOG_SCHEMA, mathlib]
        saved = write_entry(root, bridge, "put-catalog", digest(address), source, path,
                            file_digest(path), path.stat().st_size, directory)
    if saved:
        state["catalog"] = catalog
    return saved


def discover_units(root, bridge, mathlib, wanted, targets, *, source=None):
    catalog = read_catalog(root, bridge, mathlib, source=source)
    if catalog is None:
        return {}, set()
    keys = catalog["keys"]
    bound = {n: {"key": key} for n, key in keys.items()}
    requested = {n for n in wanted & keys.keys() if targets[n]["key"] == keys[n]}
    rows = [(key, row) for _, group in catalog_groups(catalog, source=source) for key, row in group.items()
            if requested.intersection(row["members"])]
    full = {n for _, row in rows for n in row["members"]}
    matches = requested & full
    missing = {n for n in full if n not in targets or not targets[n].get("key")}
    local = targets
    if missing:
        _, more = checkout_targets(root, kind="report", requested=sorted(missing), restore_only=True,
                                   scope_roots=missing)
        local = {**targets, **more}
    selected = {}
    for key, unit in rows:
        validate_unit(key, unit, mathlib, bound)
        if all(local.get(n, {}).get("key") == keys[n] for n in unit["members"]):
            # A regrouping or an upgraded facts format can leave two eligible archives
            # for one compiler key. Both retain their immutable unit ID.
            selected[key if key not in selected else unit["id"]] = unit
    return selected, matches
