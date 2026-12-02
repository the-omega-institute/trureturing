"""Exchange whole Lean Report units using protected compiler receipts and Report CI Cache."""

from graphlib import TopologicalSorter
from inspect import signature
from itertools import batched
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

from lean_artifact_inventory import PROJECT_BUILD
from lean_generation_plan import digest, file_digest, write
from lean_module_cache import REPORT_READ_ERRORS, checkout_targets, shard_fingerprint
from lean_module_shards import NAME, inspector_publication, pack_shard
from lean_release_index import valid_digest

UNIT_SCHEMA = "lean-report-unit-v1"
CATALOG_SCHEMA = "lean-report-catalog-v1"


def unit_row(key, origin, mathlib, targets, members, *, facts=None):
    members = sorted(members)
    fingerprint = shard_fingerprint(mathlib, targets, members, "report")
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


def compose_unit_facts(root, writes, fact_graph, raw, restore_parents=None, restore_raw=None):
    """Restore complete parent facts or build their raw Report closure once in dependency order."""
    pending = {n for row in writes.values() for n in row.get("facts", {}) if set(row["members"]) <= raw}
    if not pending or not fact_graph:
        return set()
    keys, parents = fact_graph
    cached_roots = inspector_publication("cached_roots")
    build = root / PROJECT_BUILD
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
        if not checkpoint.is_file():
            raise
    entries = json.loads(checkpoint.read_text())
    if not isinstance(entries, dict) or entries.keys() - set(inputs):
        raise ValueError("unexpected Report cache receipt")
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


def save_units(root, bridge, source, modules, units, available, *, prepared_facts=frozenset()):
    confirmed = set()
    complete = (key for key, unit in units.items()
                if set(unit["members"]) <= available and unit.get("facts", {}).keys() <= prepared_facts)
    for batch in batched(complete, 16):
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
                  trusted_report_cache=False, downloads=None):
    from restore_report_progress import install_report_archive, warn
    selected = {u["id"]: u for u in units.values() if wanted.intersection(u["members"])}
    if addresses is not None:
        selected = {key: unit for key, unit in selected.items() if key in addresses}
    if not selected:
        return set()
    restored = set()
    with tempfile.TemporaryDirectory(prefix="report-unit-read-") as temporary:
        directory, entries = downloads if downloads is not None else (Path(temporary), {})
        needed = sorted(selected.keys() - entries.keys())
        if needed:
            operation = "get-unit" if addresses is None else "get-unit-assigned"
            inputs = needed if addresses is None else {key: addresses[key] for key in needed}
            hits = read_entries(root, bridge, operation, inputs, directory)
            entries.update((key, hits.get(key)) for key in needed)
        for key, unit in selected.items():
            entry = entries[key]
            if entry is None:
                continue
            names = wanted.intersection(unit["members"])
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


def publish_catalog(root, bridge, source, mathlib, units, targets):
    if not units:
        return False
    keys = {n: targets[n]["key"] for row in units.values() for n in row["members"]}
    catalog = dict(schema=CATALOG_SCHEMA, source=source, mathlib=mathlib, units=units, keys=keys)
    with tempfile.TemporaryDirectory(prefix="report-unit-catalog-") as temporary:
        directory = Path(temporary)
        path = directory / "catalog.json"
        write(path, catalog)
        return write_entry(root, bridge, "put-catalog", digest([CATALOG_SCHEMA, mathlib]), source, path,
                           file_digest(path), path.stat().st_size, directory)


def discover_units(root, bridge, mathlib, wanted, targets, *, source=None):
    identity = digest([CATALOG_SCHEMA, mathlib])
    with tempfile.TemporaryDirectory(prefix="report-unit-catalog-") as temporary:
        directory = Path(temporary)
        hits = read_entries(root, bridge, "get-catalog", [identity], directory, source=source)
        if identity not in hits:
            return {}, set()
        catalog = json.loads((directory / (identity + ".tar.gz")).read_bytes())
        if (catalog.get("schema") != CATALOG_SCHEMA or catalog.get("mathlib") != mathlib
                or (source is not None and catalog.get("source") != source)
                or catalog.get("source") != hits[identity]["source"] or not re.fullmatch("[a-f0-9]{40}", catalog["source"])):
            raise ValueError("Report unit catalog differs from its protected source")
        keys = catalog["keys"]
        bound = {n: {"key": key} for n, key in keys.items()}
        matches = {n for n in wanted & keys.keys() if targets[n]["key"] == keys[n]}
        rows = {key: unit for key, unit in catalog["units"].items() if matches.intersection(unit["members"])}
        full = {n for unit in rows.values() for n in unit["members"]}
        missing = {n for n in full if n not in targets or not targets[n].get("key")}
        local = targets
        if missing:
            _, more = checkout_targets(root, kind="report", requested=sorted(missing), restore_only=True,
                                       scope_roots=missing)
            local = {**targets, **more}
        selected = {}
        for key, unit in rows.items():
            names = unit["members"]
            origin = unit["compiler_receipt"]
            if (not valid_digest(key) or not isinstance(origin, list) or len(origin) != 3
                    or not valid_digest(origin[0]) or not valid_digest(origin[1]) or type(origin[2]) is not int
                    or origin[2] <= 0 or any(not NAME.fullmatch(n) or not valid_digest(keys[n]) for n in names)
                    or names != sorted(set(names))
                    or (unit.get("facts") is not None and
                        (not isinstance(unit["facts"], dict) or not unit["facts"] or not unit["facts"].keys() <= set(names)
                         or not all(isinstance(v, str) and valid_digest(v) for v in unit["facts"].values())))
                    or unit != unit_row(key, origin, mathlib, bound, names, facts=unit.get("facts"))):
                raise ValueError("Report unit catalog has an invalid compiler receipt or report input")
            if all(local.get(n, {}).get("key") == keys[n] for n in names):
                selected[key] = unit
        return selected, matches
