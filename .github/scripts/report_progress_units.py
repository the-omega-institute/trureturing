"""Exchange whole Lean Report units using protected compiler receipts and Report CI Cache."""

import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

from lean_artifact_inventory import PROJECT_BUILD
from lean_generation_plan import digest, file_digest, write
from lean_module_cache import REPORT_READ_ERRORS, checkout_targets, shard_fingerprint
from lean_module_shards import NAME, pack_shard
from lean_release_index import valid_digest

UNIT_SCHEMA = "lean-report-unit-v1"
CATALOG_SCHEMA = "lean-report-catalog-v1"


def unit_row(key, origin, mathlib, targets, members):
    members = sorted(members)
    fingerprint = shard_fingerprint(mathlib, targets, members, "report")
    return dict(id=digest([UNIT_SCHEMA, key, origin, fingerprint]), members=members,
                fingerprint=fingerprint, compiler_receipt=origin)


def select_units(compiler, targets, receipts):
    units = {}
    for key, receipt in receipts.items():
        planned = compiler["compiler_dag"]["units"][key]["members"]
        members = [n for n in planned if "report_inputs" in targets[n]]
        if members:
            origin = [receipt.get("cache_id", key), receipt["sha256"], receipt["bytes"]]
            units[key] = unit_row(key, origin, compiler["mathlib"], targets, members)
    return units


def read_entries(root, bridge, operation, inputs, directory):
    request = directory / "requested.json"
    write(request, inputs)
    checkpoint = directory / "hits.json"
    try:
        subprocess.run(["node", bridge, operation, str(request), str(directory)], cwd=root,
                       timeout=120, check=True)
    except (subprocess.TimeoutExpired, subprocess.CalledProcessError):
        if not checkpoint.is_file():
            raise
    entries = json.loads(checkpoint.read_text())
    if not isinstance(entries, dict) or entries.keys() - set(inputs):
        raise ValueError("unexpected Report cache receipt")
    return entries


def write_entry(root, bridge, operation, identity, source, path, sha, size, directory):
    request = directory / "uploads.json"
    receipt = directory / "confirmed.json"
    for attempt in range(3):
        if attempt:
            time.sleep(2 ** (attempt - 1))
        write(request, [dict(id=identity, source=source, sha256=sha, bytes=size,
                             path=str(path), verify_existing=True)])
        receipt.unlink(missing_ok=True)
        try:
            subprocess.run(["node", bridge, operation, str(request), str(receipt)], cwd=root,
                           timeout=180, check=True)
        except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
            print(f"Report {operation} interrupted: {error}", flush=True)
        if receipt.is_file():
            confirmed = json.loads(receipt.read_text())
            if confirmed == [identity]:
                return True
            if confirmed != []:
                raise ValueError("unexpected Report cache write acknowledgement")
    return False


def save_units(root, bridge, source, modules, units, available):
    confirmed = set()
    with tempfile.TemporaryDirectory(prefix="report-unit-write-") as temporary:
        directory = Path(temporary)
        archive = directory / "unit.tar.gz"
        for key, unit in units.items():
            names = set(unit["members"])
            if names <= available:
                packed = pack_shard(root, modules, names, archive, unit["fingerprint"], kind="report")
                if write_entry(root, bridge, "put-unit", unit["id"], source, archive,
                               packed["sha256"], packed["bytes"], directory):
                    confirmed.add(key)
    return confirmed


def restore_units(root, bridge, units, modules, wanted, *, addresses=None, projection_receipts=False):
    from restore_report_progress import install_report_archive, warn
    selected = {u["id"]: u for u in units.values() if wanted.intersection(u["members"])}
    if addresses is not None:
        selected = {key: unit for key, unit in selected.items() if key in addresses}
    if not selected:
        return set()
    operation = "get-unit" if addresses is None else "get-unit-assigned"
    inputs = sorted(selected) if addresses is None else {key: addresses[key] for key in selected}
    restored = set()
    with tempfile.TemporaryDirectory(prefix="report-unit-read-") as temporary:
        directory = Path(temporary)
        entries = read_entries(root, bridge, operation, inputs, directory)
        for key, entry in entries.items():
            unit = selected[key]
            names = wanted.intersection(unit["members"])
            row = dict(members=unit["members"], artifact_kind="report", sha256=entry["sha256"], bytes=entry["bytes"])
            try:
                restored.update(install_report_archive(root, directory / (key + ".tar.gz"), row, names, modules,
                                                       root / PROJECT_BUILD, unit["fingerprint"],
                                                       projection_receipts=projection_receipts))
            except REPORT_READ_ERRORS as error:
                warn(f"unit cache {key}", error)
    return restored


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


def discover_units(root, bridge, mathlib, wanted, targets):
    identity = digest([CATALOG_SCHEMA, mathlib])
    with tempfile.TemporaryDirectory(prefix="report-unit-catalog-") as temporary:
        directory = Path(temporary)
        hits = read_entries(root, bridge, "get-catalog", [identity], directory)
        if identity not in hits:
            return {}, set()
        catalog = json.loads((directory / (identity + ".tar.gz")).read_bytes())
        if (catalog.get("schema") != CATALOG_SCHEMA or catalog.get("mathlib") != mathlib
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
                    or names != sorted(set(names)) or unit != unit_row(key, origin, mathlib, bound, names)):
                raise ValueError("Report unit catalog has an invalid compiler receipt or report input")
            if all(local.get(n, {}).get("key") == keys[n] for n in names):
                selected[key] = unit
        return selected, matches
