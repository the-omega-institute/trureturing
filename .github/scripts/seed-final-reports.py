"""Seed a final report lane with verified report facets from the same protected source."""

import argparse
from pathlib import Path
import sys

# The workflow helpers and the pinned source can belong to different commits.
ROOT = Path.cwd()
sys.path.insert(0, str(ROOT / "tools/scripts/worktree"))

import restore_report_progress as reader
from lean_compile_layers import checkout
from lean_generation_index import read


def seed(root, plan, lane, remote):
    source = checkout(root)
    version = remote.version(source)
    if (plan.get("kind") != "report" or plan.get("schema") != reader.SCHEMA
            or plan.get("source") != source or plan.get("version") != version
            or plan.get("compiler_version") != "lean-modules-" + source
            or not 0 <= lane < len(plan["lanes"])):
        raise ValueError("report lane differs from the pinned source or plan")
    wanted = {name for shard in plan["lanes"][lane] for name in plan["shards"][shard]["members"]}
    restored = set()
    try:
        catalog = remote.catalog(version)
        if wanted and catalog and {reader.LAYOUT, reader.OWNER_LAYOUT}.intersection(catalog[1]):
            mathlib, mathlib_version = reader.publication_mathlib(root)
            if (mathlib, mathlib_version) != (plan["mathlib"], plan["mathlib_version"]):
                raise ValueError("final report plan differs from the pinned mathlib")
            modules, targets = reader.checkout_targets(root, kind="report", requested=sorted(wanted))
            if any(not targets[name].get("report_inputs") or targets[name]["key"] != plan["targets"][name]["key"]
                   for name in wanted):
                raise ValueError("final report inputs differ from the pinned checkout")
            reader.restore_version(root, remote, version, reader.protected_tip(remote), mathlib,
                                   modules, targets, wanted, restored)
    except reader.READ_ERRORS as error:
        reader.warn("seed unavailable for final publication", error)
    # The regular worker rechecks each installed facet's trace against the
    # final compiler artifacts before Lake schedules any native extraction.
    print(f"Final report lane {lane}: seeded {len(restored)} of {len(wanted)} facets from {source}", flush=True)
    return restored


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--lane", type=int, required=True)
    args = parser.parse_args()
    seed(ROOT, read(args.plan), args.lane, reader.Remote(ROOT, kind="report"))
