"""Bind compiler publication to the exact index consumed by the verifier."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys


def index_digest(remote, version, index):
    from lean_module_remote import INDEX, json_body

    digest = hashlib.sha256(json_body(index)).hexdigest()
    _, assets = remote.catalog(version)
    if assets[INDEX]["digest"] != "sha256:" + digest:
        raise ValueError("compiler index serialization differs from the read asset")
    return digest


def restore(remote, version, targets, *, staged):
    from lean_module_cache import inventory, restore_published

    if not targets:
        raise ValueError("exact compiler verification requires at least one target")
    index = remote.staged_index(version) if staged else remote.published(version)
    if index is None:
        raise ValueError("exact compiler index is unavailable")
    digest = index_digest(remote, version, index)
    stats = restore_published(remote.root, index, targets, remote, remote.root / inventory.PROJECT_BUILD,
                              "compiler", exact=True)
    print(json.dumps(stats), flush=True)
    if stats["restored"] != stats["requested"]:
        raise ValueError("exact compiler restore is incomplete")
    return digest


def promote(remote, version, verified_digest, workflow_source):
    from lean_module_remote import publisher
    from report_backlog import SHA, first_parents, pin

    publisher("compiler")
    if not re.fullmatch(r"[0-9a-f]{64}", verified_digest) or not SHA.fullmatch(workflow_source):
        raise ValueError("invalid verified compiler digest or workflow source")
    index = remote.staged_index(version)
    if index is None or index_digest(remote, version, index) != verified_digest:
        raise ValueError("staged compiler index differs from the exact verifier")
    source = index["source"]
    ref = remote.api(f"git/ref/tags/{version}")
    if (ref["ref"] != f"refs/tags/{version}" or ref["object"]["type"] != "commit"
            or ref["object"]["sha"] != source):
        raise ValueError("compiler Release tag differs from the verified source")
    first_parents(pin.protected_tip("dev"), source)

    if source == workflow_source:
        remote.promote(version)
        if remote.current() != source:
            raise ValueError("compiler publication marker differs after promotion")
        return "published"

    if remote.current() is None:
        raise ValueError("historical compiler publication requires a rolling marker")
    if remote.confirmed(index["shards"]).keys() != index["shards"].keys():
        raise ValueError("verified compiler index references an unavailable shard")
    remote.present(index)
    remote.clear_indexed_labels(index, local_only=True)
    remote.record_promotion(index)
    if remote.published(version) != index:
        raise ValueError("historical compiler publication differs after readback")
    return "published-exact"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    fetch = commands.add_parser("restore")
    fetch.add_argument("--version", required=True)
    fetch.add_argument("--targets-file", type=Path, required=True)
    fetch.add_argument("--staged", action="store_true")
    publish = commands.add_parser("promote")
    publish.add_argument("--version", required=True)
    publish.add_argument("--index-sha256", required=True)
    args = parser.parse_args()

    root = Path(os.environ["GITHUB_WORKSPACE"])
    sys.path.insert(0, str(root / "tools/scripts/worktree"))
    from lean_module_remote import Remote

    remote = Remote(root)
    if args.command == "restore":
        digest = restore(remote, args.version, args.targets_file.read_text().split(), staged=args.staged)
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            print(f"index_sha256={digest}", file=output)
    else:
        status = promote(remote, args.version, args.index_sha256, os.environ["GITHUB_WORKFLOW_SHA"])
        print(json.dumps({"version": args.version, "status": status}), flush=True)


if __name__ == "__main__":
    main()
