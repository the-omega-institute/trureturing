"""Check a staged compiler index against the immutable plan without writing assets."""

import argparse
import os
from pathlib import Path
import sys


class StagedIndexCheck:
    def __init__(self, remote, index):
        self.remote = remote
        self.index = index
        self.complete = False

    def staged_index(self, version):
        if version != self.index["version"]:
            raise ValueError("staged compiler version differs from the requested version")
        return self.index

    def stage_index(self, index):
        shards = index["shards"]
        unconfirmed = shards.keys() - self.remote.confirmed(shards).keys()
        for name in sorted(unconfirmed):
            row = shards[name]
            catalog = self.remote.catalog(row["version"])
            if catalog and row["asset"] in catalog[1]:
                raise ValueError(f"compiler shard conflicts with the staged index: {row['asset']}")
        self.complete = not unconfirmed


def check_staged(remote, plan):
    from lean_module_cache import finish

    if plan.get("kind") != "compiler":
        raise ValueError("expected a compiler publication plan")
    staged = remote.staged_index(plan["version"])
    if staged is None:
        return False
    check = StagedIndexCheck(remote, staged)
    finish(plan, check, stage_only=True)
    return check.complete


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, required=True)
    args = parser.parse_args()
    root = Path(os.environ["GITHUB_WORKSPACE"])
    sys.path.insert(0, str(root / "tools/scripts/worktree"))
    from lean_generation_index import read
    from lean_module_remote import Remote

    complete = check_staged(Remote(root), read(args.plan))
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"staged_complete={str(complete).lower()}", file=output)


if __name__ == "__main__":
    main()
