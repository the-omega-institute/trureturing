"""Read the first-parent history of protected dev."""

import os
import re
import subprocess
import tempfile
import time


PREFIX = "lean-modules-"
SHA = re.compile(r"[0-9a-f]{40}")


def first_parents(tip, marker, *, api, deadline=None):
    """Walk protected dev in newest-first order, up to the exclusive lower bound."""
    if not SHA.fullmatch(tip):
        raise ValueError("invalid protected dev tip")
    if tip == marker:
        return []
    def timeout(cap):
        if deadline is None:
            return cap
        left = deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError("first-parent lookup timed out")
        return min(cap, left)

    depth = []
    if marker:
        comparison = api(f"compare/{marker}...{tip}?per_page=1")
        ahead = comparison["ahead_by"]
        if comparison["merge_base_commit"]["sha"] != marker or type(ahead) is not int or ahead < 1:
            raise ValueError("source_commit must be on the first-parent history of protected dev")
        # The total number of commits ahead bounds the length of the walk.
        depth = [f"--depth={ahead + 1}"]
    url = f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}.git"
    with tempfile.TemporaryDirectory(dir=os.environ.get("RUNNER_TEMP")) as history:
        subprocess.run(["git", "init", "--bare", "--quiet", history], check=True, timeout=timeout(30))
        subprocess.run(
            ["git", "-C", history, "fetch", "--quiet", "--no-tags", "--filter=tree:0", *depth, url, tip],
            check=True, timeout=timeout(300),
        )
        commits = subprocess.check_output(["git", "-C", history, "rev-list", "--first-parent", tip],
                                          text=True, timeout=timeout(60)).splitlines()
    if marker:
        if marker not in commits:
            raise ValueError("source_commit must be on the first-parent history of protected dev")
        return commits[:commits.index(marker)]
    return commits
