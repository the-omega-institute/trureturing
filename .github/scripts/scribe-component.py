#!/usr/bin/env python3
"""Run the host's Markdown entry with the explicitly pinned Scribe sources."""

import fcntl
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def run() -> None:
    root = Path(__file__).resolve().parents[2]
    revision = (root / "Meta/scribe-revision").read_text().strip()
    if len(revision) != 40 or any(c not in "0123456789abcdef" for c in revision):
        raise ValueError("Meta/scribe-revision must contain a full Git commit")
    cache = root / "build/scribe-component"
    cache.mkdir(parents=True, exist_ok=True)
    component = cache / revision
    with (cache / (revision + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not component.exists():
            with TemporaryDirectory(dir=cache) as staging:
                checkout = Path(staging) / "source"
                subprocess.run(["git", "init", "--quiet", str(checkout)], check=True)
                git = ["git", "-C", str(checkout)]
                subprocess.run([*git, "fetch", "--quiet", "--depth=1",
                                "https://github.com/the-omega-institute/trureturing-harness-scribe.git",
                                revision], check=True)
                subprocess.run([*git, "checkout", "--quiet", "--detach", revision], check=True)
                checkout.rename(component)
        subprocess.run(["git", "-C", str(component), "diff", "--quiet", revision, "--"], check=True)
        status = subprocess.run(["bash", str(component / "tools/scripts/scribe.sh"), "emit"], cwd=root)
        raise SystemExit(status.returncode)


if __name__ == "__main__":
    run()
