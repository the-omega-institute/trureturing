#!/usr/bin/env python3
"""Run the host's Markdown entry with the explicitly pinned Scribe sources."""

import argparse
import fcntl
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def run() -> None:
    root = Path(__file__).resolve().parents[2]
    modes = {"emit": "Meta/scribe-revision", "release": "Meta/scribe-resource-revision"}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=modes, nargs="?", default="emit")
    mode = parser.parse_args().mode
    revision = (root / modes[mode]).read_text().strip()
    if len(revision) != 40 or any(c not in "0123456789abcdef" for c in revision):
        raise ValueError(f"{modes[mode]} must contain a full Git commit")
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
        if mode == "emit":
            status = subprocess.run(["bash", str(component / "tools/scripts/scribe.sh"), "emit"], cwd=root)
            raise SystemExit(status.returncode)

        project = component / "tools/StrataLint.Scribe/StrataLint.Scribe.csproj"
        subprocess.run(["dotnet", "restore", project, "--locked-mode"], cwd=component, check=True)
        subprocess.run(["dotnet", "build", project, "--no-restore", "-c", "Release"], cwd=component, check=True)
        cli = ["dotnet", str(project.parent / "bin/Release/net10.0/StrataLint.Scribe.dll"), "resources"]
        output = root / "Generated/scribe-release"
        if output.is_symlink() or output.is_file():
            output.unlink()
        elif output.exists():
            shutil.rmtree(output)
        for args, failure in [(["release", "--out", output], "ReleaseFailed"),
                              (["verify-release", "--dir", output], "VerificationFailed")]:
            result = subprocess.run([*cli, *args], cwd=root)
            if result.returncode:
                print(f"SCRIBE_RELEASE {failure}", file=sys.stderr)
                raise SystemExit(result.returncode)
        print(f"SCRIBE_RELEASE verified {output}")


if __name__ == "__main__":
    run()
