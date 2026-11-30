"""Exercise the native install decision with real paths in a private temporary tree."""

import hashlib
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import tomllib


def check_policy(binary, pin):
    host = {"Darwin": "macos-arm64", "Linux": "linux-x64"}[platform.system()]
    with pin.open("rb") as stream:
        tool = tomllib.load(stream)["tools"]["http:chrono-pr"]
    asset = tool["platforms"][host]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        installs = root / "installs"
        legacy = root / "tools"
        installed = installs / "http-chrono-pr" / tool["version"]
        executable = installed / "chrono-pr"
        installed.mkdir(parents=True)
        legacy.mkdir()
        executable.write_bytes(b"fixture executable")
        digest = "sha256:" + hashlib.sha256(executable.read_bytes()).hexdigest()
        arguments = dict(version=tool["version"], platform=host, source=asset["url"],
                         expected=digest, legacy=legacy, installs=installs, directory=installed)

        def check(mode, status, *rest, **overrides):
            result = subprocess.run([binary, mode, *(arguments | overrides).values(), *rest],
                                    capture_output=True, text=True)
            if result.returncode != status:
                raise AssertionError(f"{mode}, {overrides}, {rest}: exit {result.returncode}, {result.stderr}")

        check("plan", 0)
        check("plan", 1, source="unrecognized release")
        check("plan", 1, platform="unrecognized platform")
        check("plan", 1, legacy=installs)
        check("plan", 1, directory=root / "different")
        check("check", 0, executable, digest)
        check("check", 1, executable, "sha256:" + "0" * 64)
        outside = root / "another-regular-file"
        executable.rename(outside)
        executable.symlink_to(outside)
        check("check", 1, executable, digest)


if __name__ == "__main__":
    check_policy(Path(sys.argv[1]).resolve(),
                 Path(__file__).resolve().parents[2] / ".config/mise/conf.d/chrono-pr.toml")
