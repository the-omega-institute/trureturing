"""Install the research workflow's pinned executable and check previously installed bytes."""

import hashlib
from pathlib import Path
import platform
import shutil
import subprocess
import tomllib


ROOT = Path(__file__).resolve().parents[2]
PIN = ROOT / ".config/mise/conf.d/chrono-pr.toml"


def install():
    mise = shutil.which("mise")
    if not mise:
        return
    systems = {"Darwin": "macos", "Linux": "linux"}
    architectures = {"arm64": "arm64", "aarch64": "arm64", "x86_64": "x64"}
    host = f"{systems.get(platform.system())}-{architectures.get(platform.machine())}"
    with PIN.open("rb") as stream:
        tool = tomllib.load(stream)["tools"]["http:chrono-pr"]
    asset = tool["platforms"].get(host)
    if asset is None:
        return
    subprocess.run([mise, "install", "http:chrono-pr"], cwd=ROOT, check=True)
    executable = subprocess.check_output([mise, "which", "chrono-pr"], cwd=ROOT, text=True).strip()
    with Path(executable).open("rb") as stream:
        observed = "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest()
    if observed != asset["checksum"]:
        raise SystemExit(f"chrono-pr at {executable} has digest {observed}, expected {asset['checksum']}")


if __name__ == "__main__":
    install()
