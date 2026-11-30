"""Install the research workflow's pinned executable and verify the installed bytes."""

import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import stat
import subprocess
import tempfile
import tomllib


ROOT = Path(__file__).resolve().parents[2]
PIN = ROOT / ".config/mise/conf.d/chrono-pr.toml"
POLICY = ROOT / ".github/scripts/chrono-pr-policy.rs"
RUST_VERSION = "1.95.0"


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

    legacy = (ROOT / "tools").resolve()
    for setting in ("MISE_DATA_DIR", "MISE_INSTALLS_DIR"):
        directory = os.environ.get(setting)
        if directory and Path(directory).resolve().is_relative_to(legacy):
            raise SystemExit(f"{setting} selects the legacy tools directory")

    def mise_output(*args):
        return subprocess.check_output([mise, *args], cwd=ROOT, text=True).strip()

    with tempfile.TemporaryDirectory() as temp:
        policy = Path(temp) / "chrono-pr-policy"
        rustc = shutil.which("rustc")
        compiler_env = {**os.environ, "RUSTUP_TOOLCHAIN": RUST_VERSION}
        compiler = [rustc] if rustc else []
        if compiler:
            version = subprocess.run([*compiler, "--version"], env=compiler_env,
                                     capture_output=True, text=True)
            if version.returncode or version.stdout.split()[:2] != ["rustc", RUST_VERSION]:
                compiler = []
        if not compiler:
            compiler = [mise, "exec", "rust@" + RUST_VERSION, "--", "rustc"]
            version = subprocess.check_output([*compiler, "--version"], cwd=ROOT, env=compiler_env, text=True)
            if version.split()[:2] != ["rustc", RUST_VERSION]:
                raise SystemExit(f"mise must provide Rust {RUST_VERSION}")
        subprocess.run([*compiler, "--edition=2021", "--crate-name", "chrono_pr_policy",
                        POLICY, "-o", policy], cwd=ROOT, env=compiler_env, check=True)
        records = json.loads(mise_output("ls", "--current", "--json", "http:chrono-pr"))
        if (len(records) != 1 or records[0]["version"] != tool["version"]
                or Path(records[0]["source"]["path"]).resolve() != PIN):
            raise SystemExit("mise must select the repository's chrono-pr pin")
        destination = Path(records[0]["install_path"])
        if not destination.is_absolute():
            raise SystemExit("mise returned a relative installation directory")
        arguments = [tool["version"], host, asset["url"], asset["checksum"], legacy,
                     destination.parent.parent.resolve(), destination.resolve()]
        subprocess.run([policy, "plan", *arguments], check=True)
        subprocess.run([mise, "install", "http:chrono-pr"], cwd=ROOT, check=True)
        executable = Path(mise_output("which", "chrono-pr"))
        fd = os.open(executable, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        with os.fdopen(fd, "rb") as stream:
            info = os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or not os.access(executable, os.X_OK):
                raise SystemExit("mise must select a regular executable file")
            digest = "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest()
            subprocess.run([policy, "check", *arguments, executable, digest], check=True)
            if not os.path.samestat(info, executable.stat(follow_symlinks=False)):
                raise SystemExit("chrono-pr changed during verification")


if __name__ == "__main__":
    install()
