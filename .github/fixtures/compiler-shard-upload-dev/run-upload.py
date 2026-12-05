import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tomllib
from urllib.request import urlopen

work = Path.cwd()
fixture = Path(__file__).with_name("replay-upload.py")
temporary = Path(os.environ["RUNNER_TEMP"]) / "upload-controls"
temporary.mkdir(exist_ok=True)
index_source = "ad653c9183be609d7bd58c80280216b288550a80"
archive = "compiler-shard-ee1c5f36da165dc827f769ec56e17a9d7f841a286f0b0c6976882d62c6c9dcfd.tar.gz"
for name, expected in {
    "index.json": "da9b18f88848482c3782748c800a523284630a94c9c1efc8c203189b0856c555",
    archive: "29a7ee4bb3758b370ec6d32c5125a878187c829b155304d5d06cc679f6672f62",
}.items():
    target = temporary / name
    url = f"https://github.com/the-omega-institute/trureturing/releases/download/lean-modules-{index_source}/{name}"
    subprocess.run(["curl", "--fail", "--location", "--retry", "3", "--silent", "--show-error", "-o", target, url], check=True)
    assert hashlib.sha256(target.read_bytes()).hexdigest() == expected
stager = Path(os.environ["TRURETURING_COMPILER_SHARD_STAGER"])
assert stager.is_file() and os.access(stager, os.X_OK)
profile = work / "compiler-upload-workflow/.config/mise/conf.d/chrono-host-release.toml"
platform_key = {"Linux": "linux-arm64", "Darwin": "macos-arm64"}[platform.system()]
profile_bytes = profile.read_bytes()
expected = tomllib.loads(profile_bytes.decode())["tools"]["http:chrono-host-release"]
binary_sha = hashlib.sha256(stager.read_bytes()).hexdigest()
assert "sha256:" + binary_sha == expected["platforms"][platform_key]["checksum"]
binary = {"executable": stager.name, "platform": platform_key, "sha256": binary_sha, "version": expected["version"],
          "profile_sha256": hashlib.sha256(profile_bytes).hexdigest()}

env = os.environ | {"SHARD_FIXTURE_INPUTS": str(temporary)}
results = {}
pins = {}
for label in ("original", "candidate", "rollback"):
    checkout = work / label
    installer = checkout / ".github/scripts/install-tools.py"
    subprocess.run([sys.executable, installer, "--archive-only"], cwd=checkout, check=True)
    pins[label] = json.loads((checkout / "Meta/tools-release.json").read_bytes())
    assert (checkout / "tools/.release-sha256").read_text().strip() == pins[label]["sha256"]
    cmd = [sys.executable, "-I", "-B", str(fixture.resolve()), str(checkout), "--released-shard"]
    if label == "candidate":
        cmd.extend(["--stager", str(stager)])
    lines = subprocess.check_output(cmd, text=True, env=env).splitlines()
    results[label] = [json.loads(line) for line in lines if line.startswith("{")]
    assert len(results[label]) == 3 and [v["mode"] for v in results[label]] == ["normal", "lost", "full"]
    assert all(row["sha256"] == "29a7ee4bb3758b370ec6d32c5125a878187c829b155304d5d06cc679f6672f62" and row["size"] == 9622 for row in results[label])
    assert [row["component_calls"] for row in results[label]] == (
        [["upload"], ["upload","list"], ["upload"]] if label == "candidate" else [[], [], []])
    if label != "original":
        for other, current in zip(results["original"], results[label], strict=True):
            assert {k: v for k, v in current.items() if k != "component_calls"} == {k: v for k, v in other.items() if k != "component_calls"}
assert pins["candidate"] == pins["rollback"] and pins["original"] != pins["candidate"]
result = {"platform": platform.system(), "mode": os.environ["FIXTURE_MODE"], "pins": pins, "results": results, "stager": binary}
(work / "results.json").write_text(json.dumps(result, indent=2) + "\n")
