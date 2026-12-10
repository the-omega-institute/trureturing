"""Exercise the original frozen shard with its five inputs absent from the consumer."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shutil
import subprocess
import sys

host = Path.cwd()
candidate = host.parent / "tools-source"
control = host.parent / "controls/.github/fixtures/cache-contract-registrations"
spec = json.loads((control/"frozen-inputs.json").read_bytes())
scratch = Path(os.environ["RUNNER_TEMP"])
out = scratch/"cache-contract-registrations/frozen-business"
out.mkdir()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


def run(label, command):
    path = out/(label+".log")
    with path.open("wb") as f:
        result = subprocess.run(command,cwd=host,stdout=f,stderr=subprocess.STDOUT)
    return result.returncode,path.read_bytes()


assert git(host,"rev-parse","HEAD") == spec["consumer"]
assert git(candidate,"rev-parse","HEAD") == spec["source"]
subprocess.run([sys.executable,candidate/".github/scripts/install-fixture.py",host],check=True)
fixture = Path("tools/tests/StrataLint.Lean.Tests/FrozenDependencies")
owned = candidate/fixture
assert set(p.name for p in owned.iterdir()) == set(spec["materials"])
for name, digest in spec["materials"].items():
    assert sha256((host/fixture/name).read_bytes()).hexdigest() == sha256((owned/name).read_bytes()).hexdigest() == digest

retired = scratch/"historical-frozen-inputs"
(host/fixture).rename(retired)
assert not (host/fixture).exists()
pin = Path("Meta/tools-release.json")
installed_pin = json.loads((host/pin).read_bytes())
cached = host/"build/tools-releases"/(installed_pin["sha256"]+".tar.gz")
assert sha256(cached.read_bytes()).hexdigest() == installed_pin["sha256"]
# The retired working revision has neither a pin nor its cached archive.
# Carry the pin registration already qualified on the cumulative retirement tree.
selection = host/"lean-report-inputs.json"
assert sha256(selection.read_bytes()).hexdigest() == '2b8363f6c8508a0f13b5fe1fbf6f3e3dbf02db8ad269990dc05f697cea6ea624'
selected = selection.read_bytes().replace(b'{"pattern": "Meta/tools-release.json", "optional": false}', b'{"pattern": "Meta/tools-release.json", "optional": true}')
assert sha256(selected).hexdigest() == 'ede5df4e808b71a8da8f82c729c03697d79c25e5a4205718d0f883ca9a398483'
selection.write_bytes(selected)
import runpy
runpy.run_path(str(control/"install-interface.py"))["bind_interface"](host, control, out)
git(host, "add", "--", "lean-report-inputs.json", "Reg/lakefile.toml", "Reg/lake-manifest.json", ".config/mise/conf.d/reg-interface.toml")
git(host, "rm", "--", str(pin))
git(host, "-c", "user.name=fixture", "-c", "user.email=fixture@invalid", "commit", "-qm", "Withdraw the installed Tools pin")
assert not (host/pin).exists() and not git(host,"ls-files","--",str(pin))
for file in (host/"build/tools-releases").glob("*.tar.gz"):
    file.unlink()
archive = candidate/"build/trureturing-tools.tar.gz"
archive.unlink()
driver = owned/"run.py"
missing = owned/"Mixed.lean"
with TemporaryDirectory(dir=scratch) as temp:
    parked = Path(temp)/missing.name
    missing.rename(parked)
    try:
        rc, failure = run("missing-fixture", [sys.executable,"-B",driver])
        assert rc != 0 and b"FileNotFoundError" in failure and str(missing).encode() in failure
    finally:
        parked.rename(missing)
assert sha256(missing.read_bytes()).hexdigest() == spec["materials"][missing.name]
rc, log = run("restored-shard",[sys.executable,candidate/".github/scripts/test-suites.py","contract","frozen"])
assert rc == 0, log[-4000:]
assert str(driver).encode() in log
markers = [b"FROZEN_REFRESH_OK selectors=1",b"pin or declaration inventory does not match the current report",
           b"MergedForward.json",b"MergedReverse.json",b"LEDGER_ALIGN selectors_considered=1 changed=0 added=1"]
assert all(marker in log for marker in markers)
assert not (host/fixture).exists() and not archive.exists()
assert not list((host/"build/tools-releases").glob("*.tar.gz")) and not (host/pin).exists()
(out/"measured.json").write_text(json.dumps(dict(source=spec["source"],consumer=spec["consumer"],
    files=spec["materials"],original=spec["original_job"],withdrawn=missing.name,restored=True,withdrawn_pin=installed_pin,
    markers={m.decode():log.count(m) for m in markers},log_sha256=sha256(log).hexdigest()),indent=2))
