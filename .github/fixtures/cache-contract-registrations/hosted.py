"""Exercise the production Inspector contract shards with the 16 old host copies withdrawn."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
import json
import os
import subprocess
import sys

host = Path.cwd()
producer = host.parent / "tools-source"
fixture = host.parent / "controls/.github/fixtures/cache-contract-registrations"
spec = json.loads((fixture/"inspector-ownership.json").read_bytes())
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations"
out.mkdir()
def head(repo):
    return subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
assert head(host)==spec["host"] and head(producer)==spec["producer"]
subprocess.run([sys.executable, producer/".github/scripts/install-fixture.py", host],check=True)
parking = Path(os.environ["RUNNER_TEMP"]) / "original-inspector-sources"
for filename, digest in spec["files"].items():
    source = host / filename
    assert sha256(source.read_bytes()).hexdigest()==digest==sha256((producer/filename).read_bytes()).hexdigest()
    stash = parking / filename
    stash.parent.mkdir(parents=True, exist_ok=True)
    source.rename(stash)
results = {}
selected=os.environ["INSPECTOR_TEST_SHARD"]
assert selected in spec["shards"]
if selected == "judge":
    import runpy
    runpy.run_path(str(fixture / "project-package.py"))["install"](host, producer, spec["files"], out)
if sys.platform == "darwin":
    import tempfile
    original = Path(tempfile.gettempdir())
    physical = original.resolve(strict=True)
    assert original.samefile(physical)
    os.environ["TMPDIR"] = str(physical)
    sdk = Path(subprocess.check_output(["xcrun","--sdk","macosx","--show-sdk-path"],text=True).strip())
    system_math = sdk / "usr/lib/libm.tbd"
    assert system_math.is_file()
    os.environ["LIBRARY_PATH"] = str(system_math.parent)
    (out/"link-sdk.json").write_text(json.dumps({"sdk":str(sdk),"math_stub":sha256(system_math.read_bytes()).hexdigest()}))

    (out / "temp-directory.json").write_text(json.dumps({"original": str(original), "physical": str(physical)}))

for shard in [selected]:
    folder = out/shard
    folder.mkdir()
    env = os.environ | {"TEST_RESULTS_DIRECTORY": str(folder)}
    run = [sys.executable, producer/".github/scripts/test-suites.py", "contract", shard]
    with (folder/"original.log").open("wb") as log:
        status = subprocess.run(run,cwd=host,env=env,stdout=log,stderr=subprocess.STDOUT).returncode
    raw = (folder/"original.log").read_bytes()
    assert status==0, (shard,raw[-3200:])
    assert not any((host/name).exists() for name in spec["files"]), shard
    if shard=="judge":
        assert b"test_typed_generated_identity_and_publication" in raw and b"OK" in raw
        results[shard] = {"typed_capacity": True}
        continue
    trx, = folder.glob("invocation.*/*.trx")
    cases = ElementTree.parse(trx).findall(".//{*}UnitTestResult")
    tests = {case.get("testId"):[case.get("testName"),case.get("outcome")] for case in cases}
    assert len(cases)==len(tests)==spec["totals"][shard] and all(row[1]=="Passed" for row in tests.values())
    exits = [json.loads(line.split(b"NATIVE_CASE ",1)[1]) for line in raw.splitlines() if b'NATIVE_CASE {"phase":"child-exit"' in line]
    assert sorted(row["suite"] for row in exits)==spec["children"][shard] and all(row["raw_exit"]==0 for row in exits)
    results[shard] = {"tests":tests,"trx":sha256(trx.read_bytes()).hexdigest(),"children":sorted(row["suite"] for row in exits)}
(out/"measured.json").write_text(json.dumps(dict(source=spec["producer"],host=spec["host"],files=spec["files"],results=results),indent=2))
