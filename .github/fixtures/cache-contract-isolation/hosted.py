"""Run the ordinary consumer's Make checks against the original and independent release."""
import json
import os
import platform
import subprocess
import tarfile
from pathlib import Path

from verify import cases, sha, test

here = Path(__file__).resolve().parent
work = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-isolation"
out.mkdir()
binding = json.loads((here / "binding.json").read_bytes())
assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == binding["host"]
lock = json.loads((work / "Meta/tools-release.json").read_bytes())
assert lock == binding["old"]
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(work), "MISE_CEILING_PATHS": str(work.parent),
                    "MISE_ACTIVATE_AGGRESSIVE": "1", "PYTHONDONTWRITEBYTECODE": "1"}
subprocess.run(["make", "install-tools"], env=env, check=True)
old_archive = work / "build/tools-releases" / (lock["sha256"] + ".tar.gz")
assert sha(old_archive.read_bytes()) == lock["sha256"]
public = binding["public_source"]
file = out.parent / "contract-caller.tar.gz"
repo = "the-omega-institute/trureturing-tools"
subprocess.run(["gh","release","download",public["version"],"--repo",repo,"-p","trureturing-tools.tar.gz","-O",file],check=True)
assert sha(file.read_bytes()) == public["sha256"]
caller = work / "tools/tests/StrataLint.Cache.Tests/LeanCachePublishTests.cs"
assert sha(caller.read_bytes()) == binding["caller"]["old"]
from payload import installed_payload
rows = {}
payloads = {}
for mode in ("bundled", "released"):
    if mode == "released":
        with tarfile.open(file) as archive:
            assert not set(binding["selection"]["moved"]) & set(archive.getnames())
            updated = archive.extractfile(str(caller.relative_to(work))).read()
        assert sha(updated) == binding["caller"]["new"]
        caller.write_bytes(updated)
        for member in binding["selection"]["moved"]:
            (work / member).unlink()
        profile = work / binding["selection"]["native"]
        profile.parent.mkdir(exist_ok=True)
        profile.write_text(binding["selection"]["pin"])
        assert binding["release"]["asset"] in profile.read_text()
    removed = binding['selection']['moved'] if mode == 'released' else []
    payloads[mode] = installed_payload(old_archive, work, removed)
    assert payloads[mode] == binding['archives'][mode]['payload']
    (out/'measured-packages.json').write_text(json.dumps(payloads))
    results = {"healthy": test(work, out, env, mode+"-healthy", None)}
    for case, (program, anchor, corruption, fact) in cases.items():
        installed = work / "tools/scripts/worktree" / program
        source = installed.read_bytes()
        assert source.count(anchor.encode()) == 1
        try:
            installed.write_bytes(source.replace(anchor.encode(), corruption.encode()))
            failed = test(work, out, env, mode+"-"+case, fact)
            assert all(name in "".join(failed["messages"]) for name in binding["original_failures"][case])
            results[case] = failed
        finally:
            installed.write_bytes(source)
    results["restored"] = test(work, out, env, mode+"-restored", None)
    rows[mode] = results
binary = subprocess.check_output(["mise","-C",profile.parent,"which","trureturing-cache-publish-contracts",
                                  "--tool","http:trureturing-cache-publish-contracts"], env=env, text=True).strip()
assert sha(Path(binary).read_bytes()) == binding["caller"]["selected_binary"]
for mode, cases_observed in rows.items():
    for case, observed in cases_observed.items():
        for k in ("code","facts"):
            assert observed[k] == binding["expected"][mode][case][k]
(out/"qualified.json").write_text(json.dumps(dict(host=binding["host"],runner=platform.system(),arch=platform.machine(),
    caller=binding["caller"],release=binding["release"],rows=rows),indent=2)+"\n")
