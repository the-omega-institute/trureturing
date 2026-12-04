from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor

out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
out.mkdir(exist_ok=True)
c=json.loads(os.environ["SCOPED_TEST_REFS"])
target=Path("D5/S3/Arith/Additive/HooshmandQuestion332.lean")
result={}
def git(*args):
    return subprocess.check_output(["git",*args],text=True).strip()
def stream(pipe,file,case):
    with file.open("wb") as f:
        for line in pipe:
            f.write(line)
            print(case,line.decode(errors="replace").rstrip(),flush=True)
for key in ("original","candidate","previous-content","previous-workspace"):
    git("switch","--quiet","--detach",c["cold"][key])
    assert git("rev-parse","HEAD^")==c["full"][key] and not git("status","--porcelain")
    assert not Path("tools").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
    raw=target.read_bytes()
    target.write_bytes(raw+b"\n-- Recheck this registered theorem through the public test entry.\n")
    try:
        with subprocess.Popen(["make","test","BASE=HEAD"],stdout=subprocess.PIPE,stderr=subprocess.PIPE) as proc, ThreadPoolExecutor(2) as pool:
            jobs=[pool.submit(stream,pipe,out/f"{key}.{name}",key) for name,pipe in [("stdout",proc.stdout),("stderr",proc.stderr)]]
            for job in jobs:job.result()
            rc=proc.wait()
    finally:
        target.write_bytes(raw)
    so=(out/f"{key}.stdout").read_bytes()
    se=(out/f"{key}.stderr").read_bytes()
    sizes=re.search(rb"CI_PR_LEAN report_targets=(\d+) program_targets=(\d+)",so)
    row=dict(revision=c["cold"][key],exit=rc,scope=list(map(int,sizes.groups())) if sizes else None,
             stages=[line.decode(errors="replace") for line in so.splitlines() if line.startswith(b"LEAN_INSPECTOR_STAGE")],
             source_sha256=hashlib.sha256(raw).hexdigest(),archive=[p.name for p in Path("build/tools-releases").glob("*.tar.gz")],
             stamp=Path("tools/.release-sha256").exists())
    result[key]=row
    (out/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    assert not row["archive"] and not row["stamp"]
    assert sizes and row["scope"][0]>0
    assert not git("status","--porcelain")
assert all(v["scope"]==result["original"]["scope"] for v in result.values())
