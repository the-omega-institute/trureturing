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
for key in (os.environ["SCOPED_TEST_CASE"],):
    host = key.removesuffix("-historical")
    historical = host != key
    revision=c["full" if historical else "cold"][host]
    git("switch","--quiet","--detach",revision)
    assert git("rev-parse","HEAD")==revision and not git("status","--porcelain")
    if not historical: assert git("rev-parse","HEAD^")==c["full"][host]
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
    row=dict(revision=revision,exit=rc,scope=list(map(int,sizes.groups())) if sizes else None,
             stages=[line.decode(errors="replace") for line in so.splitlines() if line.startswith(b"LEAN_INSPECTOR_STAGE")],
             source_sha256=hashlib.sha256(raw).hexdigest(),archive=[p.name for p in Path("build/tools-releases").glob("*.tar.gz")],
             stamp=Path("tools/.release-sha256").exists(),
             produced_tools=sorted(str(p) for p in Path("tools").rglob("*") if p.is_file()))
    result[key]=row
    (out/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    assert bool(row["archive"])==row["stamp"]==historical
    assert sizes and row["scope"][0]>0
    assert not git("status","--porcelain")

    assert rc == (2 if key in ("original","previous-content","previous-workspace") else 0), (key,rc)
    if key in ("original","previous-content"):
        assert b"StrataLint.Scribe.dll does not exist" in so+se
    elif key=="previous-workspace":
        assert b"missing prebuilt producer" in so+se
    else:
        assert b"content-check: definitions=" in so+se and b'"executed":' in so+se
