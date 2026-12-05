"""Compare the source job's public prerequisite and its emitted continuation."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
out.mkdir(exist_ok=True)
refs=json.loads(os.environ["RETIREMENT_REFS"])
host=Path.cwd()
def git(*args):
    return subprocess.check_output(["git",*args])
def switch(label):
    subprocess.run(["git","switch","--quiet","--detach",refs[label]],check=True)
    assert git("rev-parse","HEAD").decode().strip()==refs[label]
def command(profile):
    return ["mise","-C",profile,"exec","http:chrono-ci","http:trureturing-ci-check","--","/usr/bin/env","-C",host,"trureturing-ci-check","current","prerequisite"]
def exe():
    v=subprocess.check_output(["mise","-q","-C","Meta/current-admission","exec","http:trureturing-admission","--","sh","-ec","command -v trureturing-admission"],text=True).strip()
    assert Path(v).is_file()
    return v
e=os.environ|{"MISE_ACTIVATE_AGGRESSIVE":"1","CI_BASE":refs["original"]}
rows={}
def measure(label,profile,changes,*,installed=True,warm=False,base=None):
    paths=out/(label+".paths");paths.write_bytes(changes)
    results=out/(label+".github-output")
    env=e|{"GITHUB_OUTPUT":str(results),"CI_CHANGED_PATHS_FILE":str(paths),"CI_BASE":base or refs["original"],"JUDGE_HIT":"true" if warm else "false"}
    if installed:env["TRURETURING_SOURCE_ADMISSION"]=exe()
    else:env.pop("TRURETURING_SOURCE_ADMISSION",None)
    allowance=out/(label+".allowance")
    subprocess.run(["mise","-C","Meta/ci-unit-definition","exec","http:chrono-ci","--","chrono-ci","budget-seconds","restore",allowance,"7200","7200.0"],check=True,env=env)
    env["STRATALINT_CI_COMPUTE_BUDGET"]=str(allowance)
    argv=command(profile)
    p=subprocess.run(argv,capture_output=True,env=env)
    (out/(label+".out")).write_bytes(p.stdout)
    (out/(label+".err")).write_bytes(p.stderr)
    summary=results.read_text() if results.exists() else ""
    checks=[json.loads(line[9:]) for line in p.stdout.splitlines() if line.startswith(b"CI_CHECK ")]
    reports=[json.loads(line) for line in p.stdout.splitlines() if line.startswith(b'{"executed":')]
    rows[label]=dict(exit=p.returncode,outputs=summary,checks=checks,commands=[line.decode() for line in p.stdout.splitlines() if line.startswith(b"CI_COMMAND ")],
        head=git("rev-parse","HEAD").decode().strip(),base=env["CI_BASE"],paths=changes.decode().split("\0")[:-1],
        diagnostic_counts=[len(r.get("diagnostics",[])) for r in reports],argv=list(map(str,argv)),profile=profile)
    (out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
switch("lock-only")
paths=git("diff","--name-only","-z",refs["original"],"HEAD")
assert paths==b"Meta/tools-release.json\0"
old="Meta/ci-unit-definition"
candidate="Meta/local-gate"
assert not Path("tools").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
measure("released-job",old,paths,installed=False)
measure("independent",candidate,paths)
measure("checker-rollback",old,paths)
measure("unbound-driver",candidate,paths,installed=False)
measure("independent-with-warm-hint",candidate,paths,warm=True)
measure("not-selected",candidate,b"")
measure("unreadable-base",candidate,paths,base="e"*40)
switch("both")
measure("paired-retirement",candidate,git("diff","--name-only","-z",refs["original"],"HEAD"))
assert not Path("tools/.release-sha256").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
switch("original")
subprocess.run(["python3",".github/scripts/install-tools.py"],check=True)
pin=json.loads(Path("Meta/tools-release.json").read_bytes())
assert Path("tools/.release-sha256").read_text().strip()==pin["sha256"]
with (Path("build/tools-releases")/(pin["sha256"]+".tar.gz")).open("rb") as f:
    assert hashlib.file_digest(f,"sha256").hexdigest()==pin["sha256"]
measure("original-historical",old,paths,installed=False)
measure("independent-historical",candidate,paths)
(out/"receipt.json").write_text(json.dumps(dict(refs=refs,pin=pin,rows=rows),indent=2)+"\n")
