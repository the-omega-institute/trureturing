"""Exercise the original bootstrap, pin and PR tests against the actual release and producer."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import platform
import runpy
import shutil
import subprocess
import sys

host=Path.cwd()
owner=host.parent/"tools-source"
ordinary=host.parent/"ordinary"
controls=host.parent/"controls/.github/fixtures/cache-contract-registrations"
dest=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
dest.mkdir()
spec=json.loads((controls/"consumer-pin.json").read_bytes())
reference=spec["local"]
pin=spec["ordinary"]
def head(directory):
    return subprocess.check_output(["git","-C",directory,"rev-parse","HEAD"],text=True).strip()
assert head(ordinary)==pin["ordinary"] and head(owner)==spec["producer"] and head(host)==reference["host"]
released=json.loads((ordinary/"Meta/tools-release.json").read_bytes())
assert released==pin["pin"] and released["source_sha"]==reference["source"]
payload=dest.parent/pin["name"]
with payload.open("wb") as archive:
    subprocess.run(["gh","api","--allow-escape-sequences","-H","Accept: application/octet-stream","repos/the-omega-institute/trureturing-tools/releases/assets/"+str(pin["asset"])],check=True,stdout=archive)
assert "sha256:"+sha256(payload.read_bytes()).hexdigest()==pin["digest"]
subprocess.run([sys.executable,"-I","-B",ordinary/".github/scripts/install-tools.py","--archive",payload],cwd=ordinary,check=True)
tests=owner/".github/scripts/consumer-tests"
args=[sys.executable,"-B","-m","unittest","discover","-v","-s",str(tests)]
env=os.environ|{"CONSUMER_ROOT":str(host),"PYTHONDONTWRITEBYTECODE":"1"}
assert not (host/"tools/consumer").exists()
passed = runpy.run_path(str(controls/"parse-results.py"))["passed"]
def execute(label,cwd,args,expected=None,missing=None):
    log=dest/(label+".log")
    with log.open("wb") as out:
        r=subprocess.run(args,cwd=cwd,env=env,stdout=out,stderr=out)
    body=log.read_bytes()
    result=passed(body)
    if expected is not None:
        assert r.returncode==0 and result==expected and f"Ran {len(expected)} tests".encode() in body,(label,body[-2500:])
    if missing:
        assert r.returncode!=0 and all(b"No module named '"+n.encode()+b"'" in body for n in missing),(label,body[-2500:])
    return dict(exit=r.returncode,tests=result,log=sha256(body).hexdigest())
records={}
expected=reference["bootstrap_pin_review"]
for path,ref in reference["files"].items():
    assert sha256((ordinary/path).read_bytes()).hexdigest()==ref["sha256"]==sha256((owner/path).read_bytes()).hexdigest()
records["installed"]=execute("installed",ordinary,args,expected)
# Discard the installed bundle only in this disposable checkout. The release remains available for the rollback.
shutil.rmtree(ordinary/"tools")
cache=ordinary/"build/tools-releases"
if cache.is_dir():shutil.rmtree(cache)
(ordinary/"Meta/tools-release.json").unlink()
assert not (ordinary/"tools").exists() and not cache.exists()
records["consumer-withdrawn"]=execute("consumer-withdrawn",ordinary,args,missing=["pin","source_pr"])
records["owner"]=execute("owner",owner,args,expected)
records["adoption"]=execute("adoption",owner,[sys.executable,"-B",str(owner/".github/scripts/test-adopt-tools.py"),"-v"],reference["producer_adoption"])
for path in reference["files"]:
    module=owner/path
    park=module.with_suffix(".parked")
    module.rename(park)
    try:
        records["without-"+module.stem]=execute("without-"+module.stem,owner,args,missing=[module.stem])
    finally:park.rename(module)
records["restored"]=execute("restored",owner,args,expected)
subprocess.run(["git","restore","--","Meta/tools-release.json"],cwd=ordinary,check=True)
subprocess.run([sys.executable,"-I","-B",ordinary/".github/scripts/install-tools.py","--archive",payload],cwd=ordinary,check=True)
records["reinstalled"]=execute("reinstalled",ordinary,args,expected)
assert not subprocess.check_output(["git","-C",owner,"status","--porcelain","--untracked-files=no"])
(dest/"measured.json").write_text(json.dumps(dict(arch=platform.machine(),owner=head(owner),ordinary=head(ordinary),historical=head(host),release=pin["digest"],records=records),indent=2))
