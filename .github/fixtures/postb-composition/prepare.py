"""Fetch immutable release inputs for the combined post-B replay on hosted ARM runners."""
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import zipfile

root=Path(__file__).resolve().parent
area=root/"documented-research-registrations/lane-chains"
repo="the-omega-institute/trureturing"
inputs=json.loads((root/"hosted-inputs.json").read_bytes())
platform=os.environ["REPLAY_OS"]
asset=inputs["guides"][platform]
def download(repo,endpoint,accept=None):
    args=["gh","api","--allow-escape-sequences"]
    if accept:args+=["-H","Accept: "+accept]
    return subprocess.check_output(args+["repos/"+repo+"/"+endpoint])
def verify(raw,digest):
    assert hashlib.sha256(raw).hexdigest()==digest
    return raw
archive=download(repo,f'actions/artifacts/{asset["artifact"]}/zip')
verify(archive,asset["digest"].removeprefix("sha256:"))
reference=root/"documented-postb-readiness/local-issued/guide"
reference.mkdir(parents=True)
with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
    names=[p for p in bundle.namelist() if p.startswith("guide/review-op-fuluo-") and p.endswith(".md")]
    assert len(names)==6
    for name in names:(reference/Path(name).name).write_bytes(bundle.read(name))
observation=root/"documented-ci-reading/observation"
observation.mkdir(parents=True,exist_ok=True)
from runpy import run_path
cq=run_path(str(root/"documented-ci-reading/host-delivery/qualify_brief.py"))
pins=json.loads((root/"documented-ci-reading/ordinary/candidate.json").read_bytes())["pin"]
pins["examples"]={"19277":pins["examples"]["19277"]}
cq["snapshots"](observation/"replay",pins)
for file in (observation/"replay").iterdir():file.rename(observation/file.name)
art=inputs["archive"]
raw=download(repo+"-tools",f'releases/assets/{art["asset"]}',"application/octet-stream")
(area/"ordinary.tar.gz").write_bytes(verify(raw,art["sha256"]))
upstream=root/"documented-seat-runner/upstream"
upstream.mkdir(parents=True)
archive=root/"runner.tar.gz"
subprocess.run(["curl","-fsSL","https://github.com/ChronoAIProject/consensus-rnd/archive/451eee00c3212a0f419dc4dc33d642735ec1b10c.tar.gz","-o",archive],check=True)
verify(archive.read_bytes(),"792905c70e125df1bc16d3cf2c4801641aa913dc93e7fa8d80a567d10bebe98d")
subprocess.run(["tar","-xzf",archive,"--strip-components=1","-C",upstream],check=True)
store=root/"observed.git"
spec=json.loads((root/"documented-postb-readiness/ordinary/candidate.json").read_bytes())["pin"]["sample"]
subprocess.run(["git","init","--bare","-q",store],check=True)
git=["git","-C",store]
subprocess.run(git+["remote","add","origin","https://github.com/"+repo+".git"],check=True)
subprocess.run(git+["fetch","-q","--no-tags","--depth=5","--filter=blob:none","origin",spec["headRefOid"]],check=True)
for revision in (spec["headRefOid"],spec["base"]):
    for file in spec["files"]:
        # Materialize only existing blobs in the delivered change.
        listing=subprocess.check_output(git+["ls-tree",revision,"--",file])
        if listing:subprocess.run(git+["cat-file","blob",revision+":"+file],check=True,stdout=subprocess.DEVNULL)
env=os.environ|dict(REVIEW_GIT_OBJECTS=str(store/"objects"))
subprocess.run(["python",area/"combined-preparation.py"],check=True,env=env)

