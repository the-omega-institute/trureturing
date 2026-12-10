"""Rebuild the paired archive on this platform and run the seven migrated business entries."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import tarfile
import sys
from xml.etree import ElementTree as ET

here=Path(__file__).resolve().parent
work=Path.cwd()
producer=work.parent/"producer"
config=json.loads((here/"binding.json").read_bytes())
out=Path(os.environ["RUNNER_TEMP"])/"cumulative-cache-contracts"
out.mkdir()
build=out.parent/"cumulative-package"
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=producer,text=True).strip()==config["producer"]["head"]
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],cwd=producer,text=True).strip()==config["producer"]["tree"]
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=work,text=True).strip()==config["host"]
subprocess.run([sys.executable,"-I","-B",producer/"package_release.py","--revision",config["producer"]["head"],"--output-dir",build],cwd=producer,check=True)
def digest(raw):return hashlib.sha256(raw).hexdigest()
archive=build/"trureturing-tools.tar.gz"
assert digest(archive.read_bytes())==config["producer"]["archive"]
with tarfile.open(archive) as tar:
    assert len(tar.getmembers())==config["count"]
    tar.extractall(work,filter="data")
assert all(not (work/path).exists() for path in config["retired"])
profile=work/"Meta/cache-publish-contracts"
profile.mkdir(exist_ok=True)
(profile/"mise.toml").write_text(config["pin"])
for name, contents in config.get("queue_profiles",{}).items():
    target=work/name
    target.parent.mkdir(exist_ok=True,parents=True)
    target.write_text(contents)
env=os.environ|dict(MISE_CEILING_PATHS=str(work.parent),MISE_TRUSTED_CONFIG_PATHS=str(work),MISE_ACTIVATE_AGGRESSIVE="1",
    MISE_DATA_DIR=str(out.parent/"contract-data"),MISE_CACHE_DIR=str(out.parent/"contract-cache"),MISE_STATE_DIR=str(out.parent/"contract-state"),
    PYTHONDONTWRITEBYTECODE="1")
from cache_facts import test
import inline_xunit
import transport_xunit

rows={"35":test(work,out,env,"35-cache-contracts",None)}
for label,entry in config["facts"].items():
    fact=entry["fact"]
    observed=transport_xunit.run(work,out,label,entry["project"],"FullyQualifiedName="+fact,env)
    assert observed["exit"]==0 and observed["tests"]=={fact:"Passed"}
    rows[label]=observed
lake_env=transport_xunit.with_pinned_lake(work,out,env) if config.get("pinned_lake") else env
rows["59"]=transport_xunit.both(work,out,"59",lake_env,True)
for label,spec in config["inline"].items():
    rows[label]=inline_xunit.run(work,out,label,env,spec,True)
selected=Path(subprocess.check_output(["mise","-C",profile,"which","trureturing-cache-publish-contracts","--tool","http:trureturing-cache-publish-contracts"],cwd=work,env=env,text=True).strip())
assert digest(selected.read_bytes())==config["binary"]
counts={}
for f in out.rglob("*.trx"):
    records=ET.parse(f).findall(".//{*}UnitTestResult")
    assert all(row.attrib["outcome"]=="Passed" for row in records)
    counts[str(f.relative_to(out))]=len(records)
assert {p.split("/")[0]:v for p,v in counts.items()}==config["counts"]
(out/"accepted.json").write_text(json.dumps(dict(host=config["host"],producer=config["producer"],binary=config["binary"],
    platform=platform.system(),arch=platform.machine(),rows=rows,counts=counts,total=sum(counts.values())),indent=2)+"\n")
