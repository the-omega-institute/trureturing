"""Run the publishing Tools revision's original Make command with the exact cumulative consumer checkout."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
import json
import os
import subprocess

host=Path.cwd()
out=Path(os.environ["RUNNER_TEMP"])/"admission-matrix"
plan=json.loads((host.parent/"controls/.github/fixtures/cache-contract-registrations/admission-matrix.json").read_bytes())
subject=os.environ["ADMISSION_REPLAY_PROJECT"]
owner=plan["projects"][subject]["assembly"]
origin=host.parent/"managed-source"
revision=plan["managed"]
def git(repo,*args):
    return subprocess.check_output(["git","-C",repo,*args],text=True).strip()
assert git(host,"rev-parse","HEAD^{tree}")==plan["tree"] and git(origin,"rev-parse","HEAD")==revision
work=host.parent/"source-consumer"
git(host,"clone","--shared","--quiet",str(host),str(work))
assert git(work,"rev-parse","HEAD^{tree}")==plan["tree"]
git(work,"fetch","--quiet","--no-tags","--depth=1",str(origin),revision)
git(work,"restore","--source="+revision,"--staged","--worktree","--","tools")
assert git(work,"diff","--cached","--exit-code",revision,"--","tools")==""
dest=out/"source";dest.mkdir()
env=os.environ|dict(TEST_RESULTS_DIRECTORY=str(dest),MISE_TRUSTED_CONFIG_PATHS=str(work),MISE_CEILING_PATHS=str(work.parent))
for key in ("CI_DOTNET_PREPARED","CI_DOTNET_EVIDENCE_PREPARED","TEST_FILTER","MAKEFLAGS","MFLAGS","MAKEOVERRIDES"):
    env.pop(key,None)
with (dest/"make.log").open("wb") as log:
    result=subprocess.run(["make","--no-print-directory","-C","tools","test",f"TEST_PROJECT=tools/tests/{owner}/{owner}.csproj"],cwd=work,env=env,stdout=log,stderr=log)
trx,=dest.glob("invocation.*/*.trx")
raw=trx.read_bytes();xml=ElementTree.fromstring(raw)
rows=xml.findall(".//{*}UnitTestResult")
ids={r.attrib["testId"]:[r.attrib["testName"],r.attrib["outcome"]] for r in rows}
assert len(ids)==len(rows)==plan["projects"][subject]["count"]
for row in xml.findall(".//{*}TestMethod"):
    dll=Path(row.attrib["codeBase"])
    assert dll.is_relative_to(work/"tools/tests") and dll.name==owner+".dll"
assert result.returncode==(2 if any(v[1]=="Failed" for v in ids.values()) else 0)
(dest/"source.json").write_text(json.dumps(dict(source=revision,tree=plan["tree"],tests=ids,exit=result.returncode,trx=sha256(raw).hexdigest())))
