"""Exercise the old and new package in the issued host before and after retiring the source fixture."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
import json
import os
import platform
import subprocess
import sys
import tomllib

root = Path.cwd()
head = sys.argv[1]
temp = Path(os.environ["RUNNER_TEMP"])
out = temp / (sys.argv[2].lower() + "-installed")
out.mkdir()
manifest = root/"Meta/FILEMAP.toml"
profile = root/"Meta/admission-test-project/mise.toml"
fixture_path = "tools/tests/StrataLint.Lean.Tests/Native/lean_report_scoped_fixture.py"
id_fixture = "06169175-8c8a-defc-8d61-e708c7b2489c"
assembly = "StrataLint.RepositoryFileMap.Tests"
env = os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root.parent),TRURETURING_FILEMAP_TEST_CHECKOUT=str(root))
def git(*args):
    return subprocess.check_output(["git",*args],cwd=root)
def omit(body,path):
    rows = tomllib.loads(body.decode())["files"]
    assert sum(r["pattern"] == path for r in rows) == 1
    raw = b"".join(line for line in body.splitlines(keepends=True) if ('pattern = "'+path+'"').encode() not in line)
    assert tomllib.loads(raw.decode())["files"] == [r for r in rows if r["pattern"] != path]
    return raw
def driver():
    cmd = ["mise","--quiet","-C",str(profile.parent)]
    subprocess.run([*cmd,"install","http:trureturing-admission"],env=env,check=True)
    return Path(subprocess.check_output([*cmd,"which","trureturing-admission","--tool","http:trureturing-admission"],text=True,env=env).strip()).resolve(strict=True)

results={}
def trial(label,expect_failed):
    binary = driver()
    dest = out/label
    dest.mkdir()
    with (dest/"make.log").open("wb") as log:
        r = subprocess.run(["make","test-project",f"TEST_PROJECT=tools/tests/{assembly}/{assembly}.csproj","TEST_FILTER=FullyQualifiedName~ScopedReportProgramsHaveCanonicalFileMapEntries"],
                           cwd=root,env=env|dict(TEST_RESULTS_DIRECTORY=str(dest)),stdout=log,stderr=log)
    path, = dest.glob("invocation.*/*.trx")
    raw=path.read_bytes()
    xml=ElementTree.fromstring(raw)
    original=xml.findall(".//{*}UnitTestResult")
    cases={v.get("testId"):[v.get("testName"),v.get("outcome")] for v in original}
    expected={"Passed","Failed"} if expect_failed else {"Passed"}
    assert len(original)==len(cases)==3 and {r[1] for r in cases.values()}==expected
    assert {k for k,v in cases.items() if v[1]=="Failed"} == ({id_fixture} if expect_failed else set())
    assert r.returncode==(2 if expect_failed else 0)
    assembly_path=binary.parent/"project-tests/assemblies"/(assembly+".dll")
    assert all(Path(v.get("codeBase")).resolve()==assembly_path for v in xml.findall(".//{*}TestMethod"))
    results[label]=dict(tests=cases,exit=r.returncode,trx=sha256(raw).hexdigest(),assembly=sha256(assembly_path.read_bytes()).hexdigest(),profile=sha256(profile.read_bytes()).hexdigest())

assert git("rev-parse","HEAD").decode().strip()==head
old = git("show",head+"^:Meta/admission-test-project/mise.toml")
new = profile.read_bytes()
assert b"alpha.69.pr.371" in old and b"alpha.70.pr.376" in new
full = manifest.read_bytes()
retired = omit(full,fixture_path)
legacy_lock=root/"Meta/tools-release.json"
assert legacy_lock.is_file() and not (root/"tools").exists()
saved=temp/"historical-tools-pin.json"
legacy_lock.rename(saved)
try:
    profile.write_bytes(old)
    trial("old-registration",False)
    manifest.write_bytes(retired)
    trial("old-package",True)
    profile.write_bytes(new)
    trial("selected",False)
    fixture=driver().parent/"project-tests/lean"/fixture_path
    digest=sha256(fixture.read_bytes()).hexdigest()
    assert digest=="6f3d4fbbb2044957cb802c10ab09831d2a65a637cf180bd30f0eba5c8be1423b"
    backup=fixture.with_suffix(".withheld")
    assert not backup.exists()
    fixture.rename(backup)
    try:
        trial("without-fixture",True)
    finally:
        backup.rename(fixture)
    manifest.write_bytes(omit(retired,str(profile.relative_to(root))))
    trial("without-registration",True)
    manifest.write_bytes(retired)
    profile.write_bytes(old)
    trial("rollback",True)
    profile.write_bytes(new)
    trial("restored",False)
    assert sha256(fixture.read_bytes()).hexdigest()==digest
    manifest.write_bytes(full)
    trial("restored-registration",False)
    assert not (root/"tools").exists() and not legacy_lock.exists()
finally:
    profile.write_bytes(new)
    manifest.write_bytes(full)
    saved.rename(legacy_lock)
assert not git("status","--porcelain")
(out/"verified.json").write_text(json.dumps(dict(subject=head,arch=platform.machine(),old_profile=sha256(old).hexdigest(),new_profile=sha256(new).hexdigest(),fixture=digest,results=results),indent=2))
