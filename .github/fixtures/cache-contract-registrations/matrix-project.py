"""Exercise one project and its predecessor on the exact combined retirement tree."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree
import base64
import json
import os
import platform
import subprocess

host=Path.cwd()
fixture=host.parent/"controls/.github/fixtures/cache-contract-registrations"
binding=json.loads((fixture/"admission-matrix.json").read_bytes())
name=os.environ["ADMISSION_REPLAY_PROJECT"]
out=Path(os.environ["RUNNER_TEMP"])/"admission-matrix"
out.mkdir()
env=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":str(host),"MISE_CEILING_PATHS":str(host.parent),"MISE_ACTIVATE_AGGRESSIVE":"1","PYTHONDONTWRITEBYTECODE":"1"}
def git(*args):
    return subprocess.check_output(["git",*args],text=True).strip()
assert git("rev-parse","HEAD")==binding["original"] and not (host/"tools").exists()
git("update-ref","refs/remotes/origin/dev",binding["base"])
def apply(label,tree):
    patch=out.parent/label
    patch.write_bytes(base64.b64decode((fixture/(label+".b64")).read_bytes(),validate=True))
    git("apply","--index","--",str(patch))
    assert git("write-tree")==tree
    git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Reproduce the recorded consumer tree")
def verify_map(label,expected):
    for mode,argv in [("direct",["make","filemap-conform"]),("registered",["make","ci-unit","UNIT=filemap"])]:
        r=subprocess.run(argv,env=env,capture_output=True)
        (out/(label+"-"+mode+".stdout")).write_bytes(r.stdout)
        (out/(label+"-"+mode+".stderr")).write_bytes(r.stderr)
        observed=sorted(l.decode() for l in (r.stdout+b"\n"+r.stderr).splitlines() if l.startswith(b"FILEMAP-"))
        assert r.returncode==2 and observed==expected,(mode,r.returncode,len(observed),len(expected))
apply("admission-parent.patch",binding["parent"])
parent=git("rev-parse","HEAD")
if name=="FILEMAP":
    verify_map("previous",binding["previous_diagnostics"])
apply("admission-final.patch",binding["tree"])
if name=="FILEMAP":
    verify_map("selected",binding["diagnostics"])
    git("checkout","-q","--detach",parent)
    verify_map("rollback",binding["previous_diagnostics"])
    apply("admission-final.patch",binding["tree"])
    verify_map("restored",binding["diagnostics"])
    selected_commit = git("rev-parse","HEAD")
    for label, control in binding["report_restorations"].items():
        apply(label,control["tree"])
        verify_map(label,control["diagnostics"])
        git("checkout","-q","--detach",selected_commit)
        assert git("rev-parse","HEAD^{tree}")==binding["tree"]
    verify_map("restored-after-individual", binding["diagnostics"])
    records={"previous":len(binding["previous_diagnostics"]),"selected":len(binding["diagnostics"]),"rollback":len(binding["previous_diagnostics"]),"restored":len(binding["diagnostics"])}
else:
    data=binding["projects"][name]
    suite=data["assembly"]
    args=["make","test-project",f"TEST_PROJECT=tools/tests/{suite}/{suite}.csproj"]
    def measure(phase,selection=None):
        where=out/phase
        where.mkdir()
        cmd=[*args] if selection is None else [*args,"TEST_FILTER="+selection]
        obs=subprocess.run(cmd,env=env|{"TEST_RESULTS_DIRECTORY":str(where)},capture_output=True)
        (where/"stdout").write_bytes(obs.stdout)
        (where/"stderr").write_bytes(obs.stderr)
        paths=list(where.glob("invocation.*/*.trx"))
        tests={}
        if paths:
            trx,=paths
            xml=ElementTree.parse(trx)
            owners={entry.attrib["id"]:Path(entry.find("{*}TestMethod").attrib["codeBase"]) for entry in xml.findall(".//{*}UnitTest")}
            for item in xml.findall(".//{*}UnitTestResult"):
                key=item.attrib["testId"]
                assert key not in tests and owners[key].name==suite+".dll" and not owners[key].is_relative_to(host/"tools")
                tests[key]=[item.attrib["testName"],item.attrib["outcome"]]
        return dict(exit=obs.returncode,tests=tests)
    complete=measure("full")
    assert len(complete["tests"])==data["count"],(name,len(complete["tests"]),complete["exit"])
    if name=="WorktreeContract":expression="DisplayName~test_stale_reuse_is_immediate"
    elif name=="LeanCacheScript":expression="FullyQualifiedName=StrataLint.LeanCacheScript.Tests.LeanCacheRunScriptTests.AdapterDelegatesWrappedCommandToCanonicalWriterJudgeWithoutExecutingItDirectly"
    elif name=="Lean":expression="DisplayName~source_and_policy_identity"
    else:
        qualified=sorted(test for test,outcome in complete["tests"].values() if outcome=="Passed" and "(" not in test)
        expression="FullyQualifiedName="+qualified[0]
    filtered=measure("filtered",expression)
    assert filtered["exit"]==0 and len(filtered["tests"])==1 and filtered["tests"].items()<=complete["tests"].items()
    empty=measure("empty","FullyQualifiedName=Documented.Missing.Scenario")
    assert empty==dict(exit=2,tests={}) and (out/"empty/stderr").is_file()
    profile=host/binding["profile"]
    current=profile.read_bytes()
    assert sha256(current).hexdigest()==binding["final_pin"]
    old=(fixture/(name+"-predecessor.toml")).read_bytes()
    assert sha256(old).hexdigest()==data["previous_pin"]
    try:
        profile.write_bytes(old)
        withheld=measure("previous-release",expression)
        assert withheld==dict(exit=2,tests={}) and b"select a published canonical project" in (out/"previous-release/stderr").read_bytes()
    finally:profile.write_bytes(current)
    restored=measure("restored",expression)
    assert restored==filtered
    records=dict(full=complete,filtered=filtered,empty=empty,withheld=withheld,restored=restored,expression=expression)
assert git("rev-parse","HEAD^{tree}")==binding["tree"] and not git("status","--porcelain")
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
(out/"measured.json").write_text(json.dumps(dict(tree=binding["tree"],platform=platform.machine(),subject=name,records=records),indent=2))
