"""Run the two documented project commands directly from the cumulative withdrawal commit."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
from xml.etree import ElementTree

runner = Path(os.environ["RUNNER_TEMP"])
host = Path.cwd()
plan = json.loads((runner/"project-withdrawal-plan.json").read_bytes())
out = runner/"retired-project-tests"
out.mkdir()
oid = lambda arg: subprocess.check_output(["git","rev-parse",arg],text=True).strip()
assert oid("HEAD") == plan["binding"]["retired"] and oid("HEAD^{tree}")==plan["binding"]["tree"]
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
assert not list((host/"build/tools-releases").glob("*.tar.gz"))
assert not subprocess.check_output(["git","status","--porcelain"])
guide = (host/"docs/CONTRIBUTING.md").read_text()
def recipe(heading):
    section=guide.split("### "+heading+"\n",1)[1].split("\n### ",1)[0]
    block,=re.findall(r"(?ms)^```sh\n(.*?)\n```$",section)
    return block

setup,_,full=recipe("Test the full managed solution").rpartition("\n")
assert full.strip().endswith('make -C "$solution_checkout/tools" test')
selected = plan["pin"]
previous = plan["previous"]
assert selected["source_sha"]!=previous["source_sha"]
observations={}
for project in ("Configuration","Runtime"):
    name="StrataLint."+project+".Tests"
    command=recipe("Test the "+project+" project")
    assert command.endswith(f"make -C \"$solution_checkout/tools\" test TEST_PROJECT=tools/tests/{name}/{name}.csproj")
    for phase,pin in (("selected",selected),("rollback",previous),("restored",selected)):
        stage=out/project/phase
        stage.mkdir(parents=True)
        scratch=runner/("scratch-"+project+"-"+phase)
        scratch.mkdir()
        actual=setup
        for key,label in (("version","tools_tag"),("source_sha","tools_revision")):
            old=label+"="+selected[key]
            assert actual.count(old)==1
            actual=actual.replace(old,label+"="+pin[key])
        env=os.environ|{"TMPDIR":str(scratch),"TEST_RESULTS_DIRECTORY":str(stage/"trx"),"MISE_TRUSTED_CONFIG_PATHS":str(scratch),"DOTNET_CLI_TELEMETRY_OPTOUT":"1"}
        for k in ("TEST_PROJECT","CI_DOTNET_PREPARED","CI_DOTNET_EVIDENCE_PREPARED","MAKEFLAGS","TEST_FILTER"): env.pop(k,None)
        with (stage/"stdout").open("wb") as stdout,(stage/"stderr").open("wb") as stderr:
            result=subprocess.run(["bash","-c",actual+"\n"+command],env=env,stdout=stdout,stderr=stderr,timeout=1400)
        assert result.returncode==0,(project,phase,result.returncode)
        fixture,=scratch.glob("trureturing-solution.*")
        assert not (fixture/"Meta/tools-release.json").exists()
        assert subprocess.check_output(["git","-C",fixture,"rev-parse","FETCH_HEAD^{commit}"],text=True).strip()==pin["source_sha"]
        tests={}
        for trx in (stage/"trx").rglob("*.trx"):
            doc=ElementTree.parse(trx)
            owners={e.attrib["id"]:Path(e.attrib["storage"]).name.casefold() for e in doc.findall(".//{*}UnitTest")}
            for row in doc.findall(".//{*}UnitTestResult"):
                tid=row.attrib["testId"]
                assert tid not in tests and owners[tid]==name.casefold()+".dll"
                tests[tid]=[row.attrib["testName"],row.attrib["outcome"]]
        digest=hashlib.sha256(json.dumps(tests,sort_keys=True,separators=(",",":")).encode()).hexdigest()
        assert digest==plan["expected"][project]["sha256"] and len(tests)==plan["expected"][project]["count"]
        observations[project+"/"+phase]={"source":pin["source_sha"],"count":len(tests),"sha256":digest,"exit":result.returncode}
        print(project,phase,len(tests),flush=True)
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
assert not subprocess.check_output(["git","status","--porcelain"])
(out/"verified.json").write_text(json.dumps(dict(plan=plan,observations=observations),indent=2)+"\n")
