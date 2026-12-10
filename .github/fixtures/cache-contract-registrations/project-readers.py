import json,os,subprocess
from pathlib import Path
spec=json.loads((Path(__file__).resolve().parent/'registration.json').read_bytes())
from xml.etree import ElementTree
def check_project(host, out, local, project, selection, label, expect):
    suite = project
    location = out / label
    location.mkdir()
    target = "TEST_PROJECT=tools/tests/" + suite + "/" + suite + ".csproj"
    p = subprocess.run(["make", "test-project", target, "TEST_FILTER=" + selection],
                       cwd=host, env=local | {"TEST_RESULTS_DIRECTORY": str(location)}, capture_output=True)
    (location / "stdout").write_bytes(p.stdout)
    (location / "stderr").write_bytes(p.stderr)
    rows = {}
    for trx in location.glob("invocation.*/*.trx"):
        for case in ElementTree.parse(trx).findall(".//{*}UnitTestResult"):
            assert case.get("testId") not in rows
            rows[case.get("testId")] = [case.get("testName"), case.get("outcome")]
    if expect:
        assert p.returncode == 0 and len(rows) == expect, (label, p.returncode, rows, p.stderr[-1800:])
        assert all(row[1] == "Passed" for row in rows.values())
    return {"exit": p.returncode, "tests": rows}
"""Exercise the two original .NET projects against the installed test runner."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess


def exercise_readers(host, out, spec, env):
    case = spec["test_runner"]
    assert not (host/case["path"]).exists() and not (host/"Meta/tools-release.json").exists()
    records = {}
    with TemporaryDirectory(dir=out.parent) as temp:
        private = Path(temp).resolve()
        local = env | {"MISE_"+k+"_DIR":str(private/k.lower()) for k in ("CONFIG","CACHE","DATA","STATE")}
        mise = ["mise","--quiet","-C",str(host/"Meta/admission-test-project")]
        subprocess.run([*mise,"install","http:trureturing-admission"],cwd=host,env=local,check=True)
        program = Path(subprocess.check_output([*mise,"which","trureturing-admission","--tool","http:trureturing-admission"],
                                               cwd=host,env=local,text=True).strip()).resolve(strict=True)
        assert program.is_relative_to(private/"data")
        install = program.parent/"project-tests"
        member = install/"workflow"/case["path"]
        body = member.read_bytes()
        assert sha256(body).hexdigest() == case["digest"]
        assembly = install/"assemblies/StrataLint.RepositoryTopology.Tests.dll"
        assert assembly.read_bytes().count(body) == 1
        for name, config in case["cases"].items():
            project = "StrataLint."+name+".Tests"
            def replay(phase,count):
                return check_project(host,out,local,project,config["filter"],name+"-"+phase,count)
            signed = config["tests"]
            present = replay("present",len(signed))
            assert present["tests"] == signed
            entry = {"present":present}
            if name == "WorkflowScript":
                saved = private/"original-dotnet-test.sh"
                member.rename(saved)
                try:
                    missing = replay("withheld",0)
                    assert missing["exit"] != 0
                    # Two original cases expect a nonzero script status. A missing script may satisfy them.
                    # Supplying a successful no-op separately tests those two assertions.
                    member.write_bytes(b"#!/bin/bash\nexit 0\n")
                    member.chmod(0o755)
                    noop = replay("no-op",0)
                    assert noop["exit"] != 0
                    if noop["tests"]:
                        assert all(noop["tests"][i][1]=="Failed" for i in config["reject_cases"])
                    entry.update(withheld=missing,noop=noop)
                finally:
                    saved.replace(member)
                restored = replay("restored",len(signed))
                assert restored==present and member.read_bytes()==body
                entry["restored"] = restored
            records[name] = entry
        result = dict(tree=spec["selected_tree"], script=case["digest"], embedded=sha256(assembly.read_bytes()).hexdigest(), cases=records)
    (out/"test-runner-155.json").write_text(json.dumps(result,indent=2)+"\n")

exercise_readers(Path.cwd(),Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations',spec,os.environ | {'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(Path.cwd()),'MISE_CEILING_PATHS':str(Path.cwd().parent)})
