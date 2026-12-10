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
"""Run the cold selftest and both WorkflowScript methods on the retired checkout."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import runpy
import subprocess


def exercise_readers(host, out, spec, env):
    fixture = Path(__file__).resolve().parent
    cold = runpy.run_path(str(fixture/"cold_selftest.py"))
    cold["qualify_checkout"](host, out/"selftest", spec["selftest"])
    check = spec["workflow"]
    expected = check["tests"]
    with TemporaryDirectory(dir=out.parent) as temp:
        isolated = Path(temp).resolve()
        local = env | {"MISE_" + k + "_DIR":str(isolated/k.lower()) for k in ("DATA","CONFIG","CACHE","STATE")}
        mise = ["mise","--quiet","-C",str(host/"Meta/admission-test-project")]
        subprocess.run([*mise,"install","http:trureturing-admission"],check=True,cwd=host,env=local)
        installed = Path(subprocess.check_output([*mise,"where","http:trureturing-admission"],
                                                  cwd=host,text=True,env=local).strip()).resolve(strict=True)
        assert installed.is_relative_to(isolated/"data")
        make = installed/"project-tests/workflow/tools/Makefile"
        source = make.read_bytes()
        rule = b'$(HERE)/scripts/stratalint-selftest.sh'
        assert source.count(rule)==1 and sha256(source).hexdigest()==spec["workflow_make_sha256"]
        def replay(label, count):
            return check_project(host,out,local,"StrataLint.WorkflowScript.Tests",check["filter"],label,count)
        present = replay("present",len(expected))
        assert present["tests"] == expected
        # The theory writes its own shell stub and the dispatch-table check reads the
        # historical recipe. Change only their shared recipe target in the isolated install.
        with cold["changed"](make,source.replace(rule,b"$(HERE)/scripts/unavailable-selftest.sh")):
            wrong = replay("wrong-recipe",0)
        failed = {key for key,value in wrong["tests"].items() if value[1]=="Failed"}
        assert wrong["exit"] != 0 and failed == set(check["affected"]), wrong
        assert {k:v for k,v in wrong["tests"].items() if k not in failed} == {k:v for k,v in expected.items() if k not in failed}
        restored = replay("restored",len(expected))
        assert restored == present and make.read_bytes() == source
    assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    result=dict(tree=spec["selected_tree"], make=sha256(source).hexdigest(), present=present,
                wrong=wrong, restored=restored)
    (out/"workflow-selftest.json").write_text(json.dumps(result,indent=2)+"\n")

exercise_readers(Path.cwd(),Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations',spec,os.environ | {'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(Path.cwd()),'MISE_CEILING_PATHS':str(Path.cwd().parent)})
