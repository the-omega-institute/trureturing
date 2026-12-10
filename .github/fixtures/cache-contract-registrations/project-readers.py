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
"""Replay each project that imports the old cache script in the installed admission package."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def exercise_readers(host,out,spec,env):
    case = spec["cache_readers"]
    assert not (host/case["path"]).exists() and not (host/"Meta/tools-release.json").exists()
    result = {}
    with TemporaryDirectory(dir=out.parent) as temp:
        private = Path(temp).resolve()
        local = env | {"MISE_"+k+"_DIR":str(private/k.lower()) for k in ("CONFIG","CACHE","DATA","STATE")}
        mise = ["mise","--quiet","-C",str(host/"Meta/admission-test-project")]
        subprocess.run([*mise,"install","http:trureturing-admission"],cwd=host,env=local,check=True)
        installed = Path(subprocess.check_output([*mise,"which","trureturing-admission","--tool","http:trureturing-admission"],
                                                  cwd=host,env=local,text=True).strip()).resolve(strict=True)
        assert installed.is_relative_to(private/"data")
        copies = {p:installed.parent/p for p in case["members"]}
        def digests():
            return {p:sha256(f.read_bytes()).hexdigest() for p,f in copies.items() if f.is_file()}
        assert set(digests().values()) == {case["digest"]} and len(digests())==3
        for project,config in case["cases"].items():
            member = copies[config["member"]]
            signed = config["tests"]
            def replay(phase,count):
                return check_project(host,out,local,"StrataLint."+project+".Tests",config["filter"],project+"-"+phase,count)
            present = replay("present",len(signed))
            assert present["tests"] == signed
            saved = private/"saved-cache-script"
            member.rename(saved)
            try:
                assert digests()=={p:case["digest"] for p in copies if p!=config["member"]}
                lost = replay("withheld",0)
                assert lost["exit"] != 0
                failed = {k for k,v in lost["tests"].items() if v[1]=="Failed"}
                if lost["tests"]:
                    assert set(lost["tests"]) == set(signed) and failed == {config["expected_failure"]}, (project,failed)
                else:
                    errors = (out/(project+"-withheld")/"stderr").read_bytes()+(out/(project+"-withheld")/"stdout").read_bytes()
                    assert b"lean_pr_cache" in errors or b"installation" in errors,errors[-1600:]
            finally:
                saved.rename(member)
            restored = replay("restored",len(signed))
            assert present==restored and len(digests())==3
            result[project]=dict(present=present,withheld=lost,restored=restored,member=config["member"])
    (out/"cache-readers-183.json").write_text(json.dumps(dict(tree=spec["selected_tree"],sha256=case["digest"],readers=result),indent=2)+"\n")

exercise_readers(Path.cwd(),Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations',spec,os.environ | {'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(Path.cwd()),'MISE_CEILING_PATHS':str(Path.cwd().parent)})
