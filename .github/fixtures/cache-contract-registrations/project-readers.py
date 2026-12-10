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
"""Exercise the historical JudgeSeed project and its actual producer on the pinned SDK."""
import base64
from contextlib import chdir
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory


def exercise_readers(host, out, spec, env):
    source = spec["judge_seed"]
    with TemporaryDirectory(dir=out.parent) as tmp:
        folder = Path(tmp).resolve()
        for path, encoded in source["files"].items():
            target = folder / path
            target.parent.mkdir(parents=True, exist_ok=True)
            contents = base64.b64decode(encoded, validate=True)
            assert sha256(contents).hexdigest() == source["digests"][path]
            target.write_bytes(contents)
        repo = folder / "tools/scripts/report"
        member = repo / "packages.lock.json"
        canonical = member.read_bytes()
        with chdir(folder):
            producer = runpy.run_path(str(repo/"dotnet_producer.py"), run_name="historical_judge")
            sdk = subprocess.check_output(["dotnet", "--version"], text=True).strip()
            assert sdk == json.loads((folder/"global.json").read_text())["sdk"]["version"]
            phases = {}
            for label in ("present", "withdrawn", "restored"):
                if label == "withdrawn":
                    member.unlink()
                if label == "restored":
                    member.write_bytes(canonical)
                state = folder / label
                task = state / "task"
                task.mkdir(parents=True)
                (state/"compiler.json").write_text("{}")
                assembly = producer["prepare_task"](task, None, {"target_framework":"net10.0","sdk_version":sdk})
                generated = (task/"packages.lock.json").read_bytes()
                assert json.loads(generated) == json.loads(canonical)
                assert assembly.is_file() and assembly.read_bytes().startswith(b"MZ")
                proof = json.loads((task/"material.json").read_bytes())
                phases[label] = dict(assembly=assembly.name,size=assembly.stat().st_size,identity=proof["identity"],
                                     generated_lock=sha256(generated).hexdigest())
            assert phases["present"] == phases["withdrawn"] == phases["restored"]
            direct = {}
            for label in ("present","damaged","restored"):
                member.write_bytes(b'{"version":1,"dependencies":{"net9.0":{}}}\n' if label == "damaged" else canonical)
                obj = folder / ("restore-" + label)
                cmd = ["dotnet","restore",str(repo/"JudgeSeedTask.csproj"),"--locked-mode","-nr:false",
                       "-p:ImportDirectoryBuildProps=false","-p:ImportDirectoryBuildTargets=false",
                       "-p:BaseIntermediateOutputPath="+str(obj)+"/"]
                proc = subprocess.run(cmd,cwd=folder,env=env,capture_output=True)
                log = proc.stdout + proc.stderr
                (out/("restore-"+label+".log")).write_bytes(log)
                direct[label] = proc.returncode
                if label == "damaged":
                    assert proc.returncode and b"NU1004" in log, log
                else:
                    assert proc.returncode == 0, log
        result = dict(tree=spec["selected_tree"],source=source["commit"],sdk=sdk,phases=phases,direct=direct)
        (out/"judge-seed-163.json").write_text(json.dumps(result,indent=2)+"\n")

exercise_readers(Path.cwd(),Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations',spec,os.environ | {'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(Path.cwd()),'MISE_CEILING_PATHS':str(Path.cwd().parent)})
