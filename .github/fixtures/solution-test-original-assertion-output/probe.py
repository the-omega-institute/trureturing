"""Capture the original nested Make output before xUnit abbreviates failed string assertions."""
from pathlib import Path
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

support = "tools/TestSupport/StrataLint.ProcessTestSupport/TestProcessRunner.cs"
cases = (
    ("StrataLint.PlaybookScript.Tests", "DepositCoverWorkflowScriptTests", "DepositUncoveredRejectsAtomIdAndFreezesNothing"),
    ("StrataLint.ScriptTests", "StandaloneLeanBootstrapScriptTests", "StandaloneTargetPropagatesRealCompilationFailure"),
)
expected = {
    "55057f9a-878e-0a2f-a9c5-561344fecd73", "aed82b3b-aa7a-b019-fef2-e089506a5b97",
    "44d9bbeb-5e80-2d67-8360-36d00ac0c7ba", "44058440-621e-5624-dd78-3def4c4d9fc0",
    "e9352f46-1df2-366c-c9aa-b88324d923c6",
}
def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def tap(body):
    assert sha(body.encode()) == "360e5ca8a4ce48e6ac67b2bf8a7900c031af36c07db8768dc30ca4c7212c0ed1"
    start = "Action<Process>? interruptBeforeKill = null) =>\n        Classify("
    end = "            fileName);\n"
    assert body.count(start) == body.count(end) == 1
    body = body.replace(start, "Action<Process>? interruptBeforeKill = null)\n    {\n        var output = Classify(")
    return body.replace(end, end + '''
        if (fileName == "/usr/bin/env")
        {
            var actual = arguments.ToArray();
            var start = Array.FindIndex(actual, word => word == "/usr/bin/make" || word == "make");
            if (start >= 0 && actual.Contains("-o") && (actual.Contains("deposit-uncovered") || actual.Contains("lean") || actual.Contains("lean-cache-ensure")))
            {
                var raw = System.Text.Json.JsonSerializer.Serialize(new
                {
                    command = actual.Skip(start).ToArray(), cwd = workingDirectory, exit = output.ExitCode,
                    stdout = Convert.ToBase64String(output.StandardOutput), stderr = Convert.ToBase64String(output.StandardError)
                });
                var folder = Environment.GetEnvironmentVariable("SOLUTION_ASSERTION_ORIGINALS")!;
                File.WriteAllText(Path.Combine(folder, Guid.NewGuid().ToString("N") + ".json"), raw);
            }
        }
        return output;
    }
''')

def prepare(host, out, mode, head, pin):
    assert subprocess.check_output(["git","rev-parse","HEAD"],text=True,cwd=host).strip() == head
    if mode == "archive":
        subprocess.run([sys.executable, ".github/scripts/install-tools.py", "--archive-only"], cwd=host, check=True)
        return host
    (host/"Meta/tools-release.json").unlink()
    guide = (host/"docs/CONTRIBUTING.md").read_text()
    section, = re.findall(r"(?ms)^### Test the full managed solution\n(.*?)(?=^### )", guide)
    command, = re.findall(r"(?ms)^\x60\x60\x60sh\n(.*?)\n\x60\x60\x60$", section)
    assert pin["source_sha"] in command and "trureturing-reg-workspace prepare" in command
    prefix, last = command.rsplit("  TEST_RESULTS_DIRECTORY=",1)
    assert 'make -C "$solution_checkout/tools" test' in last
    marker=out/"checkout.txt"
    tmp=Path(os.environ["RUNNER_TEMP"])/"solution-qualification-checkouts"
    tmp.mkdir()
    subprocess.run(["bash", "-c",prefix+'  printf "%s\\n" "$solution_checkout" > "$DIAGNOSTIC_CHECKOUT_FILE"'],
                   env=os.environ|{"DIAGNOSTIC_CHECKOUT_FILE":str(marker),"TMPDIR":str(tmp)},check=True)
    return Path(marker.read_text().strip())

def run():
    mode, head = sys.argv[1:]
    assert mode in ("archive","source")
    host=Path.cwd()
    out=Path(os.environ["RUNNER_TEMP"])/"original-assertion-output"
    records=out/"processes"
    records.mkdir(parents=True)
    pin=json.loads((host/"Meta/tools-release.json").read_bytes())
    fixture=prepare(host,out,mode,head,pin)
    path=fixture/support
    orig=path.read_text()
    observed=tap(orig)
    path.write_text(observed)
    inputs={}
    results={}
    for project, cls, method in cases:
        project_dir=Path("tools/tests")/project
        caller=project_dir/(cls+".cs")
        inputs[str(caller)]=sha((fixture/caller).read_bytes())
        results_dir=out/project/"results"
        results_dir.mkdir(parents=True)
        command=["make","-C",str(fixture/"tools"),"test","TEST_PROJECT="+str(fixture/project_dir/(project+".csproj")),
                 "TEST_FILTER=FullyQualifiedName~"+cls+"."+method]
        env=os.environ|{"SOLUTION_ASSERTION_ORIGINALS":str(records),"TEST_RESULTS_DIRECTORY":str(results_dir)}
        if mode=="source":
            env["TMPDIR"]=str(Path(os.environ["RUNNER_TEMP"])/"solution-qualification-checkouts")
        with (results_dir.parent/"make.log").open("wb") as stream:
            result=subprocess.run(command,cwd=fixture,env=env,stdout=stream,stderr=subprocess.STDOUT)
        results[project]={"exit":result.returncode,"command":command}
    captured={}
    for file in records.glob("*.json"):
        data=json.loads(file.read_bytes())
        cmd=data["command"]
        key=next((arg for arg in cmd if arg.startswith("ATOM_ID=")),None) or next(x for x in cmd if x in ("lean","lean-cache-ensure"))
        assert key not in captured
        captured[key]=file.name
        base64.b64decode(data["stdout"],validate=True)
        base64.b64decode(data["stderr"],validate=True)
    rows={}
    for trx in out.rglob("*.trx"):
        for row in ET.parse(trx).findall(".//{*}UnitTestResult"):
            ident=row.get("testId")
            if ident in expected:
                rows[ident]={"name":row.get("testName"),"outcome":row.get("outcome"),"message":row.findtext("./{*}Output/{*}ErrorInfo/{*}Message")}
    facts={"head":head,"mode":mode,"pin":pin,"inputs":inputs,"support":support,"before":sha(orig.encode()),
           "after":sha(observed.encode()),"cases":results,"rows":rows,"captures":captured}
    (out/"result.json").write_text(json.dumps(facts,indent=2)+"\n")
    assert set(captured)=={"ATOM_ID=","ATOM_ID=none","ATOM_ID=atom-1","lean","lean-cache-ensure"} and set(rows)==expected
    assert all(v["outcome"]=="Failed" for v in rows.values()) and all(x["exit"]==2 for x in results.values())

if __name__=="__main__":
    run()
