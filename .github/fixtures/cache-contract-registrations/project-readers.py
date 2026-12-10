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
"""Replay the documented solution builds and the WorkflowScript recipe reader."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
from managed_build_guide import build_invocation


def exercise_readers(host, out, spec, env):
    build = spec["managed_build"]
    path = build["path"]
    assert not any(os.path.lexists(host/p) for p in ("tools", "Meta/tools-release.json", "build/tools-releases"))
    assert (host/"Meta/current-admission/mise.toml").is_file()
    spec_text = (host/"docs/develop/spec/golden-ledger-repo-spec.md").read_text()
    guide = (host/"docs/CONTRIBUTING.md").read_text()
    snippet, pins = build_invocation(spec_text, guide)
    target = host.parent/"trureturing-tools-build"
    assert not os.path.lexists(target)
    results = {}

    def run(label, cmd, cwd, projects=None):
        process = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, timeout=1800)
        (out/(label+".stdout")).write_bytes(process.stdout)
        (out/(label+".stderr")).write_bytes(process.stderr)
        names = sorted(set(n.decode() for n in re.findall(rb"^  (.+?) -> .+/bin/Release/net10\.0/",process.stdout,re.M)))
        if projects is not None:
            assert process.returncode == 0 and len(names) == projects, (label, process.returncode, names, process.stderr[-1600:])
            assert b"0 Warning(s)" in process.stdout and b"0 Error(s)" in process.stdout
        return {"exit":process.returncode, "projects":names}

    with TemporaryDirectory(dir=host.parent) as tempdir:
        temp = Path(tempdir)
        for edition, (tag, commit, count) in pins.items():
            source = snippet if edition=="229" else "\n".join(
                ["tools_tag="+tag, "tools_commit="+commit, *snippet.splitlines()[2:]])
            results[edition] = phases = {}
            phases["present"] = run(edition+"-present", ["sh","-ec",source], host, count)
            assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=target,text=True).strip()==commit
            member = target/path
            assert sha256(member.read_bytes()).hexdigest()==build["digest"]
            command = ["make","-C","tools","dotnet"]
            phases["wrong-project"] = run(edition+"-wrong-project",command+["DOTNET_PROJECT=tools/Missing-Project.csproj"],target)
            assert phases["wrong-project"]["exit"]==2
            wrong = (out/(edition+"-wrong-project.stdout")).read_bytes()+(out/(edition+"-wrong-project.stderr")).read_bytes()
            assert b"MSB1009" in wrong and b"Missing-Project.csproj" in wrong
            saved = temp/(edition+"-dotnet-build.sh")
            member.rename(saved)
            try:
                phases["withheld"] = run(edition+"-withheld",command,target)
                assert phases["withheld"] == {"exit":2,"projects":[]}
                assert b"dotnet-build.sh" in (out/(edition+"-withheld.stderr")).read_bytes()
            finally:
                saved.rename(member)
            phases["restored"] = run(edition+"-restored",command,target,count)
            assert phases["restored"]==phases["present"]
            assert sha256(member.read_bytes()).hexdigest()==build["digest"]
            target.rename(temp/edition)
        private = {name:str(temp/name.lower()) for name in ("CONFIG","CACHE","DATA","STATE")}
        local = env | {"MISE_"+key+"_DIR":value for key,value in private.items()}
        mise = ["mise","--quiet","-C",str(host/"Meta/admission-test-project")]
        subprocess.run([*mise,"install","http:trureturing-admission"],cwd=host,env=local,check=True)
        program = Path(subprocess.check_output([*mise,"which","trureturing-admission","--tool","http:trureturing-admission"],
                                              cwd=host,env=local,text=True).strip()).resolve(strict=True)
        assert program.is_relative_to(private["DATA"])
        installed = program.parent/"project-tests/workflow/tools"
        makefile = installed/"Makefile"
        original = makefile.read_bytes()
        assert original.count(b"$(HERE)/scripts/dotnet-build.sh")==1
        assert not (installed/"scripts/dotnet-build.sh").exists()
        config = build["workflow"]
        def workflow(label, count):
            return check_project(host,out,local,"StrataLint.WorkflowScript.Tests",config["filter"],"WorkflowScript-"+label,count)
        present = workflow("present",1)
        assert present["tests"]==config["tests"]
        try:
            makefile.write_bytes(original.replace(b"$(HERE)/scripts/dotnet-build.sh",b"$(HERE)/scripts/replaced-build.sh"))
            withdrawn = workflow("withheld",0)
            assert withdrawn["exit"]!=0
            assert not withdrawn["tests"] or all(row[1]=="Failed" for row in withdrawn["tests"].values())
        finally:
            makefile.write_bytes(original)
        restored = workflow("restored",1)
        assert present==restored
        results["WorkflowScript"] = dict(present=present,withheld=withdrawn,restored=restored)
    (out/"managed-build-154.json").write_text(json.dumps(dict(tree=spec["selected_tree"],script=build["digest"],
        results=results),indent=2)+"\n")

exercise_readers(Path.cwd(),Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations',spec,os.environ | {'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(Path.cwd()),'MISE_CEILING_PATHS':str(Path.cwd().parent)})
