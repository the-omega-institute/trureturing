"""Measure both public FILEMAP entries at each reviewed registration change."""
import json
import os
from pathlib import Path
import platform
import subprocess

fixture = Path(__file__).resolve().parent
plan = json.loads((fixture / "binding.json").read_bytes())
host = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations"
out.mkdir()
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(host.parent),
                    "MISE_ACTIVATE_AGGRESSIVE": "1", "PYTHONDONTWRITEBYTECODE": "1"}

def git(*args, **kwargs):
    return subprocess.check_output(["git", *args], **kwargs).decode().strip()

def measure(label, expected):
    assert not git("status", "--porcelain")
    assert not (host / "tools").exists() and not (host / "Meta/tools-release.json").exists()
    assert not list((host / "build/tools-releases").glob("*.tar.gz"))
    for target, argv in (("direct", ["make", "filemap-conform"]), ("registered", ["make", "ci-unit", "UNIT=filemap"])):
        proc = subprocess.run(argv, cwd=host, env=env, capture_output=True)
        (out / (label + "-" + target + ".stdout")).write_bytes(proc.stdout)
        (out / (label + "-" + target + ".stderr")).write_bytes(proc.stderr)
        lines = (proc.stdout + b"\n" + proc.stderr).splitlines()
        observed = sorted(line.decode() for line in lines if line.startswith(b"FILEMAP-"))
        assert not any(line.startswith(b"INFRASTRUCTURE_FAILURE") for line in lines)
        assert proc.returncode == 2 and observed == sorted(expected), (label,target,len(observed),len(expected))
    assert not git("status", "--porcelain")
    return len(expected)

assert git("rev-parse", "HEAD") == plan["original"]
git("update-ref", "refs/remotes/origin/dev", plan["base"])
from xml.etree import ElementTree
spec = json.loads((fixture / "repositoryconfiguration.json").read_bytes())
for item in plan["steps"]:
    git("apply", "--index", "--", str(fixture / (str(item["pr"]) + ".patch")))
    assert git("write-tree") == item["tree"]
    git("-c", "user.name=Qualification", "-c", "user.email=qualification@localhost",
        "commit", "-qm", "Apply previously qualified cache registration " + str(item["pr"]))
queue = json.loads((fixture/"queue.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == queue["previous_tree"]
git("apply","--index","--",str(fixture/"queue.patch"))
assert git("write-tree") == queue["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost",
    "commit","-qm","Replay the qualified contribution queue registration")
evidence = json.loads((fixture/"evidence.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == evidence["previous_tree"]
git("apply","--index","--",str(fixture/"evidence.patch"))
assert git("write-tree") == evidence["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Apply the released TestEvidence registration")
previous_step = json.loads((fixture/"configuration.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == previous_step["previous_tree"]
git("apply","--index","--",str(fixture/"configuration.patch"))
assert git("write-tree") == previous_step["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Apply the verified Configuration withdrawal")
prev = json.loads((fixture/"filemap.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == prev["previous_tree"]
git("apply","--index","--",str(fixture/"filemap.patch"))
assert git("write-tree") == prev["selected_tree"] == spec["predecessor_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the FileMap withdrawal")
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"repositoryconfiguration-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the adopted project test release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"repositoryconfiguration.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted RepositoryConfiguration registration removal")
spec=json.loads((fixture/"rules.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"rules-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the Rules release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"rules.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted Rules registration removal")
spec=json.loads((fixture/"engine.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"engine-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the Engine release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"engine.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted Engine registration removal")
spec=json.loads((fixture/"repositorycontract.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"repositorycontract-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the RepositoryContract release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"repositorycontract.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted RepositoryContract registration removal")
spec=json.loads((fixture/"resourceobservation.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"resourceobservation-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the ResourceObservation release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"resourceobservation.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted ResourceObservation registration removal")
spec=json.loads((fixture/"repositorytopology.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"repositorytopology-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the RepositoryTopology release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"repositorytopology.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted RepositoryTopology registration removal")
spec=json.loads((fixture/"reportsupervisor.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"reportsupervisor-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the ReportSupervisor release")
assert git("rev-parse","HEAD^{tree}")==spec["previous_tree"]
git("apply","--index","--",str(fixture/"reportsupervisor.patch"))
assert git("write-tree")==spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the ReportSupervisor withdrawal")
batch=json.loads((fixture/"four.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==batch["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"four-pin.toml").read_bytes())
(host/"Makefile").write_bytes((fixture/"four-Makefile").read_bytes())
git("add","--","Makefile","Meta/admission-test-project/mise.toml")
assert git("write-tree")==batch["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Use the released test package")
base=git("rev-parse","HEAD")
def check_projects(label):
    counts = {}
    for project, phases in batch["projects"].items():
        assembly = "StrataLint." + project + ".Tests"
        for mode, expected in phases.items():
            folder = out / (label + "-" + project + "-" + mode)
            args = ["make", "test-project", f"TEST_PROJECT=tools/tests/{assembly}/{assembly}.csproj"]
            if mode == "filtered":
                name, = [row[0] for row in expected["tests"].values()]
                expression = batch.get("filters", {}).get(project, "FullyQualifiedName=" + name)
                args.append("TEST_FILTER=" + expression)
            elif mode == "empty":
                args.append("TEST_FILTER=FullyQualifiedName=Documented.Missing.Scenario")
            result = subprocess.run(args, cwd=host, env=env | {"TEST_RESULTS_DIRECTORY": str(folder)},
                                    capture_output=True, text=True, timeout=900)
            folder.mkdir(parents=True, exist_ok=True)
            (folder / "stdout").write_text(result.stdout)
            (folder / "stderr").write_text(result.stderr)
            trx, = folder.glob("invocation.*/*.trx")
            doc = ElementTree.parse(trx)
            owners = {r.attrib["id"]: Path(r.find("{*}TestMethod").attrib["codeBase"])
                      for r in doc.findall(".//{*}UnitTest")}
            tests = {}
            failures = {}
            for r in doc.findall(".//{*}UnitTestResult"):
                key = r.attrib["testId"]
                assert key not in tests and owners[key].name == assembly + ".dll"
                assert owners[key].parent.parts[-2:] == ("project-tests", "assemblies")
                tests[key] = [r.attrib["testName"], r.attrib["outcome"]]
                if r.attrib["outcome"] == "Failed":
                    failures[r.attrib["testName"]] = r.findtext(".//{*}Message")
            markers = sorted(line for line in (result.stdout + "\n" + result.stderr).splitlines()
                             if line.startswith(("TEST_ASSEMBLY_EVIDENCE_ACCEPTED ", "TEST_EVIDENCE_FAILED ")))
            measured = dict(tests=tests, exit=result.returncode, failures=failures, markers=markers)
            (folder / "observed.json").write_text(json.dumps(measured, indent=2))
            assert measured == expected, (label, project, mode, result.returncode,
                {k:v for k,v in tests.items() if v != expected["tests"].get(k)}, failures, markers)
            counts[project + "/" + mode] = len(tests)
    return counts

git("apply", "--index", "--", str(fixture / batch["states"]["selected"]["patch"]))
assert git("write-tree") == batch["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Apply the Cache.Release cohort")
base = git("rev-parse","HEAD")
combined = json.loads((fixture/"joined-research.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == combined["previous_tree"]
research = __import__("runpy").run_path(str(fixture/"research-exercise.py"))
git("apply", "--index", "--", str(fixture / combined["states"]["selected"]["patch"]))
assert git("write-tree") == combined["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the measured Cache.Release and research tree")
base = git("rev-parse","HEAD")
full = json.loads((fixture/"joint-readers.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == full["previous_tree"]
import runpy
from tempfile import TemporaryDirectory
journals = runpy.run_path(str(fixture/"screening-read.py"))["exercise"]
fixture_readers = runpy.run_path(str(fixture/"research-fixture-read.py"))["exercise"]
git("apply","--index","--",str(fixture/full["states"]["selected"]["patch"]))
assert git("write-tree")==full["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Resume the verified research selection")
base=git("rev-parse","HEAD")
full=json.loads((fixture/"merged-playbook.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==full["previous_tree"]
research_parent_cases=set(batch["cases"])
batch.update(json.loads((fixture/"nine-projects.json").read_bytes()))
assert len(batch["projects"])==9
states = {}
for label, state in full["states"].items():
    git("checkout","--quiet","--detach",base)
    if state["patch"]:
        git("apply","--index","--",str(fixture/state["patch"]))
        assert git("write-tree")==state["tree"]
        git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Measure jointly adopted "+label)
    assert git("rev-parse","HEAD^{tree}") == state["tree"]
    total = measure(label, state["diagnostics"])
    if label == "selected":
        projects = check_projects(label)
        assert projects == {key:value["rows"] for key,value in batch["cases"].items()}
        guide = research["exercise"](fixture,host,out,label)
        assert guide == {"read-research-guide":2}
        journals(host,out/"selected-journals",full["journals"])
        fixture_readers(host,out/"selected-fixtures",full["fixture_sources"])
        with TemporaryDirectory() as directory:
            staging=Path(directory)
            mathlib=staging/"mathlib"
            historic=staging/"old"
            math, = [p for p in json.loads((host/"lake-manifest.json").read_bytes())["packages"] if p["name"]=="mathlib"]
            assert math["rev"] == "56a005855ea17e0b0958f73ec801ae140b0a1679"
            scope="tools/scripts/agent/openproblem/"
            for folder,repo,sha,files in [
                (mathlib,math["url"],math["rev"],["Mathlib"]),
                (historic,"https://github.com/the-omega-institute/trureturing-tools.git",full["oeis"]["old"],
                 [scope+"prereg-readings.sh",scope+"oeis-conjecture-scan.py"])]:
                git("init","-q",str(folder))
                git("-C",str(folder),"fetch","--quiet","--depth=1","--no-tags",repo,sha)
                assert git("-C",str(folder),"rev-parse","FETCH_HEAD")==sha
                git("-C",str(folder),"checkout",sha,"--",*files)
            destination=out/"selected-readings"
            subprocess.run(["python3",str(fixture/"oeis/verify.py"),str(host),str(destination),str(historic),str(mathlib/"Mathlib")],check=True,env=env)
            oeis=json.loads((destination/"accepted.json").read_bytes())
            assert oeis["head"]==git("rev-parse","HEAD")
            assert oeis["pin"]==full["oeis"]["historical_pin"] and oeis["captures"]==full["oeis"]["sha256"]
            assert len(oeis["states"]["selected"])==5
        (out/"nine-project-cases.json").write_text(json.dumps(projects,indent=2))
        (out/"joint-cases.json").write_text(json.dumps(dict(projects={k:v for k,v in projects.items() if k in research_parent_cases},research=guide),indent=2))
    assert not git("status","--porcelain")
    states[label]=dict(tree=state["tree"],count=total,cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=states),indent=2))

comparison_backup=out/"first-comparison"
comparison_backup.mkdir()
for original in list(out.iterdir()):
    if original!=comparison_backup: original.rename(comparison_backup/original.name)
try:
    git("checkout","--quiet","--detach",base)
    git("apply","--index","--",str(fixture/full["states"]["selected"]["patch"]))
    assert git("write-tree")==full["selected_tree"]
    git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select confirmed project and research tree")
    combined_head=git("rev-parse","HEAD")
    support=full["support"]
    assert support["previous_tree"]==full["selected_tree"]
    git("apply","--index","--",str(fixture/support["state"]["patch"]))
    assert git("write-tree")==support["state"]["tree"]
    git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Withdraw the three shared support registrations")
    label="selected"
    observed=measure(label,support["state"]["diagnostics"])
    assert observed==len(support["state"]["diagnostics"])
    system={"Darwin":"macos-26","Linux":"ubuntu-24.04-arm"}[platform.system()]
    inputs=support["inputs"]
    from hashlib import sha256
    projects = check_projects(label)
    assert projects == {key:value["rows"] for key,value in batch["cases"].items()}
    guide = research["exercise"](fixture,host,out,label)
    assert guide == {"read-research-guide":2}
    journals(host,out/"selected-journals",full["journals"])
    fixture_readers(host,out/"selected-fixtures",full["fixture_sources"])
    with TemporaryDirectory() as directory:
        staging=Path(directory)
        mathlib=staging/"mathlib"
        historic=staging/"old"
        math, = [p for p in json.loads((host/"lake-manifest.json").read_bytes())["packages"] if p["name"]=="mathlib"]
        assert math["rev"] == "56a005855ea17e0b0958f73ec801ae140b0a1679"
        scope="tools/scripts/agent/openproblem/"
        for folder,repo,sha,files in [
            (mathlib,math["url"],math["rev"],["Mathlib"]),
            (historic,"https://github.com/the-omega-institute/trureturing-tools.git",full["oeis"]["old"],
             [scope+"prereg-readings.sh",scope+"oeis-conjecture-scan.py"])]:
            git("init","-q",str(folder))
            git("-C",str(folder),"fetch","--quiet","--depth=1","--no-tags",repo,sha)
            assert git("-C",str(folder),"rev-parse","FETCH_HEAD")==sha
            git("-C",str(folder),"checkout",sha,"--",*files)
        destination=out/"selected-readings"
        subprocess.run(["python3",str(fixture/"oeis/verify.py"),str(host),str(destination),str(historic),str(mathlib/"Mathlib")],check=True,env=env)
        oeis=json.loads((destination/"accepted.json").read_bytes())
        assert oeis["head"]==git("rev-parse","HEAD")
        assert oeis["pin"]==full["oeis"]["historical_pin"] and oeis["captures"]==full["oeis"]["sha256"]
        assert len(oeis["states"]["selected"])==5
    (out/"nine-project-cases.json").write_text(json.dumps(projects,indent=2))
    (out/"joint-cases.json").write_text(json.dumps(dict(projects={k:v for k,v in projects.items() if k in research_parent_cases},research=guide),indent=2))
    installations=set()
    dependency="StrataLint.ScriptProcessTestSupport"
    for project in inputs["consumers"]:
        owner="StrataLint."+project+".Tests"
        trx, = (out/("selected-"+project+"-filtered")).glob("invocation.*/*.trx")
        case, = ElementTree.parse(trx).findall(".//{*}TestMethod")
        dll=Path(case.attrib["codeBase"]).resolve(strict=True)
        installations.add(dll.parent)
        deps=json.loads(dll.with_suffix(".deps.json").read_bytes())
        target=deps["targets"][deps["runtimeTarget"]["name"]]
        own, = [v for k,v in target.items() if k.startswith(owner+"/")]
        version=own["dependencies"][dependency]
        assert dependency+".dll" in target[dependency+"/"+version]["runtime"]
    install, = installations
    helper=install/(dependency+".dll")
    digest=sha256(helper.read_bytes()).hexdigest()
    assert digest==inputs["assets"][system]["digest"]
    saved=helper.with_suffix(".withdrawn")
    assert not saved.exists()
    project="StrataLint.HeaderScript.Tests"
    selected = batch["projects"]["HeaderScript"]["filtered"]["tests"]
    key, = selected
    argv=["make","test-project",f"TEST_PROJECT=tools/tests/{project}/{project}.csproj","TEST_FILTER=FullyQualifiedName="+selected[key][0]]
    def invoke(phase):
        folder = out/phase
        folder.mkdir()
        run=subprocess.run(argv,cwd=host,env=env|{"TEST_RESULTS_DIRECTORY":str(folder)},capture_output=True,timeout=240)
        (folder/"stdout").write_bytes(run.stdout)
        (folder/"stderr").write_bytes(run.stderr)
        return run,list(folder.glob("invocation.*/*.trx"))
    helper.rename(saved)
    try:
        missing,files=invoke("withdraw-helper")
        assert missing.returncode != 0 and not helper.exists()
        detail = missing.stdout + missing.stderr + b"".join(file.read_bytes() for file in files)
        assert dependency.encode() in detail, detail[-2000:]
    finally:
        saved.rename(helper)
    restored,files=invoke("restore-helper")
    assert restored.returncode==0 and sha256(helper.read_bytes()).hexdigest()==digest
    trx,=files
    row,=ElementTree.parse(trx).findall(".//{*}UnitTestResult")
    assert (row.attrib["testId"],row.attrib["testName"],row.attrib["outcome"])==(key,*selected[key])
    (out/"support-result.json").write_text(json.dumps(dict(digest=digest,projects=sorted(inputs["consumers"]),
         missing_exit=missing.returncode,restored=1),indent=2))

    assert git("rev-parse","HEAD^{tree}")==support["state"]["tree"] and not git("status","--porcelain")
    git("checkout","--quiet","--detach",combined_head)
    assert git("rev-parse","HEAD^{tree}")==support["previous_tree"]
    assert measure("rollback",full["states"]["selected"]["diagnostics"])==len(full["states"]["selected"]["diagnostics"])
    (out/"support-trees.json").write_text(json.dumps({"selected":support["state"]["tree"],"rollback":support["previous_tree"],"diagnostics":observed}))
finally:
    destination=out/"with-support"
    destination.mkdir()
    for path in list(out.iterdir()):
        if path not in (comparison_backup,destination):path.rename(destination/path.name)
    for path in comparison_backup.iterdir():path.rename(out/path.name)
    comparison_backup.rmdir()
