"""Read the original TRX from a committed, unfiltered solution execution."""
from collections import Counter
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import xml.etree.ElementTree as ET

def trx(stream):
    counts = {}
    outcomes = Counter()
    projects = set()
    definitions = {}
    executed_ids = set()
    failures = []
    for _, node in ET.iterparse(stream, events=("end",)):
        tag = node.tag.rpartition("}")[2]
        if tag == "Counters":
            counts = {k:int(v) for k,v in node.attrib.items()}
        if tag == "UnitTest":
            if owner := node.get("storage"):
                assembly = Path(owner.replace("\\","/")).name
                projects.add(assembly)
                definitions[node.get("id")] = assembly
            node.clear()
        if tag == "UnitTestResult":
            outcome = node.get("outcome","Unknown")
            outcomes[outcome] += 1
            if outcome != "NotExecuted": executed_ids.add(node.get("testId"))
            if outcome not in ("Passed","NotExecuted"):
                message = node.find(".//{*}Message")
                failures.append({"test":node.get("testName"),"outcome":outcome,
                                 "message":message.text[:720] if message is not None and message.text else ""})
            node.clear()
    return {"counters":counts,"outcomes":dict(outcomes),"assemblies":sorted(projects),"executed_assemblies":sorted({definitions[i] for i in executed_ids if i in definitions}),"failures":failures}

def source_contract(archive,command,candidate,release,original):
    record=json.loads(archive.read("result.json"))
    assert record["revision"]==record["fixture_head"]==candidate["head"]
    assert record["guide_sha256"]==candidate["inputs"]["docs/CONTRIBUTING.md"]
    assert release["source_sha"]==record["source"] and record["makefile"]==original["makefile"] and record["sln"]==original["sln"]
    assert all(record[k] is False for k in ("host_has_tools","host_has_pin","fixture_has_pin"))
    if '--staged --worktree -- tools' in command:
        assert record['indexed'] is True and record['host_index_tools']=='' and record['index_tools'] is None
        assert re.fullmatch('[0-9a-f]{40}',original['tools_tree'])
        assert record['private_tools_tree']==record['source_tree']==original['tools_tree']
    else:
        assert record['index_tools']=='' and not record.get('indexed',False)
    actual = archive.read("commands.sh").decode()
    if "original-guide-command.sh" in archive.namelist():
        assert archive.read("original-guide-command.sh").decode() == command
        final = "  TEST_RESULTS_DIRECTORY="
        stage = '  python3 "$RUNNER_TEMP/cache-fourier-inputs.py" "$solution_checkout" "$host_revision" "$tools_revision" &&\n'
        assert command.count(final) == 1 and actual == command.replace(final, stage + final)
        assert json.loads(archive.read("mathlib-cache.json"))["exit"] == 0
        outputs = json.loads(archive.read("project-outputs.json"))
        assert outputs["before"] == outputs["after"]
    else:
        assert actual == command
    return record


def inventory_digest(identities):
    return hashlib.sha256(json.dumps(identities, sort_keys=True).encode()).hexdigest()


def measured_suite(archive, command, candidate, release, original):
    record = source_contract(archive, command, candidate, release, original)
    files = [name for name in archive.namelist() if name.endswith(".trx")]
    assert sorted(files) == sorted(record["trx"]) and len(files) == len(set(files))
    tests = {}
    assemblies = set()
    launches = set()
    outcomes = Counter()
    for name in files:
        assert re.fullmatch(r"results/invocation\.[^/]+/canonical[^/]*\.trx", name)
        launches.add(PurePosixPath(name).parent)
        with archive.open(name) as stream:
            tree = ET.parse(stream)
        definitions = {unit.get("id"): Path(unit.attrib["storage"].replace("\\", "/")).name.lower()
                       for unit in tree.findall(".//{*}UnitTest")}
        rows = tree.findall(".//{*}UnitTestResult")
        counters = tree.find(".//{*}Counters")
        assert counters is not None and int(counters.attrib["total"]) == len(rows)
        counted = Counter(row.attrib["outcome"] for row in rows)
        assert counted["Passed"] == int(counters.attrib["passed"]) and counted["Failed"] == int(counters.attrib["failed"])
        outcomes.update(counted)
        for row in rows:
            ident = row.attrib["testId"]
            assert ident in definitions and ident not in tests
            tests[ident] = (definitions[ident], row.attrib["testName"], row.attrib["outcome"])
            if row.attrib["outcome"] != "NotExecuted":
                assemblies.add(definitions[ident])
    expected = {Path(project).stem.lower() + ".dll" for project in original["tests"]}
    identities = {ident: row[:2] for ident, row in tests.items()}
    return {"source": record["source"], "exit": record["exit"], "timed_out": record["timed_out"],
            "trx": len(files), "cases": len(tests), "outcomes": dict(outcomes),
            "all_projects_executed": len(launches) == 1 and assemblies == expected,
            "test_inventory_sha256": inventory_digest(identities),
            "test_identities_and_outcomes_sha256": hashlib.sha256(json.dumps(tests, sort_keys=True).encode()).hexdigest()}

def complete_suite(archive,command,candidate,release,original,owners):
    record=source_contract(archive,command,candidate,release,original)
    assert record["exit"]==0 and record["timed_out"] is False
    names=archive.namelist()
    assert len(names)==len(set(names))
    results={n for n in names if n.endswith(".trx")}
    assert results and len(record["trx"])==len(results) and set(record["trx"])==results
    expected={Path(project).stem.lower()+".dll" for project in original["tests"]}
    # A filtered command or one project can produce valid receipts from its own
    # runner. The complete solution must supply results for every test project.
    launches={}
    for name in sorted(results):
        if not re.fullmatch(r"results/invocation\.[^/]+/canonical[^/]*\.trx",name):
            continue
        with archive.open(name) as stream:
            result=trx(stream)
        counts=result["counters"]
        assert not result["failures"] and counts["total"]>0
        assert counts.get("failed",0)==counts.get("error",0)==counts.get("aborted",0)==0
        if counts.get("executed",0)>0:
            group=launches.setdefault(str(PurePosixPath(name).parent),set())
            group.update(a.lower() for a in result["executed_assemblies"])
    assert any(expected<=group for group in launches.values()), sorted((k,len(v)) for k,v in launches.items())
    stdout=archive.read("stdout").decode(errors="replace")
    accepted=set(re.findall(r"^TEST_ASSEMBLY_EVIDENCE_ACCEPTED assembly=(\S+) evidence=trx executed=[1-9]\d*\s*$",stdout,re.M))
    assert accepted==set(owners)
    return {"source":record["source"],"sln":record["sln"],"test_projects":len(expected),"trx":len(results),"required_owners":sorted(accepted)}
