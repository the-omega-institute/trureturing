"""Read and validate ordinary topology measurements from the untouched Make streams."""
from importlib import import_module
from pathlib import Path
import json
import os
import re
import subprocess

from topology_provenance import PIN, CACHE, audit, authenticate_bindings, close_watch, sha, watch

CHECKS = ("source", "lean-plan", "pr-lean", "current", "filemap", "omega-consumer", "local-gate")
TAGS = {b"CI_LOCAL ": "plans", b"CI_CHECK ": "checks", b"CI_COMMAND ": "commands",
        b"LEAN_INSPECTOR_STAGE ": "stages"}


def write(path, data):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    tmp.replace(path)


def tagged(lines, tag):
    return [json.loads(line[len(tag):]) for line in lines if line.startswith(tag)]


def git(host, *args):
    return subprocess.check_output(["git","-C",host,*args],text=True).strip()


def record(out, label, argv, rc):
    stream = out/(label+".stdout")
    lines = stream.read_bytes().splitlines()
    payload = {key:tagged(lines,tag) for tag,key in TAGS.items()}
    return payload | dict(argv=argv,exit=rc,target_counts=[line.decode() for line in lines if line.startswith(b"CI_PR_LEAN ")],
                          stdout_sha256=sha(stream),stderr_sha256=sha(out/(label+".stderr")))


def run(host, env, out, refs, case, inventory_sha):
    out.mkdir()
    write(out/"refs.json",refs)
    assert git(host,"rev-parse","HEAD") == refs["head"]
    assert not git(host,"status","--porcelain")
    assert not any(os.path.lexists(host/path) for path in ("tools",PIN,CACHE))
    assert not git(host,"ls-files","--","tools",PIN,CACHE)
    observer = watch(host,out)
    try:
        for label, target in (("plan","gate-plan"),("gate","gate")):
            argv = ["make",target,"BASE="+refs["base"],"PURPOSE=pull-request"]
            with (out/(label+".stdout")).open("xb") as a, (out/(label+".stderr")).open("xb") as b:
                result = subprocess.run(argv,cwd=host,env=env,stdout=a,stderr=b)
            write(out/(label+".json"),record(out,label,argv,result.returncode)|{"refs":refs})
        import_module("capture-bindings").capture(host,env,out,refs)
    finally:
        close_watch(observer)
    assert not git(host,"status","--porcelain"), "gate changed tracked files"
    provenance = audit(host,out,env)
    provenance["bound_components"] = authenticate_bindings(
        host,out,case,Path(env["TOPOLOGY_ARCHIVE_CACHE"]),inventory_sha,env)
    provenance["binding_trace"] = load(out/"bindings.json")
    provenance["binding_events_sha256"] = sha(out/"materials.jsonl")
    write(out/"provenance.json",provenance)


def load(path):
    return json.loads(path.read_bytes())


def validate(out, refs, candidate_tree, caller_version, case):
    assert load(out/"refs.json") == refs
    stored = {label:load(out/(label+".json")) for label in ("plan","gate")}
    rows = {}
    for label, target in (("plan","gate-plan"),("gate","gate")):
        value = stored[label]
        argv = ["make",target,"BASE="+refs["base"],"PURPOSE=pull-request"]
        assert value["refs"] == refs and value["argv"] == argv
        observed = record(out,label,argv,value["exit"])
        assert all(observed[key] == value[key] for key in value.keys() - {"refs"}), label
        rows[label] = observed
    assert rows["plan"]["exit"] == 0
    plan, = rows["plan"]["plans"]
    assert rows["gate"]["plans"] == [plan]
    assert plan["base"] == refs["base"] and plan["candidate"] == candidate_tree
    assert plan["purpose"] == "pull-request"
    assert plan["hits"]["current"] and plan["source-delta"] and plan["report"] and plan["delta"]
    gate = rows["gate"]
    assert tuple(row["check"] for row in gate["checks"]) == CHECKS
    assert gate["target_counts"] == ["CI_PR_LEAN report_targets=0 program_targets=0"]
    invoke, = [row for row in gate["commands"] if row["check"] == "pr-lean"]
    assert f"/{caller_version}/trureturing-ci-check" in invoke["argv"][0], invoke
    exits = {row["check"]:row["raw_exit"] for row in gate["checks"]}
    assert exits["source"] == exits["lean-plan"] == 0
    raw = (out/"gate.stdout").read_bytes()+b"\n"+(out/"gate.stderr").read_bytes()
    make_error = re.search(rb"(?m)^make(?:\[\d+\])?: \*\*\* [^\n]*gate[^\n]* Error (\d+)\b",raw)
    if exits["local-gate"] == 0:
        assert gate["exit"] == 0 and make_error is None
    else:
        assert gate["exit"] == 2 and make_error and int(make_error[1]) == exits["local-gate"]
    if case == "candidate":
        assert exits["pr-lean"] == exits["current"] == 0, exits
    elif case != "original":
        assert exits["pr-lean"] != 0 and exits["current"] != 0, exits
        signatures = {
            "previous-caller": b"tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll",
            "previous-runtime": b"INFRASTRUCTURE_FAILURE USAGE",
            "without-project-inventory": b"engineering project",
        }
        assert signatures[case] in raw, (case,signatures[case])
    provenance = load(out/"provenance.json")
    trace = provenance["binding_trace"]
    trace_dir = out/"binding-trace" if (out/"binding-trace").is_dir() else out
    assert trace == load(trace_dir/"bindings.json") and trace["exit"] == 0
    assert sha(trace_dir/"materials.jsonl") == provenance["binding_events_sha256"]
    for stream in ("stdout","stderr"):
        assert sha(trace_dir/("bindings."+stream)) == trace[stream+"_sha256"]
    assert load(trace_dir/"bindings.stdout") == trace["paths"]
    assert invoke["argv"][0] == trace["paths"]["caller"]
    source, = [row for row in gate["commands"] if row["check"] == "source"]
    assert source["argv"][0] == trace["paths"]["TRURETURING_SOURCE_ADMISSION"]
    assert all(trace["file_sha256"][name] == evidence["sha256"]
               for name,evidence in provenance["bound_components"].items())
    return dict(refs=refs,exit=gate["exit"],checks=gate["checks"],selection=plan,
                target_counts=gate["target_counts"],stages=gate["stages"],commands=gate["commands"],
                stdout_sha256=gate["stdout_sha256"],
                stderr_sha256=gate["stderr_sha256"],provenance=provenance)
