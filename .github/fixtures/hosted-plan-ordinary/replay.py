"""Run the selected production step for one immutable host in a fresh Actions job."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import textwrap

host=Path.cwd()
tmp=Path(os.environ["RUNNER_TEMP"])
out=tmp/"hosted-plan-results"
out.mkdir(exist_ok=True)
mode=os.environ["HOSTED_PLAN_MODE"]
config=json.loads(os.environ["HOSTED_PLAN_INPUT"])
head=config[{"produce":"base","original":"base","selected":"head","withdrawn":"rollback","retired":"retired","retired-withdrawn":"retired_old","restored":"retired"}[mode]]
def call(*args,env=None,**kw):
    return subprocess.run(list(map(str,args)),cwd=host,env=env,check=True,**kw)
def git(*args):
    return subprocess.check_output(["git",*args],text=True).strip()
def save(p,data):
    (out/p).write_text(json.dumps(data,indent=2)+"\n")
documents=["Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs",
           "Blueprint/D5/S3/Analytic/PowerSeries/DottieInverseSeries.scribe.cs",
           "Blueprint/D5/S3/Analytic/PowerSeries/ScalarComposition.scribe.cs"]
env=os.environ|{"MISE_ACTIVATE_AGGRESSIVE":"1","STRATALINT_RUNNER_DIAGNOSTICS":"false",
                "GITHUB_EVENT_NAME":"pull_request","STRATALINT_CI_COMPUTE_BUDGET":str(out/"budget")}
def mise(profile, *args):
    return ["mise","-C",profile,"exec",*args]
def inputs(name, paths):
    changed=out/(name+".paths")
    changed.write_bytes(b"".join(v.encode()+b"\0" for v in paths))
    plan=out/(name+".plan.json")
    workflow=(host/".github/workflows/ci-current.yml").read_text()
    body=workflow.split("      - id: lean_plan\n",1)[1].split("\n      - ",1)[0]
    command,=[line.removeprefix("        run: ") for line in body.splitlines() if line.startswith("        run: ")]
    budget=out/(name+"-planning-budget")
    settings=env|{"CI_BASE":head,"CI_CHANGED_PATHS_FILE":str(changed),"STRATALINT_CI_COMPUTE_BUDGET":str(budget)}
    call(*mise("Meta/ci-unit-definition","http:chrono-ci","--","chrono-ci","budget-seconds","restore",budget,"7200","7200.0"),env=settings)
    call("bash","-eo","pipefail","-c",command,env=settings)
    (tmp/"current-lean-plan.json").replace(plan)
    return changed,plan

def produce():
    assert git("rev-parse","HEAD")==config["base"] and (host/"Meta/tools-release.json").is_file()
    call("make","install-tools",env=env)
    inputs("readme",["README.md"])
    _,plan=inputs("blueprint",documents)
    data=json.loads(plan.read_bytes())
    assert data["targets"] and sorted(data["paths"])==sorted(documents),data
    save("producer.json",dict(head=config["base"],plans={case:hashlib.sha256((out/(case+".plan.json")).read_bytes()).hexdigest() for case in ("readme","blueprint")}))

def select():
    assert git("rev-parse","HEAD")==head
    cold=mode in ("retired","retired-withdrawn","restored")
    assert (host/"Meta/tools-release.json").is_file()!=cold
    if not cold:
        call("make","install-tools",env=env)
        call("make","-C","tools","dotnet","DOTNET_PROJECT=tools/StrataLint.Cli/StrataLint.Cli.csproj",env=env)
    else:
        assert not (host/"tools/scripts/workflow/ci_pr_lean.py").exists()
        call("make","install-inspector-manifests",env=env)
    source=json.loads((out/"producer.json").read_bytes())
    assert source["head"]==config["base"]
    for case,digest in source["plans"].items():
        assert hashlib.sha256((out/(case+".plan.json")).read_bytes()).hexdigest()==digest
    plan=out/"blueprint.plan.json"
    with (out/"cache-targets.txt").open("wb") as stream:
        call(*mise("Meta/hosted-lean-cache-scope","http:trureturing-compiled-judge-runtime","--","/usr/bin/env","-C",host,
            "trureturing-compiled-judge-runtime","cache-scope",host,plan),env=env,stdout=stream)
def execute():
    assert git("rev-parse","HEAD")==head
    workflow=(host/".github/workflows/ci-current.yml").read_text()
    step=workflow.split("      - id: pr_lean\n",1)[1].split("\n      - ",1)[0]
    script=textwrap.dedent(step.split("        run: |\n",1)[1])
    (out/"step.sh").write_text(script)
    result=[]
    for case in ("readme","blueprint","malformed"):
        changed=out/(("readme" if case=="malformed" else case)+".paths")
        plan=out/(("readme" if case=="malformed" else case)+".plan.json")
        (tmp/"current-lean-plan.json").write_bytes(b"{invalid\n" if case=="malformed" else plan.read_bytes())
        budget=out/(case+"-budget")
        settings=env|{"CI_BASE":head,"CI_CHANGED_PATHS_FILE":str(changed),"STRATALINT_CI_COMPUTE_BUDGET":str(budget)}
        call(*mise("Meta/ci-unit-definition","http:chrono-ci","--","chrono-ci","budget-seconds","restore",budget,"7200","7200.0"),env=settings)
        names=documents if case=="blueprint" else ["README.md"]
        before={name:(host/name).read_bytes() for name in names}
        try:
            for name,raw in before.items():(host/name).write_bytes(raw+b"\n")
            assert set(git("diff","--name-only").splitlines())==set(before)
            with (out/(case+".stdout")).open("wb") as o,(out/(case+".stderr")).open("wb") as e:
                code=subprocess.run(["bash","-eo","pipefail",out/"step.sh"],env=settings,stdout=o,stderr=e).returncode
        finally:
            for name,raw in before.items():(host/name).write_bytes(raw)
        lines=(out/(case+".stdout")).read_bytes().splitlines()
        commands=[json.loads(x.partition(b" ")[2]) for x in lines if x.startswith(b"CI_COMMAND ")]
        scoped,=[cmd for cmd in commands if cmd["check"]=="pr-lean"]
        historical=mode in ("original","withdrawn","retired-withdrawn")
        assert ("tools/scripts/workflow/ci_pr_lean.py" in scoped["argv"])==historical
        assert ("read-lean-plan" in scoped["argv"])!=historical
        assert (code==0)==(case!="malformed" and mode!="retired-withdrawn"),(case,mode,code)
        markers=[l.decode() for l in lines if l.startswith(b"CI_PR_LEAN ")]
        if code==0:
            decoded=json.loads(plan.read_bytes())
            assert markers==[f"CI_PR_LEAN report_targets={len(decoded['targets'])} program_targets={len(decoded['programs'])}"]
        reports=[json.loads(l) for l in lines if l.startswith(b"{") and b'"executed"' in l]
        if code==0:assert reports and {"SL-003","SL-015"} <= set(reports[0]["executed"])
        phases=[json.loads(l.partition(b" ")[2]) for l in lines if l.startswith(b"LEAN_INSPECTOR_STAGE ")]
        if case=="blueprint" and not code:
            assert any(v["phase"]=="prepare" and v["status"]=="passed" for v in phases)
            assert any(v["phase"]=="report" and v["status"]=="passed" for v in phases)
        assert 0 < float(budget.read_text()) < 7200
        result.append(dict(case=case,exit=code,plan=hashlib.sha256(plan.read_bytes()).hexdigest(),markers=markers,
            admission=[hashlib.sha256(json.dumps(r,sort_keys=True,separators=(",",":")).encode()).hexdigest() for r in reports],
            phases=[(v["phase"],v["status"]) for v in phases],commands=commands,budget=budget.read_text().strip()))
        save("results.json",dict(mode=mode,head=head,rows=result))
    if mode in ("retired","retired-withdrawn","restored"):
        assert not (host/"tools/scripts/workflow/ci_pr_lean.py").exists() and not (host/"Meta/tools-release.json").exists()
if __name__=="__main__":
    {"produce":produce,"select":select,"exercise":execute}[sys.argv[1]]()
