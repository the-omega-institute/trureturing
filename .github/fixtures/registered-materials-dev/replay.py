"""Replay the public report entry with the same Blueprint content in three revisions."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
base=os.environ['TEST_HOST_BASE']
head=os.environ['TEST_HOST_CANDIDATE']
fallback=os.environ['TEST_HOST_ROLLBACK']
stage=os.environ['TOOLS_PR']
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
documents=['Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs']
if stage=='155':
    documents.extend(['Blueprint/D5/S3/Analytic/PowerSeries/DottieInverseSeries.scribe.cs',
                      'Blueprint/D5/S3/Analytic/PowerSeries/ScalarComposition.scribe.cs'])
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def run(*cmd,**kw):return subprocess.run(cmd,check=True,**kw)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def select():
    assert git('rev-parse','HEAD')==head and git('rev-parse','HEAD^')==base
    run('make','install-tools')
    run('make','-C','tools','dotnet','DOTNET_PROJECT=tools/StrataLint.Cli/StrataLint.Cli.csproj')
    paths=out/'paths';paths.write_bytes(b''.join(p.encode()+b'\0' for p in documents))
    plan=out/'scope.json'
    if Path('Meta/hosted-lean-cache-scope/mise.toml').is_file():
        env=os.environ | {'MISE_ACTIVATE_AGGRESSIVE':'1'}
        with plan.open('wb') as f:
            run('mise','-C','Meta/ci-unit-definition','exec','http:trureturing-scribe-lean-inputs','--','/usr/bin/env','-C',root,
                'trureturing-scribe','lean-inputs','--affected','--paths-from',paths,'--base',base,stdout=f,env=env)
        with (out/'cache-targets.txt').open('wb') as f:
            run('mise','-C','Meta/hosted-lean-cache-scope','exec','http:trureturing-compiled-judge-runtime','--','/usr/bin/env','-C',root,
                'trureturing-compiled-judge-runtime','cache-scope',root,plan,stdout=f,env=env)
    else:
        run(sys.executable,'tools/scripts/workflow/ci_pr_lean.py',paths,'--base',base,'--write-plan',plan)
        with (out/'cache-targets.txt').open('wb') as f:
            run(sys.executable,'tools/scripts/workflow/ci_pr_lean.py',paths,'--cache-targets','--read-plan',plan,stdout=f)
    scope=json.loads(plan.read_bytes())
    assert set(documents)<=set(scope['paths']) and scope['targets']
    assert (out/'cache-targets.txt').stat().st_size>0
def hosted_script():
    import textwrap
    workflow=Path(".github/workflows/ci-current.yml").read_text()
    job=workflow.split("      - id: pr_lean\n",1)[1].split("\n      - ",1)[0]
    assert job.count("        run: |\n")==1
    script=textwrap.dedent(job.split("        run: |\n",1)[1])
    runner = '"$plan_runner"' if 'plan_runner=$(mise -q -C Meta/hosted-plan-runner ' in script else 'trureturing-ci-check'
    assert script.count(runner+' current pr-lean --scope-file "$RUNNER_TEMP/current-lean-plan.json"')==1
    return script

def exercise():
    import tarfile
    import tempfile
    assert os.environ.get("GITHUB_ACTIONS")=="true"
    descriptor=Path("Meta/registered-check-materials/mise.toml")
    plan=json.loads((out/"scope.json").read_bytes())
    shutil.copy(out/"scope.json",Path(os.environ["RUNNER_TEMP"])/"current-lean-plan.json")
    inputs={name:Path(name).read_bytes() for name in documents}
    assert git("rev-parse","HEAD")==head
    import tomllib
    release=tomllib.loads(descriptor.read_text())["tools"]["http:trureturing-ci-check"]
    asset=release["platforms"]["linux-arm64"]
    archive=out/"selector.tar.gz"
    env=os.environ|{"MISE_ACTIVATE_AGGRESSIVE":"1","GITHUB_WORKSPACE":str(root)}
    run("curl","--fail","--silent","--show-error","--location",asset["url"],"-o",archive)
    assert "sha256:"+sha(archive.read_bytes())==asset["checksum"]
    with tarfile.open(archive) as package:
        binary=package.extractfile("trureturing-ci-check").read()
    selector=Path(subprocess.check_output(["mise","-q","-C",str(descriptor.parent),"exec","http:trureturing-ci-check",
        "--","/usr/bin/which","trureturing-ci-check"],text=True,env=env).strip()).resolve()
    assert selector.is_file() and selector.read_bytes()==binary
    real=selector.with_name(selector.name+".verified-164")
    assert not real.exists()
    # This job has its own installation. Record only rule IDs and digests, then forward the original bytes.
    shim=("#!"+sys.executable+"\nimport hashlib,json,os,subprocess,sys\n"
          "payload=sys.stdin.buffer.read()\n"
          "proc=subprocess.run(["+repr(str(real))+",*sys.argv[1:]],input=payload,capture_output=True)\n"
          "with open(os.environ['CHECK_MATERIAL_TRACE'],'a') as out:\n"
          "    out.write(json.dumps([*sys.argv[1:],proc.returncode,hashlib.sha256(payload).hexdigest(),hashlib.sha256(proc.stdout).hexdigest()])+'\\n')\n"
          "sys.stdout.buffer.write(proc.stdout)\nsys.stderr.buffer.write(proc.stderr)\nsys.exit(proc.returncode)\n")
    rows=[]
    selector.rename(real)
    try:
        selector.write_text(shim);selector.chmod(0o755)
        for mode,rev in (("original",base),("candidate",head),("rollback",fallback),("restored",head)):
            run("git","switch","--quiet","--detach",rev)
            assert not git("status","--porcelain") and all(Path(p).read_bytes()==v for p,v in inputs.items())
            run("make","install-tools")
            run("make","-C","tools","dotnet","DOTNET_PROJECT=tools/StrataLint.Cli/StrataLint.Cli.csproj")
            for name,data in inputs.items():
                Path(name).write_bytes(data+b"\n")
            try:
                assert set(git("diff","--name-only").splitlines())==set(inputs)
                settings=env|{"STRATALINT_RUNNER_DIAGNOSTICS":"false","CI_BASE":rev,"CI_CHANGED_PATHS_FILE":str(out/"paths"),
                          "STRATALINT_CI_COMPUTE_BUDGET":str(out/(mode+"-budget"))}
                run("mise","-C","Meta/ci-unit-definition","exec","http:chrono-ci","--","chrono-ci","budget-seconds",
                    "restore",settings["STRATALINT_CI_COMPUTE_BUDGET"],"7200","7200.0",env=settings)
                entries={}
                for key,args in (("make",["make","test","BASE=HEAD"]),("hosted",["bash","-eo","pipefail","-c",hosted_script()])):
                    trace=out/(mode+"-"+key+"-calls.jsonl")
                    log=out/(mode+"-"+key+".stdout")
                    with log.open("wb") as stdout,(out/(mode+"-"+key+".stderr")).open("wb") as stderr:
                        result=subprocess.run(args,env=settings|{"CHECK_MATERIAL_TRACE":str(trace)},stdout=stdout,stderr=stderr)
                    assert result.returncode==0,(mode,key,result.returncode)
                    lines=log.read_bytes().splitlines()
                    reports=[json.loads(l) for l in lines if l.startswith(b"{") and b'"executed"' in l]
                    assert reports and {"SL-003","SL-015"}<=set(reports[0]["executed"])
                    phases=[json.loads(l.split(b" ",1)[1]) for l in lines if l.startswith(b"LEAN_INSPECTOR_STAGE ")]
                    assert [(v["phase"],v["status"]) for v in phases]==[("prepare","passed"),("report","passed")]
                    expected=f"CI_PR_LEAN report_targets={len(plan['targets'])} program_targets={len(plan['programs'])}"
                    assert [l.decode() for l in lines if l.startswith(b"CI_PR_LEAN ")]==[expected]
                    calls=[json.loads(l) for l in trace.read_bytes().splitlines()] if trace.is_file() else []
                    if mode in ("candidate","restored"):
                        assert {c[1] for c in calls}=={"SL-003","SL-015"} and all(c[0]=="registered-check-materials" and c[2]==0 for c in calls)
                    else:
                        assert not calls
                    entries[key]=dict(calls=calls,admission=[sha(json.dumps(report,sort_keys=True,separators=(",",":")).encode()) for report in reports])
                rows.append(dict(mode=mode,revision=rev,entries=entries,tools=json.loads(Path("Meta/tools-release.json").read_bytes())))
            finally:
                for name,data in inputs.items():Path(name).write_bytes(data)
    finally:
        real.replace(selector)
    assert selector.read_bytes()==binary
    assert rows[0]["tools"]!=rows[1]["tools"]==rows[2]["tools"]==rows[3]["tools"]
    for key in ("make","hosted"):
        assert all(row["entries"][key]["admission"]==rows[0]["entries"][key]["admission"] for row in rows)
        assert [c[1] for c in rows[1]["entries"][key]["calls"]]==[c[1] for c in rows[3]["entries"][key]["calls"]]
    (out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")

if sys.argv[1]=="select":
    select()
elif sys.argv[1]=="exercise":
    exercise()
else:
    raise SystemExit(2)
