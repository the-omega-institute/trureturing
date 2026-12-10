"""Exercise the archived CLI import and the independently issued hosted workflow step."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import textwrap

CALLER="tools/scripts/workflow/ci_pr_lean.py"
PROFILE="Meta/hosted-lean-cache-scope/mise.toml"
FLOW=".github/workflows/ci-current.yml"
MODULE="D5.S0.Tower.GoldenGapWord"
PLANS={"program":dict(targets=[],programs=[MODULE],cache_suites=[]),
       "empty":dict(targets=[],programs=[],cache_suites=[]),
       "bad-suite":dict(targets=[],programs=[],cache_suites=["unsupported-scope-suite"])}
ERROR=b"unknown Lean cache suites: unsupported-scope-suite"
sha=lambda data:hashlib.sha256(data).hexdigest()

def invoke(label,argv,folder,env):
    p=subprocess.run(argv,env=env,capture_output=True,timeout=600)
    for key in ("stdout","stderr"):
        (folder/(label+"."+key)).write_bytes(getattr(p,key))
    return p

def hydrate_interface(root,out,env):
    paths = out / "toolchain-path"
    subprocess.run(["mise", "-C", "Meta/analysis-toolchain", "exec", "http:trureturing-lean-toolchain",
                    "http:elan-init", "--", "/usr/bin/env", "-C", str(root), "trureturing-lean-toolchain",
                    "lean-toolchain", "--github-path", paths], cwd=root, env=env, check=True)
    env = env | {"PATH": paths.read_text().splitlines()[-1] + os.pathsep + env["PATH"]}
    subprocess.run(["lake", "-d", "Reg", "env", "true"], cwd=root, env=env, check=True)
    return env

def historical(root,out,env,config):
    env=hydrate_interface(root,out,env)|{"PYTHONDONTWRITEBYTECODE":"1"}
    assert sha((root/CALLER).read_bytes())==config["scope"]["caller"]
    def one(case,label):
        dest=out/label;dest.mkdir()
        plan=dest/"plan.json";plan.write_text(json.dumps(PLANS[case]))
        report=dest/"selection.json"
        p=invoke("cli",[sys.executable,"-B",CALLER,dest/"unused","--read-plan",plan,"--cache-targets","--report-selection",report],dest,env)
        return p, json.loads(report.read_bytes()) if report.is_file() else None
    selected,report=one("program","legacy")
    assert selected.returncode==0 and selected.stdout.decode().splitlines()==[MODULE] and report=={"roots":[],"members":[]},selected.stderr[-1000:]
    invalid,_=one("bad-suite","legacy-invalid")
    assert invalid.returncode==2 and ERROR in invalid.stderr, invalid.stderr[-900:]
    old=root/config["pattern"]; held=out/"held-scope"
    old.rename(held)
    try:
        missing,_=one("program","legacy-withdrawn")
        assert missing.returncode!=0 and b"No module named 'lean_ci_cache_scope'" in missing.stderr, missing.stderr[-1000:]
        empty,empty_report=one("empty","legacy-empty")
        assert empty.returncode==0 and empty.stdout.strip()==b"" and empty_report=={"roots":[],"members":[]}
    finally:
        held.rename(old)
    restored,restored_report=one("program","legacy-restored")
    assert (restored.returncode,restored.stdout,restored_report)==(0,selected.stdout,report)
    (out/"historical-scope.json").write_text(json.dumps(dict(module=MODULE,exits=[0,2,missing.returncode,0,0],caller=config["scope"]["caller"]))+"\n")

def step(flow):
    code=flow.split("      - id: cache_scope\n",1)[1].split("      - id: report_cache\n",1)[0]
    return textwrap.dedent(code.split("        run: |\n",1)[1]).strip()+"\n"

def retired(root,out,config):
    out.mkdir(); proof=config["scope"]; pin=root/PROFILE
    checked=pin.read_bytes()
    command=step((root/FLOW).read_text())
    assert checked.decode()==proof["installed"] and command==proof["step"]
    shell=out/"workflow.sh";shell.write_text(command)
    env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root.parent),MISE_ACTIVATE_AGGRESSIVE="1",GITHUB_WORKSPACE=str(root),PYTHONDONTWRITEBYTECODE="1")
    env=hydrate_interface(root,out,env)
    def one(label,case,event):
        tmp=out/label;tmp.mkdir()
        (tmp/"current-lean-plan.json").write_text(json.dumps(PLANS[case]))
        exported=tmp/"github-output";exported.touch()
        p=invoke("step",["bash","-e","-o","pipefail",shell],tmp,env|dict(RUNNER_TEMP=str(tmp),GITHUB_OUTPUT=str(exported),GITHUB_EVENT_NAME=event))
        target=tmp/"lean-cache-targets";report=tmp/"lean-report-selection.json"
        return dict(exit=p.returncode,targets=target.read_text().splitlines(),report=json.loads(report.read_bytes()) if report.is_file() else None,
                    outputs=exported.read_text().replace(str(tmp),"$RUNNER_TEMP"))
    rows={}
    try:
        for name,case,event in (("selected-pr","program","pull_request"),("selected-push","program","push"),
                                ("selected-empty","empty","pull_request"),("selected-invalid","bad-suite","pull_request")):
            rows[name]=one(name,case,event)
        pin.write_text(proof["previous"])
        rows["withdrawn"]=one("withdrawn","program","pull_request")
    finally:
        pin.write_bytes(checked)
    rows["restored"]=one("restored","program","pull_request")
    verify_evidence(rows,out,proof)
    (out/"current-scope.json").write_text(json.dumps(rows)+"\n")

def verify_evidence(rows,out,bound):
    empty={"roots":[],"members":[]}
    pr=dict(exit=0,targets=[MODULE],report=empty,outputs="targets-file=$RUNNER_TEMP/lean-cache-targets\n")
    assert rows["selected-pr"]==rows["restored"]==pr,rows
    assert rows["selected-push"]==pr|dict(report=None)
    assert rows["selected-empty"]==dict(exit=0,targets=[],report=empty,outputs="")
    assert rows["selected-invalid"]["exit"]==2 and ERROR in (out/"selected-invalid/step.stderr").read_bytes()
    assert rows["withdrawn"]["exit"]==2 and b"Usage: trureturing-compiled-judge-runtime" in (out/"withdrawn/step.stderr").read_bytes()
    assert (out/"workflow.sh").read_text()==bound["step"]

def historical_check(archive,config,runner):
    row=json.loads(archive.read("historical-scope.json"))
    assert row==dict(module=MODULE,exits=[0,2,1,0,0],caller=config["scope"]["caller"])
    assert archive.read("legacy/cli.stdout")==archive.read("legacy-restored/cli.stdout")== (MODULE+"\n").encode()
    assert ERROR in archive.read("legacy-invalid/cli.stderr")
    assert b"No module named 'lean_ci_cache_scope'" in archive.read("legacy-withdrawn/cli.stderr")
