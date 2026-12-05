"""Execute the real source step from each checkout and retain its GitHub outputs."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

cfg = json.loads(os.environ["SOURCE_REVISIONS"])
out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
out.mkdir(exist_ok=True)
env = os.environ | {"MISE_ACTIVATE_AGGRESSIVE":"1"}
def git(*args):
    return subprocess.check_output(["git",*args])
def switch(sha):
    git("switch","--quiet","--detach",sha)
def command():
    code = 'require "yaml"; w=YAML.load_file(ARGV[0]); print w.fetch("jobs").fetch("source").fetch("steps").find { |s| s["id"] == "prefix" }.fetch("run")'
    return subprocess.check_output(["ruby","-e",code,".github/workflows/ci-current.yml"])
def run(label, base, changed=None, warm=False):
    body = command()
    this = out/label
    this.mkdir()
    pathfile = this/"paths.nul"
    pathfile.write_bytes(git("diff","--name-only","-z",base,"HEAD") if changed is None else changed)
    budget = this/"allowance"
    subprocess.run(["mise","-C","Meta/ci-unit-definition","exec","http:chrono-ci","--","chrono-ci","budget-seconds","restore",budget,"7200","7200.0"],check=True,env=env,capture_output=True)
    output = this/"github-output"
    ctx = env | {"CI_CHANGED_PATHS_FILE":str(pathfile),"CI_BASE":base,"JUDGE_HIT":"true" if warm else "false",
                 "STRATALINT_CI_COMPUTE_BUDGET":str(budget),"GITHUB_OUTPUT":str(output)}
    p = subprocess.run(["bash","-e","-o","pipefail","-c",body],env=ctx,capture_output=True)
    (this/"stdout").write_bytes(p.stdout)
    (this/"stderr").write_bytes(p.stderr)
    (this/"command.sh").write_bytes(body)
    reports = [json.loads(x) for x in p.stdout.splitlines() if x.startswith(b'{"executed":')]
    rows[label] = {"exit":p.returncode,"outputs":dict(x.split("=",1) for x in output.read_text().splitlines()),
        "sha":git("rev-parse","HEAD").decode().strip(), "base":base,"paths":pathfile.read_bytes().decode().split("\0")[:-1],
        "report_sha256":[hashlib.sha256(json.dumps(item,sort_keys=True,separators=(",",":")).encode()).hexdigest() for item in reports],
        "executed":[i["executed"] for i in reports],"counts":[len(i["diagnostics"]) for i in reports]}
    print(label, rows[label],flush=True)
    (out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
def edit(rev, count):
    switch(rev)
    with open(".editorconfig","ab") as f:
        f.write(b"\n" + b"# protected source comparison\n"*count)
    git("add",".editorconfig")
    git("-c","user.name=CI fixture","-c","user.email=fixture@localhost","commit","--quiet","-m","Exercise a selected registered source material")
rows = {}
for name in ("original","retired"):
    switch(cfg[name])
    run(name+"-pin-removal",cfg["base" if name=="original" else "head"])
assert not Path("tools").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
switch(cfg["retired"])
run("warm",cfg["head"],warm=True)
run("unselected",cfg["head"],b"")
run("unreadable","e"*40,b"Meta/tools-release.json\0")
edit(cfg["retired"],1002)
run("retired-limit",cfg["retired"])
assert not list(Path("build/tools-releases").glob("*.tar.gz"))
for key in ("base","head"):
    switch(cfg[key])
    subprocess.run(["python3",".github/scripts/install-tools.py"],check=True)
    digest=json.loads(Path("Meta/tools-release.json").read_bytes())["sha256"]
    assert Path("tools/.release-sha256").read_text().strip()==digest
    with (Path("build/tools-releases")/(digest+".tar.gz")).open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()==digest
    for case,count in (("accepted",1),("limit",1002)):
        edit(cfg[key],count)
        run(key+"-"+case,cfg[key])
expected={"original-pin-removal":(1,"judge-failed","true"),"retired-pin-removal":(0,"accepted","true"),
          "warm":(0,"accepted","true"),"unselected":(0,"not-applicable","true"),"unreadable":(2,"infrastructure","true"),
          "retired-limit":(1,"rejected","false"),"base-accepted":(0,"accepted","true"),"head-accepted":(0,"accepted","true"),
          "base-limit":(1,"rejected","false"),"head-limit":(1,"rejected","false")}
assert set(rows)==set(expected)
for name,(code,status,continuation) in expected.items():
    row=rows[name]
    assert row["exit"]==code and row["outputs"]=={"source_status":status,"continuation":continuation},(name,row)
for first,second in [("base-accepted","head-accepted"),("base-limit","head-limit"),("retired-pin-removal","warm")]:
    assert rows[first]["report_sha256"] and rows[first]["report_sha256"]==rows[second]["report_sha256"]
