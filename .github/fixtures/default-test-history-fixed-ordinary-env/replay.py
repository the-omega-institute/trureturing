"""Exercise the unmodified host entry and its historical archive decisions."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

cfg = json.loads(os.environ["HISTORY_REFS"])
host = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
out.mkdir(exist_ok=True)
env = os.environ.copy()
for key in ("BASE", "CHECK_BASE", "TRURETURING_ADMISSION", "TRURETURING_SCRIBE_PROJECTION"):
    env.pop(key, None)
env.update(MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_CEILING_PATHS=str(host.parent), SCRIBE_DOTNET=shutil.which("dotnet"))
def git(*args):
    return subprocess.check_output(["git", *args],text=True).strip()
def sha(path):
    with path.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def switch(rev):
    git("switch","--quiet","--detach",rev)
    assert git("rev-parse","HEAD")==rev and not git("diff","HEAD","--name-only")
def pin(ref):
    return json.loads(git("show",ref+":Meta/tools-release.json"))
origin=git("rev-parse","refs/remotes/origin/dev")
assert git("remote","get-url","origin").rstrip("/").removesuffix(".git").endswith("the-omega-institute/trureturing")
known="60ffeac5f6841f74cec1e671e00bf5af70bf539f"
unknown="3f356f87e7e63afae5d7a7305bacea5319d331e3"
git("fetch","--quiet","--no-tags","--depth=2","origin",unknown)
lookup={"ordinary":pin(origin),"known":pin(known),"unregistered":pin(unknown)}
results={"origin":origin,"pins":lookup,"rows":{},"cold_build_opt_in":env.get("STRATALINT_ACCEPT_COLD_BUILD")}
rows=results["rows"]
provision=subprocess.run(["mise","-C","Meta/analysis-toolchain","exec","http:trureturing-lean-toolchain","http:elan-init","--","/usr/bin/env","-C",str(host),"trureturing-lean-toolchain","lean-toolchain"],capture_output=True,env=env)
(out/"toolchain.out").write_bytes(provision.stdout)
(out/"toolchain.err").write_bytes(provision.stderr)
assert provision.returncode==0,provision.stderr[-900:]
env["PATH"]=str(Path.home()/".elan/bin")+os.pathsep+env["PATH"]
toolchain=subprocess.check_output(["lake","--version"],env=env,text=True).strip()
results["lake"]=toolchain
def record(): (out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
record()
def archive(p): return Path("build/tools-releases")/(p["sha256"]+".tar.gz")
def measure(label, rev, target="ordinary", state="empty", extra_env=None):
    switch(rev)
    p=lookup[target]; file=archive(p)
    file.parent.mkdir(parents=True,exist_ok=True)
    if state=="empty":file.unlink(missing_ok=True)
    if state=="damaged":file.write_bytes(b"partial downloaded historical archive\n")
    before=sha(file) if file.exists() else None
    inode=file.stat().st_ino if file.exists() else None
    base={"ordinary":origin,"known":known,"unregistered":unknown}[target]
    args=["make","test"] if target=="ordinary" else ["make","test","BASE="+base]
    stdout=out/(label+".out"); stderr=out/(label+".err")
    print(f"Starting {label} at {rev} against {base}: {args}",flush=True)
    started=time.monotonic()
    with stdout.open("wb") as output, stderr.open("wb") as error:
        cp=subprocess.run(args,env=env|(extra_env or {}),stdout=output,stderr=error)
    lines=(stdout.read_bytes()+b"\n"+stderr.read_bytes()).decode(errors="replace").splitlines()
    markers=[line.split("CI_TEST_HISTORY ",1)[1] for line in lines if line.startswith("CI_TEST_HISTORY ")]
    rule_outputs=[]
    for line in lines:
        if line.startswith('{"executed":'):rule_outputs.append(json.loads(line))
    downstream=[line for line in lines if line.startswith(("CI_PR_LEAN ","CI_LEAN ","CI_PLAN ","CI_CURRENT ","CI_READ_LEAN_PLAN "))]
    rows[label]=dict(argv=args,revision=rev,base=base,exit=cp.returncode,seconds=round(time.monotonic()-started,2),
                     before=before,after=sha(file) if file.exists() else None,markers=markers,
                     original_inode=inode,after_inode=file.stat().st_ino if file.exists() else None,
                     rules=rule_outputs,downstream=downstream,tail=lines[-10:])
    record()
    print(label,cp.returncode,markers,len(rule_outputs),downstream[-1:],flush=True)
    (out/(label+".status")).write_text(git("status","--porcelain")+"\n")
    assert not Path("Meta/tools-release.json").exists() and not git("ls-files","--cached","--others","--exclude-standard","--","tools")
    assert not git("diff","HEAD","--name-only")
    return rows[label]
assert git("diff","--name-only",cfg["retired"],cfg["rollback"])=="Meta/local-test-history/mise.toml"
for label,key in [("default-candidate","retired"),("default-prior","original"),("default-rollback","rollback")]:
    measure(label,cfg[key])
measure("unregistered",cfg["retired"],"unregistered")
measure("known-inventories",cfg["retired"],"known")
measure("known-rollback",cfg["rollback"],"known")
measure("cached",cfg["retired"],"known","existing")
# The default run above uses the real HTTPS transport. This separate offline case
# exercises transport failure with pre-existing damaged bytes and an unchanged lock.
proxy="http://127.0.0.1:1"
offline={k:proxy for k in ("HTTP_PROXY","HTTPS_PROXY","ALL_PROXY","http_proxy","https_proxy","all_proxy")}
offline.update(NO_PROXY="",no_proxy="",MISE_OFFLINE="1")
measure("damaged-unreachable",cfg["retired"],"known","damaged",offline)
measure("damaged-recover",cfg["retired"],"known","existing")
# Exercise checksum failure at the installer boundary using its ordinary --archive option.
bad=out/"incorrect-archive";bad.write_bytes(b"deliberately incorrect release")
cache=archive(lookup["known"]);cache.write_bytes(b"previous damaged cache")
before=sha(cache);inode=cache.stat().st_ino
failed=subprocess.run(["python3",".github/scripts/install-tools.py","--cache-revision",known,"--archive",str(bad)],capture_output=True)
(out/"damaged-input.err").write_bytes(failed.stderr)
assert failed.returncode and b"SHA-256 mismatch" in failed.stderr and before==sha(cache) and inode==cache.stat().st_ino
results["wrong_input_preserved"]=True
record()
assert rows["unregistered"]["markers"]==["fetch-archive "+lookup["unregistered"]["sha256"]] and rows["unregistered"]["after"]==lookup["unregistered"]["sha256"]
for key,digest in (("ordinary",lookup["ordinary"]["sha256"]),("known",lookup["known"]["sha256"])):
    if key=="ordinary":
        entry=rows["default-candidate"]
        assert entry["markers"] in [["fetch-archive "+digest],["installed-inventories "+digest]],entry
        if entry["markers"]==["fetch-archive "+digest]:assert entry["after"]==digest
        else:assert entry["after"] is None
        for label in ["default-prior","default-rollback"]:
            assert not rows[label]["markers"] and rows[label]["after"]==digest,rows[label]
            assert entry["exit"]==rows[label]["exit"] and entry["downstream"]==rows[label]["downstream"] and entry["rules"]==rows[label]["rules"], label
    else:
        expected="installed-inventories" if cfg["lane"]=="fixed" else cfg["known_path"]
        value=rows["known-inventories"];assert value["markers"]==[expected+" "+digest],value
        assert value["after"]==(None if expected=="installed-inventories" else digest)
        assert rows["known-rollback"]["after"]==digest and not rows["known-rollback"]["markers"]
        assert rows["cached"]["markers"]==["cached-archive "+digest]
        rejected=rows["damaged-unreachable"]
        assert rejected["exit"] and rejected["markers"]==["fetch-archive "+digest] and rejected["before"]==rejected["after"] and rejected["original_inode"]==rejected["after_inode"],rejected
        recovered=rows["damaged-recover"]
        assert recovered["markers"]==["fetch-archive "+digest] and recovered["after"]==digest and recovered["original_inode"]!=recovered["after_inode"],recovered
