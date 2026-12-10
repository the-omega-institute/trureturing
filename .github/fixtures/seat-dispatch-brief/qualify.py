"""Exercise the review waiter in a clean checkout from the officially issued Tools and Scribe assets."""
from pathlib import Path
import hashlib,json,os,platform,shutil,subprocess,sys,tempfile

def run(*args,cwd=None,env=None):
    return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env,stderr=subprocess.STDOUT)

def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()

def write(p, data, executable=False):
    p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
    if executable:p.chmod(0o755)

def main():
    host=Path(sys.argv[1]).resolve()
    fixture=Path(sys.argv[2]).resolve()
    data=json.loads((fixture/"binding.json").read_bytes())
    mode=sys.argv[3]
    result=Path(sys.argv[4]).resolve();result.mkdir(exist_ok=True,parents=True)
    selected=data["release"];prev=data["previous"];pin=data["aggregate"]
    profile=host/"Meta/seat-dispatch-brief/mise.toml";waiter=host/"tools/scripts/agent/openproblem/pipeline/seat-wait.sh"
    assert run("git","rev-parse","HEAD",cwd=host).decode().strip()==data[mode]
    if mode=="normal":
        aggregate=json.loads((host/"Meta/tools-release.json").read_bytes())
        assert {k:pin[k] for k in aggregate}==aggregate and not waiter.exists()
        run(sys.executable,"-I","-B",host/".github/scripts/install-tools.py","--archive-only",cwd=host)
        assert sha(waiter)==pin["waiter_sha256"]
    else:assert not (host/"Meta/tools-release.json").exists() and not waiter.exists()
    assert sha(profile)==data["profile_sha256"]
    plat=("macos-aarch64" if platform.system()=="Darwin" else "linux-aarch64" if platform.machine() in ("aarch64","arm64") else "linux-x86_64")
    with tempfile.TemporaryDirectory() as tmp:
        scratch=Path(tmp);helpers=scratch/"bin";tools= "http:trureturing-scribe-seat-brief"
        env=os.environ|dict(MISE_DATA_DIR=str(scratch/"mise"),MISE_STATE_DIR=str(scratch/"state"),MISE_CACHE_DIR=str(scratch/"cache"),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_QUIET="1",DOTNET_NOLOGO="1",NO_COLOR="1")
        mise=shutil.which("mise");assert mise
        write(helpers/"ps",b'''#!/bin/sh
test "$*" = "-axo pid=,ppid=,command=" || exit 1
read -r name flight < "$OP_SCRATCH/flights.txt" || exit 1
printf '33 1 bash run-codex-worker.sh --flight-id %s --work-target /other-worktree\\n' "$flight"
''',True)
        write(helpers/"sleep",b'''#!/bin/sh
touch "$OP_SCRATCH/attempted-sleep"
exit 125
''',True)
        write(helpers/"python3",("#!"+sys.executable+"\n"+'''import os,sys
if sys.argv[1:]==["-c","import secrets;print(secrets.token_hex(12))"]:print(os.environ["REPLAY_FLIGHT"])
else:os.execv(sys.executable,[sys.executable,*sys.argv[1:]])
''').encode(),True)
        env["PATH"]=str(helpers)+os.pathsep+env["PATH"]
        if mode=="normal":
            carrier=host/"tools/scripts/agent/seat/dispatch.sh";assert carrier.is_file()
            write(carrier,b'''#!/bin/bash
set -eu
test "$1" = "$REPLAY_FLIGHT" && test "$2" = 1 && test "$3" = "$OP_SCRATCH/briefs/.dispatched-$1.md"
test "$4" = "$EXPECTED_HOST" && test "$5" = thinking && test "$6" = 0 && test "$7" = 16
cp "$3" "$OP_SCRATCH/received.md"
echo RUNNER_EXIT=0
''',True)
        safety=(fixture/"safety.md").read_bytes();original_profile=profile.read_bytes();results={}
        for gen,rel in (("selected",selected),("rollback",prev),("restored",selected)):
            profile.write_bytes((fixture/"rollback.toml").read_bytes() if gen=="rollback" else original_profile)
            run(mise,"-C",profile.parent,"install",tools,cwd=host,env=env)
            exe=Path(run(mise,"-C",profile.parent,"which","trureturing-scribe",cwd=host,env=env).decode().strip())
            assert sha(exe.parent/"StrataLint.Scribe.dll")==rel["platforms"][plat]["assembly_sha256"]
            rows={}
            for name,record in data["samples"].items():
                brief=fixture/(name+".md");flight=record["flight"]
                dest=scratch/(gen+"-"+name);safety_file=dest/"briefs/process-safety-block.md";write(safety_file,safety)
                expected=brief.read_bytes()+b"\n"+safety.replace(b"__FLIGHT__",flight.encode())
                assert hashlib.sha256(expected).hexdigest()==record["captured_sha256"]
                if mode=="normal":
                    var=env|dict(OP_SCRATCH=str(dest),OP_STATE=str(dest/"state"),SSHX_HOME=str(dest/"seats"),OP_GATE_ROUNDS="1",OP_LOCK_ROUNDS="1",REPLAY_FLIGHT=flight,EXPECTED_HOST=str(host))
                    proc=subprocess.run(["bash",waiter,"review-"+name,brief,host,"thinking","0"],cwd=host,env=var,capture_output=True,timeout=30)
                    assert not (dest/"attempted-sleep").exists()
                    if gen=="rollback":
                        assert proc.returncode==16 and b"PIPELINE_IO_ERROR brief" in proc.stderr and not (dest/"received.md").exists(),(proc.stdout,proc.stderr)
                    else:
                        assert proc.returncode==0 and b"LOCKED_GATE_PASS" in proc.stdout and (dest/"received.md").read_bytes()==expected,(proc.stdout,proc.stderr)
                else:
                    proc=subprocess.run([mise,"-C",profile.parent,"exec",tools,"--","trureturing-scribe","seat-dispatch-brief",brief,safety_file,flight],cwd=host,env=env,capture_output=True,timeout=30)
                    if gen=="rollback":assert proc.returncode==2 and not proc.stdout
                    else:assert proc.returncode==0 and proc.stdout==expected
                    assert not waiter.exists() and not (host/"Meta/tools-release.json").exists()
                rows[name]=dict(code=proc.returncode,sha256=record["captured_sha256"] if gen!="rollback" else None)
            results[gen]=dict(assembly=sha(exe.parent/"StrataLint.Scribe.dll"),cases=rows)
        assert profile.read_bytes()==original_profile
        row=dict(mode=mode,revision=data[mode],platform=plat,profile_sha256=sha(profile),waiter_initially_available_after_installer=mode=="normal",results=results)
        (result/"result.json").write_text(json.dumps(row,indent=2)+"\n")
if __name__=="__main__":main()
