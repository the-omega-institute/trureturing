"""Run the original macOS cleanup against live and exited children, then replay the three original unittest callers."""
from contextlib import closing
from pathlib import Path
import ast
import hashlib
import json
import os
import platform
import re
import runpy
import select
import subprocess
import sys

def main(mode,head):
    host=Path.cwd()
    tmp=Path(os.environ["RUNNER_TEMP"])
    out=tmp/"original-process-cleanup"
    out.mkdir()
    assert platform.system()=="Darwin" and platform.machine()=="arm64"
    assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==head
    pin=json.loads((host/"Meta/tools-release.json").read_bytes())
    assert pin["source_sha"]=="2135d2cca4cccfeaee8f9901f84974b74722714e"
    if mode=="archive":
        subprocess.run([sys.executable,".github/scripts/install-tools.py","--archive-only"],check=True)
        fixture=host
    else:
        (host/"Meta/tools-release.json").unlink()
        section,=re.findall(r"(?ms)^### Test the full managed solution\n(.*?)(?=^### )",(host/"docs/CONTRIBUTING.md").read_text())
        script,=re.findall(r"(?ms)^\x60\x60\x60sh\n(.*?)\n\x60\x60\x60$",section)
        prefix,last=script.rsplit("  TEST_RESULTS_DIRECTORY=",1)
        assert "trureturing-reg-workspace prepare" in prefix
        subprocess.run(["bash","-c",prefix+'  printf "%s\\n" "$solution_checkout" > "$CLEANUP_FIXTURE_PATH"'],
                       env=os.environ|{"TMPDIR":str(tmp),"CLEANUP_FIXTURE_PATH":str(out/"checkout")},check=True)
        fixture=Path((out/"checkout").read_text().strip())
    path=fixture/"tools/tests/StrataLint.LeanCacheScript.Tests/Fixtures/lean_build_lock_contract.py"
    source=path.read_text()
    node,=[n for n in ast.walk(ast.parse(source)) if isinstance(n,ast.FunctionDef) and n.name=="cleanup_process"]
    code=ast.get_source_segment(source,node)
    digest=hashlib.sha256(code.encode()).hexdigest()
    assert digest=="76a0c5cfa1c6dd2d322cf5705adf744599cd35aca4032f83a4d90514274478d1"
    original=runpy.run_path(str(path))["LeanBuildLockTests"].cleanup_process
    result={}
    for state in ("running","exited-unreaped"):
        with closing(select.kqueue()) as queue:
            child=subprocess.Popen(["/bin/sh","-c",'printf "ready\\n"; IFS= read -r x; exit 2'],start_new_session=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
            assert child.stdout.readline()==b"ready\n" and os.getpgid(child.pid)==child.pid
            if state=="exited-unreaped":
                queue.control([select.kevent(child.pid,filter=select.KQ_FILTER_PROC,flags=select.KQ_EV_ADD|select.KQ_EV_ONESHOT,fflags=select.KQ_NOTE_EXIT)],0)
                child.stdin.write(b"done\n");child.stdin.flush()
                notify,=queue.control([],1,20)
                assert notify.ident==child.pid and notify.fflags & select.KQ_NOTE_EXIT
            try:
                original(child)
                error=None
            except OSError as err:
                error={"exception":type(err).__name__,"errno":err.errno,"message":str(err)}
            finally:
                status=child.wait(timeout=5);child.stdin.close();child.stdout.close()
            result[state]={"exit":status,"error":error,"pid":child.pid,"pgid":child.pid}
    names=("test_cancelled_waiter_leaves_holder_and_next_waiter_intact","test_skip_lock_runs_while_another_build_holds_lock_without_releasing_it","test_skip_lock_does_not_block_other_builds_during_any_package_phase")
    outcomes={}
    for name in names:
        cmd=[sys.executable,str(path),"LeanBuildLockTests."+name]
        proc=subprocess.run(cmd,cwd=fixture,capture_output=True,timeout=240)
        (out/(name+".stdout")).write_bytes(proc.stdout)
        (out/(name+".stderr")).write_bytes(proc.stderr)
        outcomes[name]={"exit":proc.returncode,"argv":cmd,"failure":b"AssertionError:" in proc.stderr,"cleanup":b"PermissionError: [Errno 1]" in proc.stderr}
    proof=dict(head=head,mode=mode,source=pin["source_sha"],fixture=hashlib.sha256(source.encode()).hexdigest(),cleanup=digest,
               system=platform.platform(),machine=platform.machine(),python=sys.version,cases=result,original_tests=outcomes)
    (out/"result.json").write_text(json.dumps(proof,indent=2)+"\n")
    assert result["running"]["error"] is None and result["running"]["exit"]==-9
    assert result["exited-unreaped"]["exit"]==2
    assert all(c["exit"]==1 and c["failure"] for c in outcomes.values()),outcomes
if __name__=="__main__":
    main(*sys.argv[1:])
