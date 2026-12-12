"""Compare the author script and native executable in two linked Git worktrees."""
from pathlib import Path
import json
import os
import selectors
import signal
import subprocess
import sys
import tempfile

old = Path(sys.argv[1]).resolve()
new = Path(sys.argv[2]).resolve()
waiting = b"lean-exclusive: waiting for a free Lean command slot\n"
python = sys.executable
def readline(stream):
    with selectors.DefaultSelector() as selected:
        selected.register(stream,selectors.EVENT_READ)
        assert selected.select(10), "expected a holder or contention notification"
        return stream.readline()

with tempfile.TemporaryDirectory(prefix="research direct slots ") as tmp:
    root = Path(tmp)
    host = root/"main"
    aux = root/"second"
    subprocess.run(["git","init","-q",host],check=True)
    subprocess.run(["git","-C",host,"-c","user.name=Direct slot","-c","user.email=slot@example.invalid",
                    "-c","core.hooksPath="+os.devnull,"commit","-q","--allow-empty","-m","host"],check=True)
    subprocess.run(["git","-C",host,"worktree","add","-q","--detach",aux],check=True)
    git_dir = host/".git"
    env = os.environ|{"LEAN_EXCLUSIVE_SLOTS":"1","LEAN_EXCLUSIVE_SYSCTL":str(root/"missing-counter")}
    native=[str(new)]
    author=["bash",str(old)]
    state={}
    for case,holder,waiter in (("native-holds",native,author),("author-holds",author,native)):
        with subprocess.Popen([*holder,python,"-c","import sys;print('held',flush=True);sys.stdin.buffer.read(1)"],
                              cwd=aux,env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE) as occupied:
            assert readline(occupied.stdout)==b"held\n"
            with subprocess.Popen([*waiter,python,"-c","import sys;print('released');sys.exit(37)"],
                                  cwd=host,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as next_command:
                assert readline(next_command.stderr)==waiting
                occupied.communicate(input=b"x",timeout=10)
                out,err=next_command.communicate(timeout=10)
                assert occupied.returncode==0 and (out,err,next_command.returncode)==(b"released\n",b"",37)
                state[case]={"wait":waiting.decode().strip(),"exit":37,"output":out.decode().strip()}
    with subprocess.Popen([*native,python,"-c","import signal;print('ready',flush=True);signal.pause()"],
                          cwd=host,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as direct:
        assert readline(direct.stdout)==b"ready\n"
        direct.send_signal(signal.SIGTERM)
        assert direct.wait(10)==-signal.SIGTERM
    state["direct_sigterm"]=direct.returncode
    assert sorted(p.name for p in git_dir.glob("stratalint*.lock"))==["stratalint-lean-direct-0.lock"]
    print(json.dumps(state,indent=2))
