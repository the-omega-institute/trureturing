"""Run the original cleanup with live, exited, and descendant-only real process groups."""
from pathlib import Path
from contextlib import closing
import json
import os
import platform
import runpy
import select
import signal
import subprocess
import sys

def probe(function, state):
    # For a lingering descendant, a separate acknowledgment pipe is closed
    # only when that actual group member exits.
    if state == 'living-descendant':
        code = """import os,sys
child=os.fork()
if child:
    print(child,flush=True);sys.stdin.readline();os._exit(2)
else:
    import signal
    signal.pause()
"""
    else:
        code = "import sys;print('ready',flush=True);sys.stdin.readline();sys.exit(2)"
    proc=subprocess.Popen([sys.executable,'-c',code],start_new_session=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    worker=None
    try:
        ready=proc.stdout.readline().strip()
        if state=='living-descendant':
            worker=int(ready)
            assert os.getpgid(worker)==proc.pid
        else:
            assert ready=='ready'
        with closing(select.kqueue()) as events:
            if state!='live-group':
                events.control([select.kevent(proc.pid,filter=select.KQ_FILTER_PROC,flags=select.KQ_EV_ADD|select.KQ_EV_ONESHOT,fflags=select.KQ_NOTE_EXIT)],0)
                if worker is not None:
                    events.control([select.kevent(worker,filter=select.KQ_FILTER_PROC,flags=select.KQ_EV_ADD|select.KQ_EV_ONESHOT,fflags=select.KQ_NOTE_EXIT)],0)
                proc.stdin.write('finish\n');proc.stdin.flush()
                notice,=events.control([],1,10);assert notice.ident==proc.pid
            err=None
            try:
                function(proc)
            except OSError as e:
                err={'type':type(e).__name__,'errno':e.errno}
            worker_exited=None
            if worker is not None:
                notice,=events.control([],1,10);assert notice.ident==worker and notice.fflags&select.KQ_NOTE_EXIT
                worker_exited=True
            before=proc.returncode
            return {'error':err,'exit':proc.wait(timeout=3),'already_waited':before is not None,'worker_exited':worker_exited,
                    'stdin_closed':proc.stdin.closed,'stdout_closed':proc.stdout.closed}
    finally:
        if proc.poll() is None:proc.kill();proc.wait()
        proc.stdin.close();proc.stdout.close()
        if worker is not None:
            try:os.kill(worker,signal.SIGKILL)
            except ProcessLookupError:pass

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    owner='cache-publish-contracts/lib/lean_build_lock_contract.py'
    parent=subprocess.check_output(['git','-C',root/'source','show','HEAD:'+owner])
    (root/'original.py').write_bytes(parent)
    paths={'original':root/'original.py','fixed':root/'source'/owner}
    results={}
    for label,path in paths.items():
        clean=runpy.run_path(str(path))['LeanBuildLockTests'].cleanup_process
        results[label]={state:probe(clean,state) for state in ('live-group','exited-unreaped','living-descendant')}
    assert all(x['live-group']['exit']==-signal.SIGKILL and x['live-group']['error'] is None and x['living-descendant']['worker_exited'] and x['living-descendant']['exit']==2 for x in results.values())
    assert results['fixed']['exited-unreaped']==dict(error=None,exit=2,already_waited=True,worker_exited=None,stdin_closed=True,stdout_closed=True)
    assert results['original']['exited-unreaped']['error']=={'type':'PermissionError','errno':1}
    (root/'local.json').write_text(json.dumps({'system':platform.platform(),'cases':results},indent=2)+'\n')
    print(json.dumps(results))
