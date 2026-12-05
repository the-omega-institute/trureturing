"""Exercise cancellation and observer failure with a real foreground supervisor."""
from contextlib import contextmanager
from pathlib import Path
import argparse
import json
import os
import select
import shutil
import signal
import subprocess
import sys
import tempfile

def ran(pid):
    proc = subprocess.run(['ps', '-p', str(pid), '-o', 'stat='], capture_output=True, text=True)
    return proc.returncode == 0 and not proc.stdout.strip().startswith('Z')

@contextmanager
def ready_fifo(path):
    os.mkfifo(path)
    fd = os.open(path, os.O_RDWR | os.O_NONBLOCK)
    try:
        yield fd
    finally:
        os.close(fd)

def read_ready(fd, timeout=40):
    if not select.select([fd], [], [], timeout)[0]:
        raise TimeoutError('child did not signal readiness')
    return json.loads(os.read(fd, 4096))

def execute(entry, role, case, folder, work, disk_root):
    case_root = folder / (case + '-' + role)
    case_root.mkdir()
    for name in ['df','sort']:
        fallback=shutil.which(name)
        script=case_root/name
        source = '''printf '%s\\n' "$2" >> "$SUP_TEST_DIR/disk-root"''' if name=='df' else '''
if test "$SUP_TEST_CASE" = observer && test "$*" = -un && test -f "$SUP_TEST_DIR/armed"; then
  if mkdir "$SUP_TEST_DIR/notified" 2>/dev/null; then
    echo 'wake' > "$SUP_TEST_DIR/observer"
  fi
  kill -KILL "$$"
fi'''
        script.write_text('#!/bin/sh\n'+source+'\nexec "'+fallback+'" "$@"\n')
        script.chmod(0o755)
    os.mkfifo(case_root/'observer')
    payload = """
import json, os, pathlib, signal, sys
root=pathlib.Path(os.environ['SUP_TEST_DIR'])
if os.environ['SUP_TEST_CASE']=='term':
    child=os.fork()
    if child==0:
        os.setsid()
        with (root/'ready').open('w') as ready:
            json.dump({'worker':os.getppid(),'detached':os.getpid(),'scratch':os.environ['TMPDIR']},ready)
        signal.pause()
    else:
        os.waitpid(child,0)
else:
    # The failure shim writes the event after the sampler actually reaches the fault.
    (root/'armed').touch()
    with (root/'observer').open() as observer: observer.readline()
    print('child completed',flush=True)
    sys.exit(7)
"""
    env = os.environ | {'SUP_TEST_DIR':str(case_root),'SUP_TEST_CASE':case,
        'PATH':str(case_root)+os.pathsep+os.environ['PATH'],
        'STRATALINT_SUPERVISOR_ROOT':str(case_root/'state'),'STRATALINT_BUILD_TIMEOUT_SECONDS':'45'}
    with ready_fifo(case_root/'ready') as reader:
        cmd=[str(x).replace('{host}',str(work)) for x in entry] + ['--role',role,'--',sys.executable,'-c',payload]
        proc = subprocess.Popen(cmd, env=env, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.PIPE,stdin=subprocess.DEVNULL,start_new_session=True)
        pids = {}
        try:
            if case=='term':
                pids=read_ready(reader)
                assert Path(pids['scratch']).is_dir() and all(ran(pids[x]) for x in ['worker','detached']), pids
                proc.send_signal(signal.SIGTERM)
            out,err=proc.communicate(timeout=60)
            err=err.decode()
            expected=143 if case=='term' else 7
            state={k:ran(p) for k,p in pids.items() if k!='scratch'}
            roots=(case_root/'disk-root').read_text().splitlines()
            row=dict(status=proc.returncode,child=out.decode(),stderr=err,disk=roots,
                     alive_after_exit=state,scratch_after_exit=Path(pids['scratch']).exists() if pids else None)
            assert proc.returncode==expected and not any(state.values()), row
            assert not row['scratch_after_exit'] and 'RESOURCE_OBSERVATION stage=report-supervisor-'+role in err, row
            assert str(disk_root.resolve()) in roots, row
            if case=='observer':
                assert (case_root/'notified').exists() and row['child']=='child completed\n' and 'exit=137' in err and 'fd_peak=unknown rss_peak_kb=unknown' in err, row
            return row
        finally:
            if proc.poll() is None:
                try: os.killpg(proc.pid,signal.SIGTERM)
                except ProcessLookupError: pass
            for k in ['worker','detached']:
                if k in pids and ran(pids[k]):
                    try: os.kill(pids[k],signal.SIGTERM)
                    except ProcessLookupError: pass

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('output',type=Path);args.add_argument('host',type=Path);args.add_argument('disk',type=Path)
    args.add_argument('command',nargs=argparse.REMAINDER)
    options=args.parse_args()
    host=options.host.resolve()
    with tempfile.TemporaryDirectory() as working:
        # Test fixtures are isolated from the source tree on both platforms.
        data={case:execute(options.command,role,case,Path(working),host,options.disk)
              for case,role in [('term','lean-layer-common'),('observer','lean-release-build')]}
        options.output.write_text(json.dumps(data,indent=2)+'\n')
