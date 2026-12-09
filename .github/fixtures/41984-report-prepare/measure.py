"""Capture phases of the unmodified PR command as its temporary files are opened and closed."""
import ctypes
import json
import os
from pathlib import Path
import re
import select
import signal
import struct
import subprocess
import sys
import tempfile
import threading
import time

out = Path(os.environ['RUNNER_TEMP'], 'prepare-diagnostic')
out.mkdir(exist_ok=True)
start = time.monotonic()
lock = threading.Lock()

def record(kind, value):
    with lock, (out / 'events.jsonl').open('a') as log:
        log.write(json.dumps(dict(elapsed=round(time.monotonic() - start, 3), event=kind, value=value)) + '\n')

def snapshot():
    rows = []
    for proc in Path('/proc').glob('[0-9]*'):
        try:
            stat = (proc / 'stat').read_text().rsplit(')', 1)[1].split()
            argv = (proc / 'cmdline').read_bytes().decode(errors='replace').split('\0')
            # Retain program identities and known phase selectors only.
            markers = [a for a in argv if len(a) < 256 and re.fullmatch(r'[a-zA-Z0-9_./:+-]+', a)
                       and (a in ('build','lean','lake','run','prepare','with-cache-reader','reportScope',
                                  'compile-scope-with-writer','--build-report-scope','lean-utility-input')
                            or a.endswith(('.lean','.py','.dll','.sh','.olean','.json'))
                            or a.startswith(('leanInspector/', 'D5.', 'Reg.')))]
            rows.append(dict(pid=int(proc.name), parent=int(stat[1]), name=(proc/'comm').read_text().strip(),
                             state=stat[0], user_ticks=int(stat[11]), system_ticks=int(stat[12]),
                             wait_channel=(proc/'wchan').read_text(), markers=markers[:15]))
        except (OSError, IndexError, ValueError):
            continue
    selected = {os.getpid()}
    while True:
        children = {row['pid'] for row in rows if row['parent'] in selected}
        if children <= selected:
            break
        selected.update(children)
    record('processes', [row for row in rows if row['pid'] in selected])
    record('kernel-locks', Path('/proc/locks').read_text().splitlines())
    record('memory', Path('/proc/meminfo').read_text().splitlines()[:7])
    record('phase-files', {str(p):p.stat().st_size for pattern in ('lean-programs.*','lean-scope-prepare.*','ci-pr-lean-*')
                           for d in Path(tempfile.gettempdir()).glob(pattern) for p in d.glob('*')
                           if p.is_file()})

lib = ctypes.CDLL(None, use_errno=True)
fd = lib.inotify_init1(os.O_CLOEXEC)
assert fd >= 0
mask = 0x100 | 0x80 | 0x8
watches = {}
def watch(path):
    wd = lib.inotify_add_watch(fd, os.fsencode(path), mask)
    if wd >= 0:
        watches[wd] = path

temp = Path(tempfile.gettempdir())
watch(temp)
def events():
    while True:
        block = os.read(fd, 65536)
        offset = 0
        while offset < len(block):
            wd, event, _, length = struct.unpack_from('iIII', block, offset)
            name = os.fsdecode(block[offset+16:offset+16+length].rstrip(b'\0'))
            offset += 16 + length
            if not name or wd not in watches:
                continue
            path = watches[wd] / name
            if event & 0x40000000 and event & (0x100 | 0x80):
                if watches[wd] == temp and name.startswith(('lean-programs.','lean-scope-prepare.','ci-pr-lean-')):
                    watch(path)
                    record('created-directory', name)
            elif watches[wd] != temp:
                record('phase-file', dict(name=str(path), action='closed' if event & 8 else 'created'))
                if name.endswith('.exit.log') and path.exists():
                    try:
                        record('phase-exit', [str(path), path.read_text()[:40]])
                    except FileNotFoundError:
                        pass

worker = threading.Thread(target=events, daemon=True)
worker.start()
record('command', sys.argv[1:])
observer = threading.Timer(900, snapshot)
observer.daemon = True
observer.start()
try:
    result = subprocess.run(sys.argv[1:])
    record('exit', result.returncode)
finally:
    observer.cancel()
    snapshot()
sys.exit(result.returncode)
