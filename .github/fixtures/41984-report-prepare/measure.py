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

import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
import time

def inventory(out,label):
    selection=json.loads((out/'lean-report-selection.json').read_bytes())
    modules={}
    for name in selection['members']:
        path=Path(*name.split('.'))
        for directory in (Path('.lake/build/lib/lean'),Path('Reg/.lake/build/lib/lean')):
            olean=(directory/path).with_suffix('.olean')
            if not olean.is_file():continue
            trace=olean.with_suffix('.trace')
            with olean.open('rb') as stream:
                digest=hashlib.file_digest(stream,'sha256').hexdigest()
            modules[str(olean)]=dict(module=name,sha256=digest,size=olean.stat().st_size,mtime=olean.stat().st_mtime_ns,
                                     trace=hashlib.sha256(trace.read_bytes()).hexdigest() if trace.exists() else None)
    (out/('compiler-'+label+'.json')).write_text(json.dumps(modules)+'\n')
    return len(modules)

def stages(out,label):
    for prefix in ('lean-programs.*','lean-scope-prepare.*'):
        for d in Path(tempfile.gettempdir()).glob(prefix):
            summaries={}
            for log in d.glob('*.log'):
                if not log.is_file():continue
                text=log.read_text(errors='replace')
                captions=re.findall(r'(?m)^.*?\[(\d+)/(\d+)\]\s+(Built|Replayed)\s+([A-Za-z0-9_.:/-]+)(?: \(([^)]*)\))?',text)
                markers=[s[:300] for s in text.splitlines() if s.startswith(('LEAN_INSPECTOR_PHASE ', 'Build completed successfully','lean-cache-run: waiting for'))]
                summaries[log.name]={'bytes':log.stat().st_size,'sha256':hashlib.sha256(log.read_bytes()).hexdigest(),'captions':captions,'stages':markers}
            (out/(label+'-'+d.name+'.json')).write_text(json.dumps(summaries)+'\n')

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
assert os.environ['LEAN_NUM_THREADS']=='1'
capacity=len(os.sched_getaffinity(0))
quota=Path('/sys/fs/cgroup/cpu.max')
if quota.is_file():
    limit,period=quota.read_text().split()
    if limit!='max':
        capacity=min(capacity,max(1,int(limit)//int(period)))
assert capacity>1
record('threads',dict(original=1,selected=capacity,affinity=sorted(os.sched_getaffinity(0))))
os.environ['LEAN_NUM_THREADS']=str(capacity)
record('seed-inventory',inventory(out,'before'))
record('command',sys.argv[1:])
def checkpoint():
    snapshot()
    stages(out,'active')
observer = threading.Timer(900, checkpoint)
observer.daemon = True
observer.start()
try:
    result = subprocess.run(sys.argv[1:])
    record('exit', result.returncode)
finally:
    observer.cancel()
    snapshot()
    stages(out,'final')
    record('final-inventory',inventory(out,'after'))
sys.exit(result.returncode)
