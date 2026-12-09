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

if sys.argv[1:]==['--recover-exact-predecessor']:
    exec(compile('"""Exercise the indexed verification reader at its authenticated parent and let Lake rebuild the real successor."""\nfrom pathlib import Path\nimport hashlib\nimport json\nimport os\nimport contextlib\nimport sys\nimport tempfile\nimport subprocess\nimport time\nimport urllib.request\n\nbase = \'e74c932d4f42af9b3e58a15af894f8284700155a\'\nhead = \'f9fa779b35d78c84c9c24a6762917673ffe71807\'\ntag = \'lean-cache-verify-v3-56a005855ea17e0b0958f73ec801ae140b0a1679-linux-arm64-report-stratalint-raw-lean-report-v4-env-5a2260e99128-ci-48209522629-1\'\ndigest = \'e0cd95665e2b8bb08235aa8b6c05c5e532c9a075d853b28f0d29aad021be185d\'\nout = Path(os.environ[\'RUNNER_TEMP\']) / \'prepare-diagnostic\'\ndef git(*args):\n    return subprocess.check_output([\'git\',*args],text=True).strip()\nassert git(\'rev-parse\',\'HEAD\',\'HEAD^\').splitlines() == [head,base]\nassert git(\'diff\',\'--name-only\',base,head) == \'D5/S0/Tower/GoldenGapWord.lean\'\nscope = json.loads((out/\'lean-report-selection.json\').read_bytes())\nassert len(scope[\'members\']) == 999 and len(scope[\'roots\']) == 384 and set(scope[\'roots\']) <= set(scope[\'members\'])\nassert os.environ[\'LEAN_NUM_THREADS\']==\'1\'\nrepo=\'repos/the-omega-institute/trureturing\'\npublication=json.loads(subprocess.check_output([\'gh\',\'api\',repo+\'/releases/tags/\'+tag]))\nassets={a[\'name\']:a for a in publication[\'assets\']}\nassert not publication[\'draft\'] and publication[\'tag_name\']==tag\nmanifest = subprocess.check_output([\'gh\',\'api\',\'-H\',\'Accept: application/octet-stream\',\'--allow-escape-sequences\',\n                                    repo+\'/releases/assets/\'+str(assets[\'manifest.json\'][\'id\'])])\nassert hashlib.sha256(manifest).hexdigest()==digest and assets[\'manifest.json\'][\'digest\']==\'sha256:\'+digest\nmetadata=json.loads(manifest)\nassert metadata[\'index\'][\'sha256\']==\'3f26163dbf5660b3e804a97aed3f3bd253fc37a406683fbec8a5e5447457eaad\'\n(out/\'verified-predecessor-manifest.json\').write_bytes(manifest)\nclock=time.monotonic()\nroot=Path.cwd().resolve()\nassert Path(os.environ[\'GITHUB_WORKSPACE\']).resolve()==root and os.environ[\'GITHUB_ACTIONS\']==\'true\'\ntools=root/\'tools/scripts/worktree\'\nassert tools.is_dir()\nsys.path.insert(0,str(tools))\nimport lean_cache_release as reader\nimport lean_release_volumes as volumes\nfrom pathlib import PurePosixPath\nsubprocess.run([\'git\',\'switch\',\'--detach\',base],check=True)\nprogress={}\ntry:\n    with tempfile.TemporaryDirectory(dir=os.environ[\'RUNNER_TEMP\'],prefix=\'exact-parent-\') as temporary:\n        work=Path(temporary)\n        snapshot=work/\'metadata\';snapshot.mkdir()\n        output=work/\'destination\';output.mkdir()\n        partition=reader.partition_path(root)\n        deadline=reader.operation_deadline()\n        key=reader.release_key(root)\n        assert key==metadata[\'cache_key\']\n        meta=reader.snapshot_manifest(partition,tag,snapshot,deadline,expected={\'producer_commit_sha\':base},verification=True,cache_key=key)\n        assert hashlib.sha256((snapshot/\'manifest.json\').read_bytes()).hexdigest()==digest\n        with (out/\'indexed-restore.stdout\').open(\'w\') as stdout,(out/\'indexed-restore.stderr\').open(\'w\') as stderr,contextlib.redirect_stdout(stdout),contextlib.redirect_stderr(stderr):\n            restored=reader.restore_scoped(root,partition,tag,snapshot,deadline,cache_key=key,producer=base,targets=scope[\'members\'],verification=True,destination_root=output,validated_snapshot=meta)\n        assert restored and restored[0]>=len(scope[\'members\']) and restored[1]>0\n        tree=volumes.read_tree(snapshot/metadata[\'index\'][\'name\'],metadata)\n        rows=[r for r in tree[\'members\'] if r[\'module\'] in set(scope[\'members\'])]\n        assert len(rows)==len(scope[\'members\'])\n        selected=output/\'.lake/build\'\n        installed=root/\'.lake/build\'\n        assert installed.is_dir() and not installed.is_symlink()\n        def sha(p):\n            with p.open(\'rb\') as f:return hashlib.file_digest(f,\'sha256\').hexdigest()\n        progress=dict(same=0,replaced=0,absent=0,witness={},received=restored)\n        for row in rows:\n            for raw_path in row[\'paths\']:\n                rel=PurePosixPath(raw_path)\n                assert not rel.is_absolute() and \'..\' not in rel.parts and not reader.has_unsafe_parent(installed,rel)\n                supplied=selected/rel;target=installed/rel\n                assert supplied.is_file() and not supplied.is_symlink() and not target.is_symlink()\n                before=sha(target) if target.is_file() else None\n                after=sha(supplied)\n                if row[\'module\']==\'D5.S0.Tower.GoldenGapWord\' and rel.suffix in (\'.olean\',\'.trace\'):\n                    progress[\'witness\'][str(rel)]=dict(before=before,after=after)\n                if before==after:\n                    progress[\'same\']+=1\n                    continue\n                progress[\'replaced\' if before else \'absent\']+=1\n                target.parent.mkdir(parents=True,exist_ok=True)\n                os.replace(supplied,target)\n        assert progress[\'replaced\']+progress[\'absent\']+progress[\'same\']>0 and len(progress[\'witness\'])==2\nfinally:\n    subprocess.run([\'git\',\'switch\',\'--detach\',head],check=True)\n    assert git(\'rev-parse\',\'HEAD^{tree}\')==\'c8a8e61c5c4c6971b3000fab5e5f13c0aa65070a\' and not git(\'diff\',\'--name-only\',\'HEAD\')\nrows=[]\nfor line in (out/\'indexed-restore.stdout\').read_text(errors=\'replace\').splitlines():\n    if line.startswith(\'LEAN_CACHE_FETCH \'):rows.append(json.loads(line.removeprefix(\'LEAN_CACHE_FETCH \')))\nreport=dict(elapsed=time.monotonic()-clock,code=0,verified_inputs=progress,producer=base,head=head,manifest=digest,requested=len(scope[\'members\']),receipts=rows)\n(out/\'indexed-restore.json\').write_text(json.dumps(report,indent=2)+\'\\n\')\nscoped,=[r for r in rows if r.get(\'status\')==\'scoped\']\nassert scoped[\'producer_commit_sha\']==base and scoped[\'resolved\']==tag\nassert {\'D5.S0.Tower.GoldenGapWord\'} <= set(scoped[\'modules\'])\nassert set(scoped[\'modules\']) | set(scoped[\'deferred\']) >= set(scope[\'members\'])\n','seed-step.py','exec'),{})
    raise SystemExit(0)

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
record('threads',dict(original=1,selected=1,affinity=sorted(os.sched_getaffinity(0))))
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
