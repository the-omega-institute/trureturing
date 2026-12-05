"""Compile successive named roots on the unmodified retired source and checkpoint Lake outputs."""
from pathlib import Path
import graphlib
import hashlib
import json
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import time

root = Path(os.environ['GITHUB_WORKSPACE'])
os.chdir(root)
out = Path(os.environ['RUNNER_TEMP']) / 'test-scope-replay'
out.mkdir(exist_ok=True)
args = sys.argv[1:]
head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
assert head == os.environ['TEST_HOST_CANDIDATE']
env = os.environ | {'LEAN_NUM_THREADS':'1', 'LAKE_ARTIFACT_CACHE':'false', 'LAKE_RESTORE_ARTIFACTS':'false', 'STRATALINT_CACHE_WRITES':'false', 'STRATALINT_ACCEPT_COLD_BUILD':'1'}
for key in ['LEAN_TARGETS','STRATALINT_LEAN_BUILD_TARGETS','STRATALINT_LEAN_PRODUCER_DLL']:
    env.pop(key, None)
original_cpus = sorted(os.sched_getaffinity(0))
os.sched_setaffinity(0, original_cpus[:2])
control = Path('/sys/fs/cgroup') / next(x[3:] for x in Path('/proc/self/cgroup').read_text().splitlines() if x.startswith('0::')).lstrip('/')
declaration = Path('lean-report-inputs.json')
canonical = subprocess.check_output(['git','show','HEAD:lean-report-inputs.json'])
assert declaration.read_bytes() == canonical
spec = json.loads(canonical)['report_modules']
assert spec == {'include':[{'pattern':'Trureturing.lean','optional':False},{'pattern':'D5/**/*.lean','optional':True},{'pattern':'Reg/**/*.lean','optional':True}],'exclude':[]}
paths=[Path(os.fsdecode(p)) for p in subprocess.check_output(['git','ls-files','-z','--','Trureturing.lean','D5','Reg']).split(b'\0') if p.endswith(b'.lean')]
assert len(paths)==30570
expected = {p.with_suffix('.olean').as_posix() for p in paths}
def objects():
    seen = set()
    for prefix in [Path('.lake/build/lib/lean'),Path('.lake/build/reg/lib/lean')]:
        if prefix.is_dir():
            seen.update(p.relative_to(prefix).as_posix() for p in prefix.rglob('*.olean'))
    return expected & seen
def snapshot():
    metrics = {p:(control/p).read_text().strip() for p in ['memory.current','memory.peak','memory.events','memory.max','cpu.max','pids.max'] if (control/p).is_file()}
    mem = [line for line in Path('/proc/meminfo').read_text().splitlines() if line.split(':')[0] in ['MemTotal','MemAvailable','SwapFree']]
    return {'head':head,'host_mem':mem,'cgroup':metrics,'disk_free':shutil.disk_usage(root).free,'runner_cpus':original_cpus,'compile_cpus':sorted(os.sched_getaffinity(0)),'child_maxrss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
def save(name,data):
    p=out/name
    t=p.with_suffix('.part')
    t.write_text(json.dumps(data,indent=2)+'\n')
    t.replace(p)
def assert_retired():
    assert not any(Path(p).exists() for p in ['tools','Meta/tools-release.json','build/tools-releases'])
    assert declaration.read_bytes()==canonical
def check_result():
    assert not Path('Meta/tools-release.json').exists()
    assert not (Path('tools')/'.release-sha256').exists()
    assert not list(Path('build/tools-releases').glob('*.tar.gz'))
    assert declaration.read_bytes()==canonical
def info(label,data):
    print(label,json.dumps(data,sort_keys=True),flush=True)
def compile_batch(label,cmd):
    start=time.monotonic()
    before=objects()
    info('begin',dict(label=label,objects=len(before),**snapshot()))
    count=0
    with (out/(label+'.log')).open('wb') as log:
        proc=subprocess.Popen(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        def interrupted(number,frame):
            info('signal',dict(label=label,signal=number,objects=len(objects()),**snapshot()))
            proc.send_signal(number)
        for signum in [signal.SIGTERM,signal.SIGINT]: signal.signal(signum,interrupted)
        for line in proc.stdout:
            log.write(line)
            if b'Built ' in line or b'Building ' in line or b'error:' in line:
                count+=1
                if count==1 or count%32==0 or b'error:' in line:
                    info('compiler',dict(label=label,output=line.decode(errors='replace').strip()[:500],**snapshot()))
        code=proc.wait()
        for signum in [signal.SIGTERM,signal.SIGINT]: signal.signal(signum,signal.SIG_DFL)
    after=objects()
    record=dict(label=label,exit=code,objects_before=len(before),objects_after=len(after),new_objects=len(after-before),seconds=time.monotonic()-start,**snapshot())
    save(label+'-result.json',record);info('finished',record)
    if code:
        with (out/(label+'.log')).open('rb') as log:
            log.seek(max(0,log.seek(0,2)-3500));print(log.read().decode(errors='replace'),flush=True)
        raise SystemExit(code)
    return after
def assigned_order():
    original=json.loads((out/'order.json').read_bytes())
    table=Path(__file__).with_name('assigned-roots.txt').read_bytes()
    assert hashlib.sha256(table).hexdigest()=='3bb5eeac53eb4533edcf365368429aaa88ce6dac63fd2f5979248822acbe1fac'
    names=table.decode().splitlines()
    assert len(names)==len(original) and set(names)==set(original) and names[:2112]==original[:2112]
    return names
if args==['init']:
    assert_retired()
    assert not subprocess.check_output(['git','status','--porcelain'])
    assert not objects()
    plan=subprocess.check_output(['make','-n','lean-report-prepare','FULL_BUILD=1'],env=env)
    assert b'prepare-full' in plan and b'.github/scripts/install-tools.py' not in plan
    # The header scan orders the work only. Lake resolves actual imports and validates every output.
    sources={str(p.with_suffix('')).replace('/','.'):p for p in paths}
    refs={}
    for name,p in sources.items():
        names=re.findall(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)',p.read_text(encoding='utf-8-sig'))
        refs[name]=sorted(n for n in names if n in sources)
    order=graphlib.TopologicalSorter(refs);order.prepare();ordered=[]
    while order.is_active():
        ready=sorted(order.get_ready());ordered.extend(ready);order.done(*ready)
    assert len(ordered)==len(set(ordered))==len(paths)
    save('order.json',ordered);s=dict(registered=len(paths),initial_objects=0,declaration_sha256=hashlib.sha256(canonical).hexdigest(),**snapshot())
    save('start.json',s);info('start',s)
elif args[0]=='restored':
    assert_retired()
    lane,previous_index=map(int,args[1:])
    order=assigned_order()
    names=set(order[:64])
    for i in range(previous_index):
        first=64+i*1024+lane*256
        names.update(order[first:first+256])
    expected_owned={n.replace('.','/')+'.olean' for n in names}
    present=objects()
    assert expected_owned <= present,sorted(expected_owned-present)[:12]
    save('restored.json',dict(predecessor=47452478164,owned_roots=len(names),restored_objects=len(present),**snapshot()))
elif args[0]=='batch':
    start,end=map(int,args[1:]);order=assigned_order()
    if start>=len(order):
        (out/'new-files.zlist').write_bytes(b'')
        info('completed-lane',dict(already_covered=True,objects=len(objects())))
        raise SystemExit(0)
    names=order[start:end];assert len(names)==end-start
    previous_files={p for p in Path('.lake/build').rglob('*') if p.is_file()}
    label=f'batch-{start:05}-{end:05}'
    actual=compile_batch(label,['lake','-d','Reg','build',*['+'+n+':leanArts' for n in names]])
    assert all(n.replace('.','/')+'.olean' in actual for n in names)
    current_files={p for p in Path('.lake/build').rglob('*') if p.is_file()}
    (out/'new-files.zlist').write_bytes(b''.join(os.fsencode(p)+bytes([0]) for p in sorted(current_files-previous_files)))
    save(label+'-roots.json',names);check_result()
elif args==['complete']:
    done=compile_batch('public-full-make',['make','lean-report-prepare','FULL_BUILD=1'])
    save('missing.json',sorted(expected-done));check_result();assert done==expected
else:raise ValueError(args)
