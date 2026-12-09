"""Sample the active Lean and managed descendants at fixed points inside an unfiltered macOS run."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import threading
import time

def observe(out, origin, offset):
    try:
        data = subprocess.check_output(['ps','-axo','pid=,ppid=,rss=,state=,time=,comm='],text=True)
        children = {}
        for line in data.splitlines():
            cols=line.strip().split(None,5)
            if len(cols)==6:
                p,pp,rss,state,cpu,cmd=cols
                children.setdefault(int(pp),[]).append((int(p),int(rss),state,cpu,Path(cmd).name))
        rows=[]; stack=[os.getpid()]
        while stack:
            parent=stack.pop()
            for pid,rss,state,cpu,name in children.get(parent,[]):
                stack.append(pid)
                args=subprocess.run(['ps','-ww','-p',str(pid),'-o','command='],capture_output=True,text=True).stdout
                # Keep module names and known stage captions only.
                markers=[v for v in args.split() if re.fullmatch(r'(?:[a-zA-Z0-9_.+/-]{1,300}\.lean|(?:D5|Reg)\.[a-zA-Z0-9_.]{1,185}|lean-report-prepare|report-supervisor|prepare-source-evidence|compile-scope-with-writer|with-cache-reader|--build-report-scope|--prebuilt|build|prepare)',v)]
                rows.append(dict(pid=pid,ppid=parent,rss_kib=rss,state=state,cpu_time=cpu,command=name,inputs=markers[:9]))
        data={'offset_seconds':offset,'actual_elapsed':time.monotonic()-origin,'processes':rows,
              'memory':subprocess.check_output(['vm_stat'],text=True),'swap':subprocess.check_output(['sysctl','-n','vm.swapusage'],text=True),
              'disk_free':shutil.disk_usage(out).free,'load':os.getloadavg()}
        (out/f'native-{offset}.json').write_text(json.dumps(data,indent=2)+'\n')
    except Exception as e:
        (out/f'native-{offset}.error').write_text(str(e))
def start(out):
    origin=time.monotonic()
    for sec in (1800,4200,7200):
        timer=threading.Timer(sec,observe,args=(out,origin,sec));timer.daemon=True;timer.start()
