"""Read the supervisor of this clock invocation and return the current Unix time."""
import json
import os
from pathlib import Path
import shlex
import subprocess
import time

def capture():
    receipt = Path(os.environ["REPORT_DISPATCH_TRACE"])
    if receipt.exists():return
    parent=os.getppid()
    for _ in range(12):
        if parent<=1:return
        proc=subprocess.run(["ps","-ww","-o","ppid=,command=","-p",str(parent)],capture_output=True,text=True)
        fields=proc.stdout.strip().split(None,1)
        if len(fields)!=2:return
        parent=int(fields[0])
        args=shlex.split(fields[1])
        for index, arg in enumerate(args):
            if arg.endswith("tools/scripts/report/report-supervisor.sh"):
                actual=args[index+1:]
                if "--role" in actual and "lean-producer" in actual and "--" in actual:
                    try:
                        with receipt.open("x") as f:f.write(json.dumps(actual)+"\n")
                    except FileExistsError:pass
                    return
capture()
print(int(time.time()))
