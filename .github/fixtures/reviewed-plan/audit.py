"""Retain archived files for Scribe's release inventory and detect legacy Python execution."""
import os
from pathlib import Path
import sys

historical = Path(os.environ['VERIFIED_BENCHMARK_DIRECTORY']).resolve()
def audit(event, args):
    if event == 'cpython.run_file':
        name = args[0]
    elif event == 'exec':
        name = args[0].co_filename
    else:
        return
    if not isinstance(name, str) or Path(name).name not in ('scoped_report.py','request_cgroup.py','cgroup_launch.c'):
        return
    if Path(name).resolve().parent == historical:
        with open(os.environ['BENCHMARK_EXECUTION_LOG'], 'a') as stream:
            stream.write(event+' '+str(name)+'\n')
        os._exit(84)
sys.addaudithook(audit)
