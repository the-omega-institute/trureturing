"""Record paths the unmodified cleanup owner actually treated as active inside this fixture."""
import json
import os
from pathlib import Path
import sys

if sys.argv and sys.argv[0].endswith('/tools/scripts/host-cleanup.py') and os.environ.get('CLEAN_ACTIVITY_TRACE'):
    root = Path(os.environ['CLEAN_ACTIVITY_FIXTURE']).resolve()
    trace_file = Path(os.environ['CLEAN_ACTIVITY_TRACE'])
    def observe(frame, event, result):
        if event != 'return' or frame.f_code.co_name not in ('active_paths','macos_active_paths') or not isinstance(result,set):
            return
        paths = sorted(str(p) for p in result if isinstance(p,Path) and (root == p or root in p.parents))
        with trace_file.open('a') as stream:
            print(json.dumps(dict(function=frame.f_code.co_name,paths=paths)),file=stream)
    sys.setprofile(observe)
