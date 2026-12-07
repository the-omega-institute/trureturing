#!/usr/bin/env python3
"""Observe the archived Make target's exact local-cache inputs before the seed copies or packs them."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

real = os.environ['REVIEWED_SEED_REAL_MAKE']
args = sys.argv[1:]
label = os.environ.get('REVIEWED_SEED_CAPTURE')
if not label or args[:1] != ['lean-report-scoped']:
    os.execv(real, [real, *args])
subprocess.run([real, *args], check=True)
benchmark = runpy.run_path('tools/benchmarks/scoped_report.py')
selection = Path(os.environ['STRATALINT_LEAN_REPORT_LOG_DIR']) / 'selected-modules.json'
names = [row['module'] for row in json.loads(selection.read_bytes())['modules']]
files = {}
for name in names:
    for relative in benchmark['report_paths'](name):
        assert relative.name not in files
        files[relative.name] = benchmark['BUILD'] / relative
for dirname in ('judge-inputs', 'report-candidates'):
    source = benchmark['STATE'] / dirname
    files.update({str(p.relative_to(source.parent)): p for p in source.rglob('*') if p.is_file()})
contents = {}
for name, path in files.items():
    with path.open('rb') as stream:
        contents[name] = hashlib.file_digest(stream, 'sha256').hexdigest()
destination = Path(os.environ['RUNNER_TEMP']) / ('make-local-' + label + '.json')
with destination.open('x') as output:
    json.dump(contents, output, sort_keys=True)
