#!/usr/bin/env python3
"""Capture the exact current command's temporary input bundle before running it."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

args = sys.argv[1:]
real = os.environ['EMISSION_REAL_DOTNET']
if len(args) < 2 or Path(args[0]).name != 'StrataLint.dll' or args[1] != 'check-current':
    os.execv(real, [real, *args])

out = Path(os.environ['EMISSION_CAPTURE'])
out.mkdir(exist_ok=False)
(out / 'argv.json').write_text(json.dumps(args, indent=2) + '\n')
paths = Path(args[args.index('--changed-paths-from') + 1])
reports = Path(args[args.index('--scoped-reports-from') + 1])
shutil.copyfile(paths, out / 'paths.nul')
shutil.copyfile(reports, out / 'original-reports.nul')
retained = []
for index, item in enumerate(reports.read_bytes().split(b'\0')):
    if not item:
        continue
    report = Path(os.fsdecode(item))
    dest = out / str(index) / report.name
    dest.parent.mkdir()
    for suffix in ('', '.sha256', '.input.attestation', '.provenance.json', '.materials.zip'):
        shutil.copyfile(str(report) + suffix, str(dest) + suffix)
    logs = Path(str(report) + '.logs')
    if logs.is_dir():
        shutil.copytree(logs, dest.parent / (dest.name + '.logs'))
    retained.append(os.fsencode(dest) + b'\0')
(out / 'reports.nul').write_bytes(b''.join(retained))
status = subprocess.run([real, *args]).returncode
(out / 'exit.json').write_text(json.dumps(status) + '\n')
sys.exit(status if status >= 0 else 128 - status)
