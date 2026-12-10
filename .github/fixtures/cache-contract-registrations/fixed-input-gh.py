#!/usr/bin/env python3
"""Read an immutable GitHub input once per job and honor the reset on a rate-limited read."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

command=os.environ['SOURCE_GITHUB_CLI']
args=sys.argv[1:]
root=Path(os.environ['QUALIFIED_INPUT_CACHE'])
if not args or args[0]!='api' or any(a in ('-f','-F','-X','--method','--input') for a in args):
    os.execv(command,[command,*args])
endpoint=next((a for a in args[1:] if a.startswith('repos/')),None)
fixed=bool(endpoint and (re.search(r'/contents/.+\?ref=[a-f0-9]{40}$',endpoint) or re.search(r'/(actions/artifacts/\d+/zip|releases/assets/\d+)$',endpoint)))
if not fixed:os.execv(command,[command,*args])
artifact_bodies=json.loads((Path(__file__).parent/'known-inputs.json').read_bytes())
if endpoint in artifact_bodies:
    original=Path(__file__).parent/artifact_bodies[endpoint]['file']
    data=base64.b64decode(original.read_bytes().strip(),validate=True)
    assert hashlib.sha256(data).hexdigest()==artifact_bodies[endpoint]['digest']
    sys.stdout.buffer.write(data)
    raise SystemExit(0)
cache=root/hashlib.sha256(json.dumps(args,separators=(',',':')).encode()).hexdigest()
if not cache.is_file():
    fd,filename=tempfile.mkstemp(dir=root)
    temp=Path(filename)
    try:
        with os.fdopen(fd,'wb') as stream:
            for attempt in (1,2):
                run=subprocess.run([command,*args],stdout=stream,stderr=subprocess.PIPE)
                if run.returncode==0:break
                sys.stderr.buffer.write(run.stderr);sys.stderr.flush()
                if attempt==2 or b'rate limit exceeded' not in run.stderr.lower():
                    raise SystemExit(run.returncode)
                state=json.loads(subprocess.check_output([command,'api','rate_limit']))
                core=state['resources']['core']
                if int(core['remaining'])!=0:raise SystemExit(run.returncode)
                delay=max(1,int(core['reset'])-int(time.time())+2)
                print(f'GitHub rate window exhausted. Retrying the original read at Unix time {core["reset"]+2}.',file=sys.stderr,flush=True)
                time.sleep(delay)
                stream.seek(0);stream.truncate()
        temp.replace(cache)
    finally:
        temp.unlink(missing_ok=True)
with cache.open('rb') as source:
    shutil.copyfileobj(source,sys.stdout.buffer)
