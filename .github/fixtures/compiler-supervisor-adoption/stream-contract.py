"""Check foreground raw stream delivery under backpressure, without saving long logs."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile

out_header=b'live-out\x00\xff\n'
err_header=b'live-err\x00\xfe\n'
unit=bytes(range(256))*256
rounds=1025
def digest(header):
    h=sha256(header)
    for _ in range(rounds):h.update(unit)
    return h.hexdigest()
def consume(stream,start,size):
    h=sha256(start)
    consumed=0
    while consumed<size:
        chunk=stream.read(min(size-consumed,65536))
        if not chunk:break
        h.update(chunk);consumed+=len(chunk)
    tail=stream.read()
    return dict(bytes=len(start)+consumed,sha256=h.hexdigest(),tail=tail.decode(errors='replace'))

def replay(command,host):
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);gate=t/'release';os.mkfifo(gate)
        body="""import os, sys
from pathlib import Path
out,err= sys.stdout.buffer, sys.stderr.buffer
out.write(b'live-out\\x00\\xff\\n');out.flush()
err.write(b'live-err\\x00\\xfe\\n');err.flush()
assert Path(sys.argv[1]).read_bytes()==b'go'
assert sys.stdin.buffer.read()==b'stdin\\x00\\xfc'
data=bytes(range(256))*256
for _ in range(1025):
    out.write(data);err.write(data)
out.flush();err.flush()
sys.exit(37)
"""
        env=os.environ|{'STRATALINT_SUPERVISOR_ROOT':str(t/'state'),'STRATALINT_BUILD_TIMEOUT_SECONDS':'60'}
        with subprocess.Popen([*command,'--role','lean-cache-slice','--',sys.executable,'-c',body,str(gate)],
                cwd=host,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env) as proc:
            proc.stdin.write(b'stdin\x00\xfc');proc.stdin.close()
            with ThreadPoolExecutor(max_workers=2) as pool:
                headers=[pool.submit(stream.read,len(wanted)) for stream,wanted in [(proc.stdout,out_header),(proc.stderr,err_header)]]
                assert [f.result(timeout=40) for f in headers]==[out_header,err_header]
                streams=[pool.submit(consume,stream,header,rounds*len(unit)) for stream,header in [(proc.stdout,out_header),(proc.stderr,err_header)]]
                gate.write_bytes(b'go')
                results=[f.result(timeout=100) for f in streams]
            status=proc.wait(timeout=15)
            assert status==37 and results[0]['sha256']==digest(out_header) and results[1]['sha256']==digest(err_header),(status,results)
            assert not results[0]['tail'] and 'RESOURCE_OBSERVATION stage=report-supervisor-lean-cache-slice' in results[1]['tail'],results
            return dict(exit=status,raw=results,live_prefix=True,stdin_hex='737464696e00fc')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('host',type=Path)
    p.add_argument('command',nargs=argparse.REMAINDER);opt=p.parse_args()
    opt.out.write_text(json.dumps(replay(opt.command,opt.host),indent=2)+'\n')
