"""Measure the archive and replacement separately against the same immutable host."""
from pathlib import Path
import hashlib
import json
import os
import re
import runpy
import signal
import subprocess
import sys
import time

def main(root,mode,head):
    root=Path(root)
    out=Path(os.environ['RUNNER_TEMP'])/'solution-guide'
    out.mkdir()
    from distribution import prepare
    prepare(root, out)
    origin=subprocess.check_output(['git','rev-parse','HEAD'],text=True,cwd=root).strip()
    assert origin==head
    pin=json.loads((root/'Meta/tools-release.json').read_text())
    (out/'installed-pin.json').write_text(json.dumps(pin,indent=2)+'\n')
    system={key:subprocess.check_output([key,'--version'],cwd=root,text=True).strip() for key in ('mise','lean','elan','lake','dotnet')}
    (out/'versions.json').write_text(json.dumps(system,indent=2)+'\n')
    if mode=='source':
        (root/'Meta/tools-release.json').unlink()
        guide=(root/'docs/CONTRIBUTING.md').read_text()
        block,=re.findall(r'(?ms)^### Test the full managed solution\n(.*?)(?=^### )',guide)
        command,=re.findall(r'(?ms)^\x60\x60\x60sh\n(.*?)\n\x60\x60\x60$',block)
        assert pin['source_sha'] in command and 'make -C "$solution_checkout/tools" test' in command
        tmp=Path(os.environ['RUNNER_TEMP'])/'solution-qualification-checkouts'
        tmp.mkdir(exist_ok=True)
        examine=runpy.run_path(str(Path(__file__).with_name('measure.py')))
        examine['execute'](root,out,tmp,command,head,pin['source_sha'])
        return
    assert mode=='archive'
    assert not (root/'tools').exists()
    subprocess.run([sys.executable,'.github/scripts/install-tools.py','--archive-only'],cwd=root,check=True)
    env=dict(os.environ,TEST_RESULTS_DIRECTORY=str(out/'results'))
    for key in ('TEST_PROJECT','TEST_FILTER','CI_DOTNET_PREPARED','CI_DOTNET_EVIDENCE_PREPARED','MAKEFLAGS','MFLAGS'):
        env.pop(key,None)
    cmd=['make','-C','tools','test']
    (out/'commands.sh').write_text(' '.join(cmd)+'\n')
    for path in ('tools/Makefile','tools/StrataLint.sln','tools/scripts/dotnet-test.sh'):
        (out/Path(path).name).write_bytes((root/path).read_bytes())
    with (out/'stdout').open('wb') as stdout,(out/'stderr').open('wb') as stderr:
        started=time.monotonic()
        p=subprocess.Popen(cmd,cwd=root,env=env,stdout=stdout,stderr=stderr,start_new_session=True)
        timed_out=False
        try:code=p.wait(timeout=19800)
        except subprocess.TimeoutExpired:
            timed_out=True
            from timeout_diagnostics import record
            record(out, p.pid)
            os.killpg(p.pid,signal.SIGKILL)
            code=p.wait()
    record={'revision':head,'source':pin['source_sha'],'argv':cmd,'exit':code,'timed_out':timed_out,
            'seconds':round(time.monotonic()-started),'trx':sorted(str(x.relative_to(out)) for x in out.rglob('*.trx'))}
    (out/'result.json').write_text(json.dumps(record,indent=2)+'\n')

if __name__=='__main__': main(Path.cwd(),sys.argv[1],sys.argv[2])
